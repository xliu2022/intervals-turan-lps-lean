/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
The original genus definition is from TianyiPeng/fermats-last-theorem,
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a, copyright 2026 Anthropic, PBC.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldGlobalResidueTheorem

/-! # Numerical canonical degree and genus on the actual Fricke field
The global residue theorem now supplies the maximal residue functional, so
the proved adelic index formula gives the numerical canonical degree. The
original choice-based genus is identified with the actual regular-differential
dimension. No genus, duality or dimension premise remains.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open KaehlerDifferential

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

def genus (K F : Type*) [Field K] [Field F] [Algebra K F]
    [HasCanonicalDivisor (K := K) (F := F)] : ℕ :=
  letI := Classical.propDecidable
  if h : ∃ ω : Ω[F⁄K], ω ≠ 0
  then (Divisor.degree (canonicalDivisorOf h.choose_spec) + 2).toNat / 2
  else 0

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDegree
open AlgebraicCurve LevelNFunctionField FunctionFieldDifferentials
open FunctionFieldCanonicalDivisors Module
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldCanonicalDivisors FunctionFieldDifferentialCoordinates
open scoped FunctionFieldLocalResidue FunctionFieldResidueDuality FunctionFieldFunctionSpace

variable (N : ℕ) [NeZero N]

theorem degree_differentialDivisor_eq {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    Divisor.degree (differentialDivisor N hω) =
      2 * (finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) - 2 :=
  FunctionFieldResidueDuality.degree_differentialDivisor_eq_of_residueTheoremK N
    (FunctionFieldGlobalResidueTheorem.residueTheoremK N) hω

theorem degree_canonicalDivisorOf_eq {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    Divisor.degree (canonicalDivisorOf hω) =
      2 * (finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) - 2 := by
  rw [canonicalDivisorOf_eq]
  exact degree_differentialDivisor_eq N hω

theorem genus_eq_finrank_regularDifferentials :
    genus ℂ (FunctionField N) = finrank ℂ (regularDifferentials ℂ (FunctionField N)) := by
  have hex : ∃ ω : Ω[FunctionField N⁄ℂ], ω ≠ 0 := ⟨_, D_j_ne_zero N⟩
  rw [genus, dif_pos hex, degree_canonicalDivisorOf_eq]
  omega

theorem degree_differentialDivisor_eq_two_mul_genus_sub_two
    {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    Divisor.degree (differentialDivisor N hω) = 2 * (genus ℂ (FunctionField N) : ℤ) - 2 := by
  rw [degree_differentialDivisor_eq, genus_eq_finrank_regularDifferentials]

theorem riemannRoch {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0)
    (D : Divisor ℂ (FunctionField N)) :
    (ell D : ℤ) - (ell (canonicalDivisorOf hω - D) : ℤ) =
      Divisor.degree D + 1 - (genus ℂ (FunctionField N) : ℤ) := by
  have : Nonempty (Place ℂ (FunctionField N)) :=
    ⟨FunctionFieldPlaces.pointPlace N UpperHalfPlane.I⟩
  obtain ⟨γ, D₀, h⟩ := FunctionFieldRiemannGenus.exists_riemannGenusReachedAt N
  have hs := fun {η : Ω[FunctionField N⁄ℂ]} (hη : η ≠ 0) =>
    exists_weilMax_of_residueTheoremK (FunctionFieldGlobalResidueTheorem.residueTheoremK N) hη
  obtain ⟨φ, hne, hmem, hmax⟩ := hs hω
  have hd := finrank_omegaSpace_eq_ell_of_genusReached_of_weilMax h hω hne hmem hmax D
  have hi := (indexOfSpecialty_eq_of_genusReached h D).2
  rw [← finrank_omegaSpace_eq_indexOfSpecialty, hd] at hi
  have hg := ell_canonicalDivisor_eq_gamma_of_weilMax h hs
    (FunctionFieldFunctionSpace.constantsAreBase N) hω
  rw [FunctionFieldRegularComparison.finrank_lSpaceCanonical_eq] at hg
  rw [genus_eq_finrank_regularDifferentials]
  linarith

end IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDegree
