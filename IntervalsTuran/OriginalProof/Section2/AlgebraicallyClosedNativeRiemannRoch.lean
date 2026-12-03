/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.NativeGlobalResidue
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldConstants
public import IntervalsTuran.OriginalProof.Section2.DifferentialTwoPoles

/-! # Native Riemann--Roch over algebraically closed constants

The global residue identity is proved by the Tate trace calculation and rational
partial fractions. The constants are the base field. Consequently the original
native differential divisor has degree twice the original H1 genus minus two,
and the native Riemann--Roch formula supplies differentials with two simple poles.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open KaehlerDifferential
open scoped IntermediateField
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
variable [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
  [∀ P : Place K F, P.DCoordGenerates]

theorem native_degree_and_riemannRoch_of_isAlgClosed
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) :
    (∀ {ω : Ω[F⁄K]} (hω : ω ≠ 0),
      Divisor.degree (canonicalDivisorOf hω) = 2 * (genusFF K F : ℤ) - 2) ∧
    (∀ {ω : Ω[F⁄K]} (hω : ω ≠ 0) (D : Divisor K F),
      (ell D : ℤ) - (ell (canonicalDivisorOf hω - D) : ℤ) =
        Divisor.degree D + 1 - (genusFF K F : ℤ)) := by
  letI : HasCanonicalLocalResidueKStar K F := NativeRiemannRoch.canonicalLocalResidue
  obtain ⟨x, hx, hfin⟩ := hfg
  haveI : Nonempty (Place K F) := exists_place_of_perfectField_of_transcendental hx hfin
  exact NativeRiemannRoch.degree_and_riemannRoch_of_residueTheoremK ⟨x, hx, hfin⟩
    constantsAreBase_of_nonempty (NativeResidues.residueTheoremK_of_isAlgClosed ⟨x, hx, hfin⟩)

theorem exists_ordDifferential_eq_neg_one_of_ne_of_isAlgClosed
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    {P Q : Place K F} (hPQ : P ≠ Q) :
    ∃ ω : Ω[F⁄K], ω ≠ 0 ∧ P.ordDifferential ω = -1 ∧ Q.ordDifferential ω = -1 ∧
      ∀ v : Place K F, v ≠ P → v ≠ Q → 0 ≤ v.ordDifferential ω := by
  obtain ⟨x, hx, hfin⟩ := hfg
  haveI := hfin
  haveI : Nontrivial Ω[F⁄K] := ⟨⟨D K F P.uniformizer, 0,
    PerfectLocalDifferentials.D_ne_zero_of_ord_one hx P P.uniformizer P.ord_uniformizer⟩⟩
  exact exists_ordDifferential_eq_neg_one_of_ne_of_riemannRoch
    (native_degree_and_riemannRoch_of_isAlgClosed ⟨x, hx, hfin⟩).2 hPQ

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
