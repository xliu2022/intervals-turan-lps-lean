/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveResidueDuality
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldTotalResidue
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRiemannGenus
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRegularComparison

/-! # Actual residue duality and the canonical-degree interface
All curve, local-residue, rank-one and reached-index hypotheses are supplied
on the same Fricke field. Only the global sum of residues remains explicit
in the canonical-degree bridge below.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueDuality
open AlgebraicCurve LevelNFunctionField FunctionFieldDifferentials
open FunctionFieldCanonicalDivisors FunctionFieldLocalResidue FunctionFieldTotalResidue
open Module KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldCanonicalDivisors FunctionFieldDifferentialCoordinates
open scoped FunctionFieldLocalResidue FunctionFieldFunctionSpace

variable (N : ℕ) [NeZero N]

scoped instance separableResidue : HasSeparableResidue ℂ (FunctionField N) where
  trace_ne_zero P := by
    intro h
    have htr := congrArg (fun L : P.ResidueField →ₗ[ℂ] ℂ => L 1) h
    change Algebra.trace ℂ P.ResidueField 1 = 0 at htr
    rw [← map_one (algebraMap ℂ P.ResidueField), Algebra.trace_algebraMap] at htr
    have hd := FunctionFieldGlobalResidue.deg_eq_one N P
    change finrank ℂ P.ResidueField = 1 at hd
    norm_num [hd] at htr

theorem weilDifferentialRankOne : WeilDifferentialRankOne ℂ (FunctionField N) := by
  have : Nonempty (Place ℂ (FunctionField N)) :=
    ⟨FunctionFieldPlaces.pointPlace N UpperHalfPlane.I⟩
  obtain ⟨γ, D₀, h⟩ := FunctionFieldRiemannGenus.exists_riemannGenusReachedAt N
  exact @weilDifferentialRankOne_of_genusReached ℂ (FunctionField N) _ _ _ _ _ _ _ h

theorem residueTheoremK_of_totalResidue_eq_zero
    (h : ∀ ω : Ω[FunctionField N⁄ℂ], totalResidue N ω = 0) :
    ResidueTheoremK ℂ (FunctionField N) := by
  intro Rfam _ ω hω f
  calc
    weilOfKaehlerK Rfam hω ⟨diagonalHom ℂ (FunctionField N) f, diagonal_mem_adeleSpace f⟩
        = totalResidue N (f • ω) := by
      rw [weilOfKaehlerK_apply, totalResidue_apply]
      apply finsum_congr
      intro P
      rw [kaehlerResidueTermKFam_apply]
      change Algebra.trace ℂ P.ResidueField ((Rfam P).res (f * P.differentialCoeff ω)) = _
      rw [canonicalLocalResidue_eq N P (Rfam P), differentialResidue_apply,
        P.differentialCoeff_smul]
    _ = 0 := h _

theorem degree_differentialDivisor_eq_of_residueTheoremK
    (hRT : ResidueTheoremK ℂ (FunctionField N))
    {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    Divisor.degree (differentialDivisor N hω) =
      2 * (finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) - 2 := by
  have : Nonempty (Place ℂ (FunctionField N)) :=
    ⟨FunctionFieldPlaces.pointPlace N UpperHalfPlane.I⟩
  obtain ⟨γ, D₀, h⟩ := FunctionFieldRiemannGenus.exists_riemannGenusReachedAt N
  have hs := fun {η : Ω[FunctionField N⁄ℂ]} (hη : η ≠ 0) =>
    exists_weilMax_of_residueTheoremK hRT hη
  have hdeg := degree_canonicalDivisor_eq_of_weilMax h hs
    (FunctionFieldFunctionSpace.constantsAreBase N) hω
  have hell := ell_canonicalDivisor_eq_gamma_of_weilMax h hs
    (FunctionFieldFunctionSpace.constantsAreBase N) hω
  have hdim := FunctionFieldRegularComparison.finrank_lSpaceCanonical_eq N hω
  change ell (canonicalDivisorOf hω) = finrank ℂ (regularDifferentials ℂ (FunctionField N)) at hdim
  rw [canonicalDivisorOf_eq] at hdeg
  rw [hdim] at hell
  linarith

end IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueDuality
