/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueAction
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueDuality
public import IntervalsTuran.OriginalProof.Section2.RationalDifferentialResidue
public import IntervalsTuran.OriginalProof.Section2.GaloisInvariantFunctional

/-! # The global residue theorem for the actual Fricke field
Total residue is invariant under the actual Galois group over C(j). Algebraic
trace therefore reduces its vanishing to rational-in-j differentials. Partial
fractions reduce those to exact and logarithmic forms; their total residues
are zero by local exactness and the proved principal-divisor degree formula.
No completion trace comparison or unproved residue theorem is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldGlobalResidueTheorem
open AlgebraicCurve LevelNFunctionField FunctionFieldDifferentials FunctionFieldRamification KaehlerDifferential
open FunctionFieldTotalResidue FunctionFieldLocalResidue FunctionFieldDifferentialAction
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldCanonicalDivisors FunctionFieldDifferentialCoordinates
open scoped FunctionFieldLocalResidue AlgebraicCurve.Place

variable (N : ℕ) [NeZero N]

theorem totalResidue_action (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (ω : Ω[FunctionField N⁄ℂ]) : totalResidue N (action N σ ω) = totalResidue N ω := by
  simp only [totalResidue_apply]
  exact (finsum_eq_of_bijective
    (fun P : Place ℂ (FunctionField N) => (σ.restrictScalars ℂ) • P)
    ⟨MulAction.injective _, MulAction.surjective _⟩
    (fun P => (FunctionFieldResidueAction.differentialResidue_action N σ P ω).symm)).symm

theorem totalResidue_base (f : BaseField N) :
    totalResidue N ((f : FunctionField N) • D ℂ (FunctionField N) (jField N)) = 0 :=
  RationalDifferentialResidue.vanish_of_mem_adjoin (jField N) (transcendental_jField N)
    (totalResidue N) (totalResidue_D N) (fun f hf => totalResidue_log N hf) f.property

theorem totalResidue_eq_zero (ω : Ω[FunctionField N⁄ℂ]) : totalResidue N ω = 0 := by
  let T : FunctionField N →ₗ[ℂ] ℂ :=
    (totalResidue N).comp (RationalDifferentialResidue.coefficientDifferential (jField N))
  have hbase : ∀ f : BaseField N, T (algebraMap (BaseField N) (FunctionField N) f) = 0 :=
    totalResidue_base N
  have hinvariant : ∀ σ : FunctionField N ≃ₐ[BaseField N] FunctionField N,
      ∀ f : FunctionField N, T (σ f) = T f := by
    intro σ f
    change totalResidue N (σ f • D ℂ (FunctionField N) (jField N)) =
      totalResidue N (f • D ℂ (FunctionField N) (jField N))
    have h := totalResidue_action N σ (f • D ℂ (FunctionField N) (jField N))
    simpa only [action_smul, action_D, galoisAut_j] using h
  have h := GaloisInvariantFunctional.apply_eq_zero T hbase hinvariant (jCoeff N ω)
  change totalResidue N (jCoeff N ω • D ℂ (FunctionField N) (jField N)) = 0 at h
  simpa only [jCoeff_smul_D_j] using h

theorem residueTheoremK : ResidueTheoremK ℂ (FunctionField N) :=
  FunctionFieldResidueDuality.residueTheoremK_of_totalResidue_eq_zero N (totalResidue_eq_zero N)

end IntervalsTuran.OriginalProof.Section2.FunctionFieldGlobalResidueTheorem
