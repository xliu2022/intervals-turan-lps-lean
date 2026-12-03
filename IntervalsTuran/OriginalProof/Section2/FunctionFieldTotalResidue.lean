/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueCalculus
public import Mathlib.Algebra.BigOperators.Finprod

/-! # Total residues on the actual Fricke function field
The proved finite support makes total residue a complex-linear functional on
the native Kähler differentials. Exact forms vanish locally. Logarithmic forms
sum to zero by the already proved degree-zero principal-divisor theorem.
Vanishing for all differentials is a separate global conclusion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldTotalResidue

open AlgebraicCurve LevelNFunctionField KaehlerDifferential
open FunctionFieldLocalResidue FunctionFieldResidueCalculus
open scoped LevelNFunctionField

variable (N : ℕ) [NeZero N]

def totalResidue : Ω[FunctionField N⁄ℂ] →ₗ[ℂ] ℂ where
  toFun ω := ∑ᶠ P : Place ℂ (FunctionField N), differentialResidue N P ω
  map_add' ω η := by
    rw [← finsum_add_distrib (finite_support_differentialResidue N ω)
      (finite_support_differentialResidue N η)]
    exact finsum_congr fun P => map_add (differentialResidue N P) ω η
  map_smul' c ω := by
    simp only [RingHom.id_apply]
    rw [smul_finsum]
    exact finsum_congr fun P => map_smul (differentialResidue N P) c ω

@[simp]
theorem totalResidue_apply (ω : Ω[FunctionField N⁄ℂ]) :
    totalResidue N ω = ∑ᶠ P : Place ℂ (FunctionField N), differentialResidue N P ω := rfl

theorem totalResidue_D (f : FunctionField N) :
    totalResidue N (D ℂ (FunctionField N) f) = 0 := by
  rw [totalResidue_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun P => differentialResidue_D N P f

theorem finsum_ord_eq_zero (f : FunctionField N) :
    (∑ᶠ P : Place ℂ (FunctionField N), (P.ord f : ℂ)) = 0 := by
  classical
  have hs : Function.support (fun P : Place ℂ (FunctionField N) => (P.ord f : ℂ)) ⊆
      ↑(FunctionFieldCurve.principalDivisor N f).support := by
    intro P hP
    rw [Finset.mem_coe, Finsupp.mem_support_iff, FunctionFieldCurve.principalDivisor_apply]
    intro h
    apply hP
    change (P.ord f : ℂ) = 0
    rw [h, Int.cast_zero]
  rw [finsum_eq_finsetSum_of_support_subset _ hs]
  exact_mod_cast FunctionFieldCurve.sum_ord_eq_zero N f

theorem totalResidue_log {f : FunctionField N} (hf : f ≠ 0) :
    totalResidue N (f⁻¹ • D ℂ (FunctionField N) f) = 0 := by
  rw [totalResidue_apply]
  simp_rw [differentialResidue_log N _ hf]
  exact finsum_ord_eq_zero N f

theorem totalResidue_of_regular {ω : Ω[FunctionField N⁄ℂ]}
    (hω : ω ∈ regularDifferentials ℂ (FunctionField N)) : totalResidue N ω = 0 := by
  rw [totalResidue_apply]
  exact finsum_eq_zero_of_forall_eq_zero fun P => differentialResidue_of_regular N P hω

end IntervalsTuran.OriginalProof.Section2.FunctionFieldTotalResidue
