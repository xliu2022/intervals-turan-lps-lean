/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Extracted from S_AlgebraicCurve_tateAgreement at fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a (Git blob 0cdb5dfb...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.TateResidueDefinitions

/-! # Extension of the actual local residue to the place completion

Density modulo the integral lattice extends the native local residue uniquely
to a linear map on the completed field. This records the approximation,
linearity and vanishing-on-integers properties without a global residue premise.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

set_option autoImplicit false
set_option maxHeartbeats 1600000

section LocalResidueCompletion

variable {K E : Type*} [Field K] [Field E] [Algebra K E]

variable [HasCanonicalLocalResidueKStar K E]

theorem kwHgfV352_localResidueCompletion_spec (v : Place K E) (xh : v.adicCompletion)
    {x : E} (hx : algebraMap E v.adicCompletion x - xh ∈ v.adicCompletionIntegers) :
    kwHgfV352_localResidueCompletion v xh = v.localResidue x := by
  unfold kwHgfV352_localResidueCompletion
  set x₀ := (kwHgfV352_exists_sub_mem_adicCompletionIntegers v xh).choose
  have hx₀ := (kwHgfV352_exists_sub_mem_adicCompletionIntegers v xh).choose_spec
  have heq : algebraMap E v.adicCompletion (x₀ - x)
      = (algebraMap E v.adicCompletion x₀ - xh) - (algebraMap E v.adicCompletion x - xh) := by
    rw [map_sub]; ring
  have hdiff : algebraMap E v.adicCompletion (x₀ - x) ∈ v.adicCompletionIntegers :=
    heq ▸ sub_mem hx₀ hx
  have hov : x₀ - x ∈ v.toValuationSubring :=
    (kwHgfV352_algebraMap_mem_adicCompletionIntegers_iff v _).mp hdiff
  have hzero : v.localResidue (x₀ - x) = 0 :=
    v.localResidue_eq_zero_of_ord_nonneg (Or.inr (v.ord_nonneg_of_mem hov))
  rw [map_sub, sub_eq_zero] at hzero
  exact hzero

theorem kwHgfV352_localResidueCompletion_algebraMap (v : Place K E) (x : E) :
    kwHgfV352_localResidueCompletion v (algebraMap E v.adicCompletion x)
      = v.localResidue x :=
  kwHgfV352_localResidueCompletion_spec v _
    (by rw [sub_self]; exact zero_mem _)

theorem kwHgfV352_localResidueCompletion_eq_zero_of_mem_integers (v : Place K E)
    {xh : v.adicCompletion} (hxh : xh ∈ v.adicCompletionIntegers) :
    kwHgfV352_localResidueCompletion v xh = 0 := by
  rw [kwHgfV352_localResidueCompletion_spec v xh (x := 0)
    (by rw [_root_.map_zero, zero_sub]; exact neg_mem hxh)]
  exact _root_.map_zero _

theorem kwHgfV352_localResidueCompletion_add (v : Place K E)
    (xh yh : v.adicCompletion) :
    kwHgfV352_localResidueCompletion v (xh + yh)
      = kwHgfV352_localResidueCompletion v xh
        + kwHgfV352_localResidueCompletion v yh := by
  obtain ⟨x, hx⟩ := kwHgfV352_exists_sub_mem_adicCompletionIntegers v xh
  obtain ⟨y, hy⟩ := kwHgfV352_exists_sub_mem_adicCompletionIntegers v yh
  have heq : algebraMap E v.adicCompletion (x + y) - (xh + yh)
      = (algebraMap E v.adicCompletion x - xh) + (algebraMap E v.adicCompletion y - yh) := by
    rw [map_add]; ring
  rw [kwHgfV352_localResidueCompletion_spec v xh hx,
    kwHgfV352_localResidueCompletion_spec v yh hy,
    kwHgfV352_localResidueCompletion_spec v (xh + yh) (x := x + y)
      (heq ▸ add_mem hx hy),
    map_add]


theorem kwF4R1V394a_localResidueCompletion_smul
    (v : Place K E) (c : K) (xh : v.adicCompletion) :
    kwHgfV352_localResidueCompletion v (c • xh)
      = c • kwHgfV352_localResidueCompletion v xh := by
  obtain ⟨x, hx⟩ := kwHgfV352_exists_sub_mem_adicCompletionIntegers v xh

  have halg : algebraMap E v.adicCompletion (c • x)
      = c • algebraMap E v.adicCompletion x := by
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K E v.adicCompletion,
      ← Algebra.smul_def]
  have hcx : algebraMap E v.adicCompletion (c • x) - c • xh
      ∈ v.adicCompletionIntegers := by
    rw [halg, ← smul_sub, Algebra.smul_def,
      IsScalarTower.algebraMap_apply K E v.adicCompletion c]
    refine mul_mem ?_ hx

    exact (kwHgfV352_algebraMap_mem_adicCompletionIntegers_iff v _).mpr
      (v.algebraMap_mem' c)
  rw [kwHgfV352_localResidueCompletion_spec v _ hcx,
    kwHgfV352_localResidueCompletion_spec v _ hx, map_smul]

theorem kwHgfV352_localResidueCompletion_sub (v : Place K E)
    (xh yh : v.adicCompletion) :
    kwHgfV352_localResidueCompletion v (xh - yh)
      = kwHgfV352_localResidueCompletion v xh - kwHgfV352_localResidueCompletion v yh := by
  rw [eq_sub_iff_add_eq, ← kwHgfV352_localResidueCompletion_add, sub_add_cancel]

def localResidueCompletionₗ (v : Place K E) : v.adicCompletion →ₗ[K] v.ResidueField where
  toFun := kwHgfV352_localResidueCompletion v
  map_add' := kwHgfV352_localResidueCompletion_add v
  map_smul' := kwF4R1V394a_localResidueCompletion_smul v

end LocalResidueCompletion
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
