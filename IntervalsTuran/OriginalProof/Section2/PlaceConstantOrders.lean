/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceOrderBasics

/-! # Constant translation preserves poles and their normalized orders -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ord_sub_algebraMap_of_neg (v : Place K F) (c : K) {f : F}
    (h : v.ord f < 0) : v.ord (f - algebraMap K F c) = v.ord f := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  have hval : 1 < v.adicValuation f := by
    by_contra! hval
    have hnonneg := v.ord_nonneg_of_mem (v.mem_iff_adicValuation_le_one.mpr hval)
    omega
  have hlt : v.adicValuation (algebraMap K F c) < v.adicValuation f := by
    simpa only [v.adicValuation_algebraMap hc] using hval
  unfold Place.ord
  rw [v.adicValuation.map_sub_eq_of_lt_left hlt]

theorem ord_sub_algebraMap_neg_iff (v : Place K F) (c : K) (f : F) :
    v.ord (f - algebraMap K F c) < 0 ↔ v.ord f < 0 := by
  constructor
  · intro h
    have heq := v.ord_sub_algebraMap_of_neg (-c) h
    simp only [map_neg, sub_neg_eq_add, sub_add_cancel] at heq
    rwa [heq]
  · intro h
    rwa [v.ord_sub_algebraMap_of_neg c h]

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
