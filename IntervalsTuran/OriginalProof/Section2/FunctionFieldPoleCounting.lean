/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldFiberCounting
public import IntervalsTuran.OriginalProof.Section2.PlaceConstantOrders

/-! # Zero and pole fibers of the actual level-N j function

The sign of the normalized order characterizes the full restriction fiber.
Thus the already-proved fundamental identity computes the total orders on the
finite zero fibers and on the complete pole fiber of the original j function.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldPoleCounting

open AlgebraicCurve LevelNFunctionField FunctionFieldRamification FunctionFieldFiber
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField
open scoped FunctionFieldRamification FunctionFieldFiber

variable (N : ℕ) [NeZero N]

theorem ord_jSub_of_restrict_eq_finite (P : Place ℂ (FunctionField N)) (c : ℂ)
    (h : P.restrict (BaseField N) = finiteBasePlace N c) :
    P.ord (jField N - algebraMap ℂ (FunctionField N) c) =
      (P.ramificationIndex (F := BaseField N) : ℤ) := by
  have heq := ord_restrict N P (jBase N - algebraMap ℂ (BaseField N) c)
  change P.ord (jField N - algebraMap ℂ (FunctionField N) c) = _ at heq
  simpa only [h, ord_finiteBasePlace, mul_one] using heq

theorem ord_jSub_pos_iff_mem_finiteFiber (P : Place ℂ (FunctionField N)) (c : ℂ) :
    0 < P.ord (jField N - algebraMap ℂ (FunctionField N) c) ↔
      P ∈ fiber N (finiteBasePlace N c) := by
  constructor
  · intro h
    exact (mem_fiber N _).mpr (restrict_eq_finiteBasePlace_of_ord_pos N P c h)
  · intro h
    rw [ord_jSub_of_restrict_eq_finite N P c ((mem_fiber N _).mp h)]
    exact_mod_cast FunctionFieldRamification.ramificationIndex_pos N P

theorem zeros_jSub_eq_finiteFiber (c : ℂ) :
    {P : Place ℂ (FunctionField N) |
      0 < P.ord (jField N - algebraMap ℂ (FunctionField N) c)} =
      (fiber N (finiteBasePlace N c) : Set (Place ℂ (FunctionField N))) := by
  ext P
  exact ord_jSub_pos_iff_mem_finiteFiber N P c

theorem finite_setOf_ord_jSub_pos (c : ℂ) :
    {P : Place ℂ (FunctionField N) |
      0 < P.ord (jField N - algebraMap ℂ (FunctionField N) c)}.Finite := by
  rw [zeros_jSub_eq_finiteFiber N c]
  exact Finset.finite_toSet _

theorem sum_ord_jSub_finiteFiber (c : ℂ) :
    ∑ P ∈ fiber N (finiteBasePlace N c),
        P.ord (jField N - algebraMap ℂ (FunctionField N) c) =
      ((PrincipalCuspWidth.Gpm N).index : ℤ) := by
  calc
    _ = ∑ P ∈ fiber N (finiteBasePlace N c),
        (P.ramificationIndex (F := BaseField N) : ℤ) := by
      apply Finset.sum_congr rfl
      intro P hP
      exact ord_jSub_of_restrict_eq_finite N P c ((mem_fiber N _).mp hP)
    _ = _ := by
      exact_mod_cast (FunctionFieldFiberCounting.sum_ramificationIndex N (finiteBasePlace N c))

theorem ord_j_of_restrict_eq_infty (P : Place ℂ (FunctionField N))
    (h : P.restrict (BaseField N) = inftyBasePlace N) :
    P.ord (jField N) = -(P.ramificationIndex (F := BaseField N) : ℤ) := by
  have heq := ord_restrict N P (jBase N)
  change P.ord (jField N) = _ at heq
  simpa only [h, ord_inftyBasePlace_jBase, mul_neg_one] using heq

theorem ord_j_neg_iff_mem_inftyFiber (P : Place ℂ (FunctionField N)) :
    P.ord (jField N) < 0 ↔ P ∈ fiber N (inftyBasePlace N) := by
  constructor
  · intro h
    exact (mem_fiber N _).mpr (restrict_eq_inftyBasePlace_of_ord_neg N P h)
  · intro h
    rw [ord_j_of_restrict_eq_infty N P ((mem_fiber N _).mp h)]
    have hpos : (0 : ℤ) < P.ramificationIndex (F := BaseField N) := by
      exact_mod_cast FunctionFieldRamification.ramificationIndex_pos N P
    omega

theorem poles_j_eq_inftyFiber :
    {P : Place ℂ (FunctionField N) | P.ord (jField N) < 0} =
      (fiber N (inftyBasePlace N) : Set (Place ℂ (FunctionField N))) := by
  ext P
  exact ord_j_neg_iff_mem_inftyFiber N P

theorem finite_setOf_ord_j_neg :
    {P : Place ℂ (FunctionField N) | P.ord (jField N) < 0}.Finite := by
  rw [poles_j_eq_inftyFiber N]
  exact Finset.finite_toSet _

theorem sum_neg_ord_j_inftyFiber :
    ∑ P ∈ fiber N (inftyBasePlace N), -P.ord (jField N) =
      ((PrincipalCuspWidth.Gpm N).index : ℤ) := by
  calc
    _ = ∑ P ∈ fiber N (inftyBasePlace N),
        (P.ramificationIndex (F := BaseField N) : ℤ) := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [ord_j_of_restrict_eq_infty N P ((mem_fiber N _).mp hP), neg_neg]
    _ = _ := by
      exact_mod_cast (FunctionFieldFiberCounting.sum_ramificationIndex N (inftyBasePlace N))

theorem ord_jSub_neg_iff_mem_inftyFiber (P : Place ℂ (FunctionField N)) (c : ℂ) :
    P.ord (jField N - algebraMap ℂ (FunctionField N) c) < 0 ↔
      P ∈ fiber N (inftyBasePlace N) := by
  rw [P.ord_sub_algebraMap_neg_iff c (jField N), ord_j_neg_iff_mem_inftyFiber N P]

theorem ord_jSub_of_mem_inftyFiber (P : Place ℂ (FunctionField N)) (c : ℂ)
    (h : P ∈ fiber N (inftyBasePlace N)) :
    P.ord (jField N - algebraMap ℂ (FunctionField N) c) =
      -(P.ramificationIndex (F := BaseField N) : ℤ) := by
  rw [P.ord_sub_algebraMap_of_neg c ((ord_j_neg_iff_mem_inftyFiber N P).mpr h)]
  exact ord_j_of_restrict_eq_infty N P ((mem_fiber N _).mp h)

theorem poles_jSub_eq_inftyFiber (c : ℂ) :
    {P : Place ℂ (FunctionField N) |
      P.ord (jField N - algebraMap ℂ (FunctionField N) c) < 0} =
      (fiber N (inftyBasePlace N) : Set (Place ℂ (FunctionField N))) := by
  ext P
  exact ord_jSub_neg_iff_mem_inftyFiber N P c

theorem support_jSub_eq_finiteFiber_union_inftyFiber (c : ℂ) :
    {P : Place ℂ (FunctionField N) |
      P.ord (jField N - algebraMap ℂ (FunctionField N) c) ≠ 0} =
      (fiber N (finiteBasePlace N c) : Set (Place ℂ (FunctionField N))) ∪
        (fiber N (inftyBasePlace N) : Set (Place ℂ (FunctionField N))) := by
  ext P
  change _ ≠ 0 ↔ P ∈ fiber N (finiteBasePlace N c) ∨ P ∈ fiber N (inftyBasePlace N)
  rw [← ord_jSub_pos_iff_mem_finiteFiber N P c, ← ord_jSub_neg_iff_mem_inftyFiber N P c]
  omega

theorem finite_setOf_ord_jSub_ne_zero (c : ℂ) :
    {P : Place ℂ (FunctionField N) |
      P.ord (jField N - algebraMap ℂ (FunctionField N) c) ≠ 0}.Finite := by
  rw [support_jSub_eq_finiteFiber_union_inftyFiber N c]
  exact (Finset.finite_toSet _).union (Finset.finite_toSet _)

theorem sum_neg_ord_jSub_inftyFiber (c : ℂ) :
    ∑ P ∈ fiber N (inftyBasePlace N),
        -P.ord (jField N - algebraMap ℂ (FunctionField N) c) =
      ((PrincipalCuspWidth.Gpm N).index : ℤ) := by
  calc
    _ = ∑ P ∈ fiber N (inftyBasePlace N),
        (P.ramificationIndex (F := BaseField N) : ℤ) := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [ord_jSub_of_mem_inftyFiber N P c hP, neg_neg]
    _ = _ := by
      exact_mod_cast (FunctionFieldFiberCounting.sum_ramificationIndex N (inftyBasePlace N))

end IntervalsTuran.OriginalProof.Section2.FunctionFieldPoleCounting
