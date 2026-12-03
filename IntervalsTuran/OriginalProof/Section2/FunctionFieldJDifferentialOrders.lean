/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authored integration of the actual j-function fiber orders and the native
exact derivative-order theorem.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPoleCounting
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDerivativeOrders

/-! # Orders of the actual j differential on restriction fibers

The native differential of j has order e - 1 over every finite base place
and order -e - 1 over the infinite base place, for the original normalized
ramification index e and original differential coordinate.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldJDifferentialOrders

open AlgebraicCurve LevelNFunctionField FunctionFieldRamification FunctionFieldFiber
open FunctionFieldPoleCounting FunctionFieldDerivativeOrders KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldRamification FunctionFieldFiber FunctionFieldDifferentialCoordinates

variable (N : ℕ) [NeZero N]

theorem ordDifferential_D_j_of_restrict_eq_finite (P : Place ℂ (FunctionField N)) (c : ℂ)
    (h : P.restrict (BaseField N) = finiteBasePlace N c) :
    P.ordDifferential (D ℂ (FunctionField N) (jField N)) =
      (P.ramificationIndex (F := BaseField N) : ℤ) - 1 := by
  have hord := ord_jSub_of_restrict_eq_finite N P c h
  have he : (0 : ℤ) < P.ramificationIndex (F := BaseField N) := by
    exact_mod_cast FunctionFieldRamification.ramificationIndex_pos N P
  have hf : P.ord (jField N - algebraMap ℂ (FunctionField N) c) ≠ 0 := by
    rw [hord]
    exact ne_of_gt he
  simpa only [map_sub, Derivation.map_algebraMap, sub_zero, hord] using
    ordDifferential_D_eq_sub_one_of_ord_ne_zero N P hf

theorem ordDifferential_D_j_of_mem_finiteFiber (P : Place ℂ (FunctionField N)) (c : ℂ)
    (h : P ∈ fiber N (finiteBasePlace N c)) :
    P.ordDifferential (D ℂ (FunctionField N) (jField N)) =
      (P.ramificationIndex (F := BaseField N) : ℤ) - 1 :=
  ordDifferential_D_j_of_restrict_eq_finite N P c ((mem_fiber N _).mp h)

theorem ordDifferential_D_j_of_restrict_eq_infty (P : Place ℂ (FunctionField N))
    (h : P.restrict (BaseField N) = inftyBasePlace N) :
    P.ordDifferential (D ℂ (FunctionField N) (jField N)) =
      -(P.ramificationIndex (F := BaseField N) : ℤ) - 1 := by
  have hord := ord_j_of_restrict_eq_infty N P h
  have he : (0 : ℤ) < P.ramificationIndex (F := BaseField N) := by
    exact_mod_cast FunctionFieldRamification.ramificationIndex_pos N P
  have hf : P.ord (jField N) ≠ 0 := by rw [hord]; omega
  rw [ordDifferential_D_eq_sub_one_of_ord_ne_zero N P hf, hord]

theorem ordDifferential_D_j_of_mem_inftyFiber (P : Place ℂ (FunctionField N))
    (h : P ∈ fiber N (inftyBasePlace N)) :
    P.ordDifferential (D ℂ (FunctionField N) (jField N)) =
      -(P.ramificationIndex (F := BaseField N) : ℤ) - 1 :=
  ordDifferential_D_j_of_restrict_eq_infty N P ((mem_fiber N _).mp h)

end IntervalsTuran.OriginalProof.Section2.FunctionFieldJDifferentialOrders
