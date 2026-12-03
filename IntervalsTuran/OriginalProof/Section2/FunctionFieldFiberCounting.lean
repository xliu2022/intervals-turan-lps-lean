/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceRamificationSum
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldFiber
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldGlobalResidue

/-! # Exact fiber counts in the actual Fricke extension

All actual residue degrees are one. The fundamental identity and Galois
transitivity therefore identify the fiber cardinality times its ramification
index with the already-proved exact degree of the same extension.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldFiberCounting

open AlgebraicCurve LevelNFunctionField FunctionFieldPlaces FunctionFieldRamification
open FunctionFieldFiber
open scoped MatrixGroups LevelNFunctionField LevelNFunctionAction LevelNFixedField
open scoped FunctionFieldRamification FunctionFieldFiber

variable (N : ℕ) [NeZero N]

theorem sum_ramificationIndex (Q : Place ℂ (BaseField N)) :
    ∑ P ∈ fiber N Q, P.ramificationIndex (F := BaseField N) =
      (PrincipalCuspWidth.Gpm N).index := by
  have h := Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver
    (F' := FunctionField N) Q
  simp only [FunctionFieldGlobalResidue.inertiaDeg_eq_one, Nat.cast_one, mul_one] at h
  rw [LevelNExactDegree.finrank_adjoin_jField_eq_Gpm_index] at h
  exact_mod_cast h

theorem fiber_nonempty (Q : Place ℂ (BaseField N)) : (fiber N Q).Nonempty := by
  have hpos : 0 < (PrincipalCuspWidth.Gpm N).index := by
    rw [← LevelNExactDegree.card_LevelGrp_eq_Gpm_index]
    exact Fintype.card_pos
  have hsum := sum_ramificationIndex N Q
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsum
  omega

theorem fiber_restrict_nonempty (P : Place ℂ (FunctionField N)) :
    (fiber N (P.restrict (BaseField N))).Nonempty :=
  ⟨P, (mem_fiber N _).mpr rfl⟩

theorem card_fiber_mul_ramificationIndex (P : Place ℂ (FunctionField N)) :
    (fiber N (P.restrict (BaseField N))).card * P.ramificationIndex (F := BaseField N) =
      (PrincipalCuspWidth.Gpm N).index := by
  classical
  calc
    _ = ∑ W ∈ fiber N (P.restrict (BaseField N)),
        P.ramificationIndex (F := BaseField N) := by simp
    _ = ∑ W ∈ fiber N (P.restrict (BaseField N)),
        W.ramificationIndex (F := BaseField N) := by
      apply Finset.sum_congr rfl
      intro W hW
      exact (FunctionFieldFiber.ramificationIndex_eq_of_restrict_eq N P W
        ((mem_fiber N _).mp hW)).symm
    _ = _ := sum_ramificationIndex N _

theorem card_zeroFiber_mul_ramificationIndex :
    (fiber N (finiteBasePlace N 0)).card *
        (pointPlace N AnalyticJBasic.rho).ramificationIndex (F := BaseField N) =
      (PrincipalCuspWidth.Gpm N).index := by
  simpa only [pointPlace_rho_restrict] using
    card_fiber_mul_ramificationIndex N (pointPlace N AnalyticJBasic.rho)

theorem card_1728Fiber_mul_ramificationIndex :
    (fiber N (finiteBasePlace N 1728)).card *
        (pointPlace N UpperHalfPlane.I).ramificationIndex (F := BaseField N) =
      (PrincipalCuspWidth.Gpm N).index := by
  simpa only [pointPlace_I_restrict] using
    card_fiber_mul_ramificationIndex N (pointPlace N UpperHalfPlane.I)

theorem card_inftyFiber_mul_ramificationIndex (δ : SL(2, ℤ)) :
    (fiber N (inftyBasePlace N)).card *
        (cuspPlace N δ).ramificationIndex (F := BaseField N) =
      (PrincipalCuspWidth.Gpm N).index := by
  simpa only [cuspPlace_restrict] using card_fiber_mul_ramificationIndex N (cuspPlace N δ)

end IntervalsTuran.OriginalProof.Section2.FunctionFieldFiberCounting
