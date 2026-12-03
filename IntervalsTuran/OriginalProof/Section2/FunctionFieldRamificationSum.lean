/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDivisors
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldJDifferentialOrders
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRamificationDivisibility

/-! # An actual canonical-degree lower bound from the three standard fibers

The canonical divisor of dj is summed on the fibers over 0, 1728 and infinity.
Its coefficients outside the infinite fiber are nonnegative. Ramification
divisibility bounds the sizes of the three fibers. No Riemann--Roch, genus or
adelic comparison is assumed in this calculation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldRamificationSum

open AlgebraicCurve LevelNFunctionField FunctionFieldPlaces FunctionFieldRamification
open FunctionFieldFiber FunctionFieldFiberCounting FunctionFieldPoleCounting
open FunctionFieldJDifferentialOrders FunctionFieldCanonicalDivisors FunctionFieldDifferentials
open FunctionFieldRamificationDivisibility KaehlerDifferential
open scoped MatrixGroups LevelNFunctionField LevelNFunctionAction LevelNFixedField
open scoped FunctionFieldRamification FunctionFieldFiber FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates

variable (N : ℕ) [NeZero N]

theorem disjoint_finiteFiber_inftyFiber (c : ℂ) :
    Disjoint (fiber N (finiteBasePlace N c)) (fiber N (inftyBasePlace N)) := by
  classical
  refine Finset.disjoint_left.mpr fun P hfin hinfty => ?_
  have hp := (ord_jSub_pos_iff_mem_finiteFiber N P c).mpr hfin
  have hn := (ord_jSub_neg_iff_mem_inftyFiber N P c).mpr hinfty
  omega

theorem disjoint_zeroFiber_1728Fiber :
    Disjoint (fiber N (finiteBasePlace N 0)) (fiber N (finiteBasePlace N 1728)) := by
  classical
  refine Finset.disjoint_left.mpr fun P hzero hother => ?_
  have h₀ : 0 < P.ord (jField N) := by
    simpa using (ord_jSub_pos_iff_mem_finiteFiber N P 0).mpr hzero
  have h₁ := (ord_jSub_pos_iff_mem_finiteFiber N P 1728).mpr hother
  have hj : jField N ≠ 0 := by
    intro h
    simp [h] at h₀
  have hs : jField N - algebraMap ℂ (FunctionField N) 1728 ≠ 0 := by
    intro h
    simp [h] at h₁
  have hadd : jField N + -(jField N - algebraMap ℂ (FunctionField N) 1728) =
      algebraMap ℂ (FunctionField N) 1728 := by ring
  have hc : jField N + -(jField N - algebraMap ℂ (FunctionField N) 1728) ≠ 0 := by
    rw [hadd]
    norm_num
  have hneg : P.ord (-(jField N - algebraMap ℂ (FunctionField N) 1728)) =
      P.ord (jField N - algebraMap ℂ (FunctionField N) 1728) := by
    unfold Place.ord
    rw [Valuation.map_neg]
  have h := P.min_ord_le_ord_add hj (neg_ne_zero.mpr hs) hc
  rw [hadd, P.ord_algebraMap, hneg] at h
  omega

theorem sum_differentialDivisor_finiteFiber (c : ℂ) :
    ∑ P ∈ fiber N (finiteBasePlace N c), differentialDivisor N (D_j_ne_zero N) P =
      ((PrincipalCuspWidth.Gpm N).index : ℤ) - (fiber N (finiteBasePlace N c)).card := by
  classical
  calc
    _ = ∑ P ∈ fiber N (finiteBasePlace N c),
        ((P.ramificationIndex (F := BaseField N) : ℤ) - 1) := by
      apply Finset.sum_congr rfl
      intro P hP
      exact ordDifferential_D_j_of_mem_finiteFiber N P c hP
    _ = _ := by
      rw [Finset.sum_sub_distrib]
      have h := sum_ramificationIndex N (finiteBasePlace N c)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 1
      exact_mod_cast h

theorem sum_differentialDivisor_inftyFiber :
    ∑ P ∈ fiber N (inftyBasePlace N), differentialDivisor N (D_j_ne_zero N) P =
      -((PrincipalCuspWidth.Gpm N).index : ℤ) - (fiber N (inftyBasePlace N)).card := by
  classical
  calc
    _ = ∑ P ∈ fiber N (inftyBasePlace N),
        (-(P.ramificationIndex (F := BaseField N) : ℤ) - 1) := by
      apply Finset.sum_congr rfl
      intro P hP
      exact ordDifferential_D_j_of_mem_inftyFiber N P hP
    _ = _ := by
      rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      have h := sum_ramificationIndex N (inftyBasePlace N)
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      congr 2
      exact_mod_cast h

theorem differentialDivisor_nonneg_of_not_mem_inftyFiber
    (P : Place ℂ (FunctionField N)) (hP : P ∉ fiber N (inftyBasePlace N)) :
    0 ≤ differentialDivisor N (D_j_ne_zero N) P := by
  apply FunctionFieldIntegralDifferentials.ordDifferential_D_nonneg_of_ord_nonneg N P
  have h := (ord_j_neg_iff_mem_inftyFiber N P).not.mpr hP
  exact le_of_not_gt h

theorem three_mul_card_zeroFiber_le (hN : 2 ≤ N) :
    3 * (fiber N (finiteBasePlace N 0)).card ≤ (PrincipalCuspWidth.Gpm N).index := by
  have h := Nat.le_of_dvd (ramificationIndex_pos N (pointPlace N AnalyticJBasic.rho))
    (three_dvd_ramificationIndex_rho N hN)
  have hmul := Nat.mul_le_mul_left (fiber N (finiteBasePlace N 0)).card h
  rw [card_zeroFiber_mul_ramificationIndex N] at hmul
  simpa [Nat.mul_comm] using hmul

theorem two_mul_card_1728Fiber_le (hN : 2 ≤ N) :
    2 * (fiber N (finiteBasePlace N 1728)).card ≤ (PrincipalCuspWidth.Gpm N).index := by
  have h := Nat.le_of_dvd (ramificationIndex_pos N (pointPlace N UpperHalfPlane.I))
    (two_dvd_ramificationIndex_I N hN)
  have hmul := Nat.mul_le_mul_left (fiber N (finiteBasePlace N 1728)).card h
  rw [card_1728Fiber_mul_ramificationIndex N] at hmul
  simpa [Nat.mul_comm] using hmul

theorem level_mul_card_inftyFiber_le :
    N * (fiber N (inftyBasePlace N)).card ≤ (PrincipalCuspWidth.Gpm N).index := by
  have h := Nat.le_of_dvd (ramificationIndex_pos N (cuspPlace N 1))
    (level_dvd_ramificationIndex_infty N)
  have hmul := Nat.mul_le_mul_left (fiber N (inftyBasePlace N)).card h
  rw [card_inftyFiber_mul_ramificationIndex N 1] at hmul
  simpa [Nat.mul_comm] using hmul

theorem degree_differentialDivisor_ge_three_fibers :
    ((PrincipalCuspWidth.Gpm N).index : ℤ) - (fiber N (finiteBasePlace N 0)).card -
        (fiber N (finiteBasePlace N 1728)).card - (fiber N (inftyBasePlace N)).card ≤
      Divisor.degree (differentialDivisor N (D_j_ne_zero N)) := by
  classical
  let D := differentialDivisor N (D_j_ne_zero N)
  let T := (fiber N (finiteBasePlace N 0) ∪ fiber N (finiteBasePlace N 1728)) ∪
    fiber N (inftyBasePlace N)
  have hsum : (∑ P ∈ T, D P) =
      ((PrincipalCuspWidth.Gpm N).index : ℤ) - (fiber N (finiteBasePlace N 0)).card -
        (fiber N (finiteBasePlace N 1728)).card - (fiber N (inftyBasePlace N)).card := by
    change (∑ P ∈ (fiber N (finiteBasePlace N 0) ∪ fiber N (finiteBasePlace N 1728)) ∪
      fiber N (inftyBasePlace N), differentialDivisor N (D_j_ne_zero N) P) = _
    rw [Finset.sum_union (Finset.disjoint_union_left.mpr
      ⟨disjoint_finiteFiber_inftyFiber N 0, disjoint_finiteFiber_inftyFiber N 1728⟩),
      Finset.sum_union (disjoint_zeroFiber_1728Fiber N),
      sum_differentialDivisor_finiteFiber, sum_differentialDivisor_finiteFiber,
      sum_differentialDivisor_inftyFiber]
    ring
  have hdeg : (∑ P ∈ D.support ∪ T, D P) = Divisor.degree D := by
    rw [Divisor.degree_eq_sum]
    simp only [FunctionFieldGlobalResidue.deg_eq_one, Nat.cast_one, mul_one]
    symm
    apply Finset.sum_subset Finset.subset_union_left
    intro P _ hP
    exact not_ne_iff.mp (fun h => hP (Finsupp.mem_support_iff.mpr h))
  rw [← hsum, ← hdeg]
  apply Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
  intro P _ hP
  apply differentialDivisor_nonneg_of_not_mem_inftyFiber N P
  intro hinfty
  exact hP (Finset.mem_union_right _ hinfty)

theorem six_mul_level_mul_degree_differentialDivisor_ge (hN : 2 ≤ N) :
    (N : ℤ) * (PrincipalCuspWidth.Gpm N).index - 6 * (PrincipalCuspWidth.Gpm N).index ≤
      6 * (N : ℤ) * Divisor.degree (differentialDivisor N (D_j_ne_zero N)) := by
  have hd := degree_differentialDivisor_ge_three_fibers N
  have hz : (3 : ℤ) * (fiber N (finiteBasePlace N 0)).card ≤
      (PrincipalCuspWidth.Gpm N).index := by
    exact_mod_cast three_mul_card_zeroFiber_le N hN
  have hi : (2 : ℤ) * (fiber N (finiteBasePlace N 1728)).card ≤
      (PrincipalCuspWidth.Gpm N).index := by
    exact_mod_cast two_mul_card_1728Fiber_le N hN
  have hc : (N : ℤ) * (fiber N (inftyBasePlace N)).card ≤
      (PrincipalCuspWidth.Gpm N).index := by
    exact_mod_cast level_mul_card_inftyFiber_le N
  have hNz := mul_le_mul_of_nonneg_left hz (show 0 ≤ 2 * (N : ℤ) by positivity)
  have hNi := mul_le_mul_of_nonneg_left hi (show 0 ≤ 3 * (N : ℤ) by positivity)
  have hNd := mul_le_mul_of_nonneg_left hd (show 0 ≤ 6 * (N : ℤ) by positivity)
  nlinarith

theorem six_mul_level_mul_degree_any_differentialDivisor_ge (hN : 2 ≤ N)
    {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    (N : ℤ) * (PrincipalCuspWidth.Gpm N).index - 6 * (PrincipalCuspWidth.Gpm N).index ≤
      6 * (N : ℤ) * Divisor.degree (differentialDivisor N hω) := by
  rw [differentialDivisor_degree_eq_j N hω]
  exact six_mul_level_mul_degree_differentialDivisor_ge N hN

end IntervalsTuran.OriginalProof.Section2.FunctionFieldRamificationSum
