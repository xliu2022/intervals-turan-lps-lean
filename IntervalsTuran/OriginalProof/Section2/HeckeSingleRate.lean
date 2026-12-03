/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckeSpectralBridge

/-!
# The precise spectral interval obtained from one Hecke growth rate

A single even-power growth rate `t > sqrt p` bounds the spectral values by
`t + p/t`. The proof uses the positive characteristic roots and the genuine
finite-spectrum cancellation estimate. It assumes the trace growth estimate;
it does not supply a new arithmetic estimate for the LPS cusp form.
-/

@[expose] public section

open Filter Asymptotics Polynomial
open scoped BigOperators

namespace IntervalsTuran.OriginalProof.Section2.Hecke

open QEC.Coding.TannerLiftedProduct

noncomputable section

/-- At the sum of two characteristic roots, the Hecke recurrence has this
first-order form. Both roots and their product are actual real numbers. -/
theorem eval_succ_at_sum (s u : ℝ) : ∀ n : ℕ,
    (polynomial (s*u) (n+1)).eval (s+u) =
      s * (polynomial (s*u) n).eval (s+u) + u^(n+1)
  | 0 => by simp
  | n+1 => by
      rw [show n+1+1 = n+2 by omega,
        lpsHeckePolynomial_eval_add_two, eval_succ_at_sum s u n]
      simp only [pow_succ]
      ring

/-- Nonnegative characteristic roots give an exponential lower bound. -/
theorem pow_le_eval_at_sum {s u : ℝ} (hs : 0 ≤ s) (hu : 0 ≤ u) :
    ∀ n : ℕ, s^n ≤ (polynomial (s*u) n).eval (s+u)
  | 0 => by simp
  | n+1 => by
      rw [eval_succ_at_sum, pow_succ']
      exact (mul_le_mul_of_nonneg_left (pow_le_eval_at_sum hs hu n) hs).trans
        (le_add_of_nonneg_right (pow_nonneg hu _))

theorem eval_neg (p x : ℝ) : ∀ n : ℕ,
    (polynomial p n).eval (-x) = (-1 : ℝ)^n * (polynomial p n).eval x
  | 0 => by simp
  | 1 => by simp
  | n+2 => by
      rw [lpsHeckePolynomial_eval_add_two, lpsHeckePolynomial_eval_add_two,
        eval_neg p x (n+1), eval_neg p x n]
      simp only [pow_add, pow_one, pow_two]
      ring

theorem eval_even_abs (p x : ℝ) (n : ℕ) :
    (polynomial p (2*n)).eval |x| = (polynomial p (2*n)).eval x := by
  by_cases hx : 0 ≤ x
  · rw [abs_of_nonneg hx]
  · rw [abs_of_nonpos (le_of_not_ge hx), eval_neg]
    simp [pow_mul]

/-- If `x > t+p/t`, its two positive characteristic roots include one
strictly larger than `t`. This is the exact threshold used below. -/
theorem exists_roots_of_gt_add_div {p t x : ℝ}
    (hp : 0 < p) (ht : 0 < t) (hx : t + p/t < x) :
    ∃ s u : ℝ, t < s ∧ 0 ≤ u ∧ s*u = p ∧ s+u = x := by
  have hd : 0 < p/t := div_pos hp ht
  have hdt : p/t*t = p := div_mul_cancel₀ p ht.ne'
  have hx0 : 0 < x := (add_pos ht hd).trans hx
  have hdisc : 0 ≤ x^2 - 4*p := by
    have hsq := mul_self_lt_mul_self (add_nonneg ht.le hd.le) hx
    nlinarith [sq_nonneg (t - p/t)]
  let r := Real.sqrt (x^2 - 4*p)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r^2 = x^2 - 4*p := Real.sq_sqrt hdisc
  have hrx : r < x := (Real.sqrt_lt' hx0).mpr (by linarith)
  let s := (x+r)/2
  let u := (x-r)/2
  have hu : 0 ≤ u := by dsimp [u]; linarith
  have hus : u ≤ s := by dsimp [u,s]; linarith
  have hprod : s*u = p := by dsimp [s,u]; nlinarith [hr2]
  have hsum : s+u = x := by dsimp [s,u]; ring
  have hst : t < s := by
    by_contra h
    have hst' : s ≤ t := le_of_not_gt h
    have hut : u ≤ t := hus.trans hst'
    have hmul := mul_nonneg (sub_nonneg.mpr hst') (sub_nonneg.mpr hut)
    have hxt := mul_lt_mul_of_pos_right hx ht
    nlinarith
  exact ⟨s,u,hst,hu,hprod,hsum⟩

theorem le_of_evenPow_isBigO {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (h : (fun n : ℕ => s^(2*n)) =O[atTop] fun n : ℕ => t^(2*n)) : s ≤ t := by
  have hsq : (fun n : ℕ => |s^2|^n) =O[atTop] fun n : ℕ => (t^2)^n := by
    simpa only [abs_of_nonneg (sq_nonneg s), pow_mul] using h
  have hle := abs_le_of_pow_isBigO (sq_pos_of_pos ht) hsq
  rw [abs_of_nonneg (sq_nonneg s)] at hle
  nlinarith

/-- The exact individual spectral bound from one exponential rate.
The stronger hypothesis `sqrt p < t` is only needed later to absorb
finite-spectrum cancellation; this scalar implication needs `t > 0`. -/
theorem abs_le_add_div_of_singleRate {p t x : ℝ} (hp : 0 < p) (ht : 0 < t)
    (h : (fun n : ℕ => (polynomial p (2*n)).eval x) =O[atTop]
      fun n : ℕ => t^(2*n)) : |x| ≤ t + p/t := by
  by_contra hx
  obtain ⟨s,u,hs,hu,hprod,hsum⟩ := exists_roots_of_gt_add_div hp ht (lt_of_not_ge hx)
  have hs0 : 0 ≤ s := (ht.trans hs).le
  have hpower : (fun n : ℕ => s^(2*n)) =O[atTop]
      fun n : ℕ => (polynomial p (2*n)).eval x := by
    apply isBigO_of_le atTop
    intro n
    rw [Real.norm_of_nonneg (pow_nonneg hs0 _), Real.norm_eq_abs]
    calc
      s^(2*n) ≤ (polynomial (s*u) (2*n)).eval (s+u) := pow_le_eval_at_sum hs0 hu _
      _ = (polynomial p (2*n)).eval x := by rw [hprod,hsum,eval_even_abs]
      _ ≤ |(polynomial p (2*n)).eval x| := le_abs_self _
  exact (not_le_of_gt hs) (le_of_evenPow_isBigO hs0 ht (hpower.trans h))

/-- The proved universal lower bound absorbs cancellation at any fixed
rate strictly larger than `sqrt p`. -/
theorem singleRate_of_sum_singleRate
    {I : Type*} [Fintype I] [DecidableEq I] {p t : ℝ}
    (hp : 0 < p) (ht : Real.sqrt p < t) (μ : I → ℝ)
    (hsum : (fun n : ℕ => ∑ i, (polynomial p (2*n)).eval (μ i)) =O[atTop]
      fun n : ℕ => t^(2*n)) (i : I) :
    (fun n : ℕ => (polynomial p (2*n)).eval (μ i)) =O[atTop]
      fun n : ℕ => t^(2*n) := by
  have hterm : (fun n : ℕ => (polynomial p (2*n)).eval (μ i)) =O[atTop]
      fun n : ℕ => |∑ j, (polynomial p (2*n)).eval (μ j)| +
        (Fintype.card I : ℝ) * (((2*n+1 : ℕ) : ℝ) * p^n) := by
    apply isBigO_of_le atTop
    intro n
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact abs_eval_le_abs_sum_add_card_mul hp μ n i
  exact hterm.trans (hsum.abs_left.add
    ((odd_mul_pow_isBigO_evenPow hp.le ht).const_mul_left (Fintype.card I : ℝ)))

theorem abs_le_add_div_of_sum_singleRate
    {I : Type*} [Fintype I] [DecidableEq I] {p t : ℝ}
    (hp : 0 < p) (ht : Real.sqrt p < t) (μ : I → ℝ)
    (hsum : (fun n : ℕ => ∑ i, (polynomial p (2*n)).eval (μ i)) =O[atTop]
      fun n : ℕ => t^(2*n)) (i : I) : |μ i| ≤ t + p/t :=
  abs_le_add_div_of_singleRate hp ((Real.sqrt_nonneg p).trans_lt ht)
    (singleRate_of_sum_singleRate hp ht μ hsum i)

section RealOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem norm_le_of_trace_singleRate (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    {p t : ℝ} (hp : 0 < p) (ht : Real.sqrt p < t)
    (htrace : (fun n : ℕ => LinearMap.trace ℝ E (aeval T (polynomial p (2*n)))) =O[atTop]
      fun n : ℕ => t^(2*n)) (v : E) : ‖T v‖ ≤ (t + p/t) * ‖v‖ := by
  have ht0 : 0 < t := (Real.sqrt_nonneg p).trans_lt ht
  have hsum : (fun n : ℕ => ∑ i : Fin (Module.finrank ℝ E),
      (polynomial p (2*n)).eval (hT.eigenvalues rfl i)) =O[atTop]
        fun n : ℕ => t^(2*n) := by
    simpa only [trace_polynomial_eq_sum T hT] using htrace
  apply symmetric_norm_le_of_eigenvector_bound T hT (by positivity) ?_ v
  intro μ w hw he
  have hμ : Module.End.HasEigenvalue T μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hw⟩
  obtain ⟨i,hi⟩ := hT.exists_eigenvalues_eq rfl hμ
  change hT.eigenvalues rfl i = μ at hi
  simpa only [hi] using abs_le_add_div_of_sum_singleRate hp ht (hT.eigenvalues rfl) hsum i

end RealOperator

theorem sqrt_137_lt_49_div_4 : Real.sqrt 137 < (49 : ℝ)/4 :=
  (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 49/4)).mpr (by norm_num)

theorem rate_49_div_4_bound_lt : (49 : ℝ)/4 + 137 / ((49 : ℝ)/4) < 47/2 := by
  norm_num

end

end IntervalsTuran.OriginalProof.Section2.Hecke

namespace IntervalsTuran.Spectral.FiniteCayley

open IntervalsTuran.OriginalProof.Section2

/-- A single actual restricted Hecke trace rate gives the exact interval. -/
theorem hasZeroSumBound_of_singleRateHeckeTrace (G : FiniteCayley)
    {p t : ℝ} (hp : 0 < p) (ht : Real.sqrt p < t)
    (htrace : (fun n : ℕ => G.zeroSumHeckeTrace p (2*n)) =O[atTop]
      fun n : ℕ => t^(2*n)) : G.HasZeroSumBound (t + p/t) := by
  intro f hf
  let v : G.zeroSumSpace := ⟨WithLp.toLp 2 f,hf⟩
  have hnorm := Hecke.norm_le_of_trace_singleRate G.adjacencyOnZeroSum
    G.adjacencyOnZeroSum_isSymmetric hp ht htrace v
  change ‖WithLp.toLp 2 (G.adjacency f)‖ ≤ (t + p/t) * ‖WithLp.toLp 2 f‖ at hnorm
  simpa only [G.norm_toLp_eq_l2Norm] using hnorm

end IntervalsTuran.Spectral.FiniteCayley
