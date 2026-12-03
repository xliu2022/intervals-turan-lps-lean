/-
Copyright (c) 2026 QudeLeap.
Released under Apache 2.0 license as described in LICENSE in this directory.

Derived from QudeLeap/Lean-QECert, commit c0ff74952c65b48e2ba5430fc4dfa4459d120440:
QEC/Coding/ExpanderCodes/LPSRamanujanTraceBridge.lean
https://github.com/QudeLeap/Lean-QECert/blob/c0ff74952c65b48e2ba5430fc4dfa4459d120440/QEC/Coding/ExpanderCodes/LPSRamanujanTraceBridge.lean

Modified for IntervalsTuran on 2026-11-26: extracted only the family-independent finite-sum and Chebyshev/Hecke growth lemmas; replaced broad QEC imports by the two minimal local modules.
The upstream namespace and theorem proof bodies are retained unless an
explicit compatibility change is recorded in the import manifest.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.QECert.MomentBound
public import IntervalsTuran.OriginalProof.Vendor.QECert.HeckePolynomial

set_option autoImplicit false

@[expose] public section

open Polynomial Filter Asymptotics

namespace QEC.Coding.TannerLiftedProduct

/-- If every term in a finite real sum is at least `-B`, no individual
term can exceed the total by more than the worst possible contribution of
the remaining terms. -/
theorem term_le_sum_add_card_sub_one_mul_of_lower_bound
    {I : Type*} [Fintype I] [DecidableEq I]
    (f : I → ℝ) (B : ℝ) (i : I)
    (hLower : ∀ j, -B ≤ f j) :
    f i ≤ ∑ j, f j + ((Fintype.card I - 1 : ℕ) : ℝ) * B := by
  have hRest : ∑ _j ∈ Finset.univ.erase i, -B ≤
      ∑ j ∈ Finset.univ.erase i, f j := by
    exact Finset.sum_le_sum fun j _hj => hLower j
  simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
    nsmul_eq_mul, Finset.card_univ] at hRest
  have hSplit : ∑ j, f j = f i + ∑ j ∈ Finset.univ.erase i, f j := by
    calc
      ∑ j, f j = ∑ j ∈ Finset.univ.erase i, f j + f i :=
        (Finset.sum_erase_add Finset.univ f (Finset.mem_univ i)).symm
      _ = _ := add_comm _ _
  rw [hSplit]
  linarith

/-- Analytic Chebyshev endgame at any radius at least one. -/
theorem abs_le_of_chebyshevU_even_isBigO
    (x r : ℝ) (hr : 1 ≤ r)
    (h : ∀ s : ℝ, r < s →
      (fun n : ℕ =>
        (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x) =O[atTop]
          fun n : ℕ => s ^ (2 * n)) :
    |x| ≤ r := by
  by_contra hx
  have hxOne : 1 ≤ |x| := hr.trans (le_of_lt (lt_of_not_ge hx))
  have hPowers : ∀ s : ℝ, r < s →
      (fun n : ℕ => |x| ^ (2 * n)) =O[atTop]
        fun n : ℕ => s ^ (2 * n) := by
    intro s hs
    have hTerm : (fun n : ℕ => |x| ^ (2 * n)) =O[atTop]
        fun n : ℕ =>
          (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x := by
      apply isBigO_of_le atTop
      intro n
      rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg x) _)]
      exact (abs_pow_even_le_chebyshevU_even x n hxOne).trans
        (le_abs_self _)
    exact hTerm.trans (h s hs)
  exact hx (abs_le_of_forall_gt_evenPow_isBigO (x := x)
    (r := r) (by linarith) hPowers)

/-- Exponential control of even Chebyshev evaluations above one gives the
sharp interval `[-1,1]`. -/
theorem abs_le_one_of_chebyshevU_even_isBigO
    (x : ℝ)
    (h : ∀ s : ℝ, 1 < s →
      (fun n : ℕ =>
        (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x) =O[atTop]
          fun n : ℕ => s ^ (2 * n)) :
    |x| ≤ 1 :=
  abs_le_of_chebyshevU_even_isBigO x 1 (by norm_num) h

/-- Even Hecke growth at every rate above `r√p` bounds the eigenvalue by
`2r√p`, for any `r ≥ 1`. -/
theorem abs_le_two_mul_r_mul_sqrt_of_lpsHeckePolynomial_even_isBigO
    {p : ℝ} (hp : 0 < p) (lambda rBound : ℝ) (hrBound : 1 ≤ rBound)
    (h : ∀ t : ℝ, rBound * Real.sqrt p < t →
      (fun n : ℕ =>
        (lpsHeckePolynomial ℝ p (2 * n)).eval lambda) =O[atTop]
          fun n : ℕ => t ^ (2 * n)) :
    |lambda| ≤ 2 * rBound * Real.sqrt p := by
  let r := Real.sqrt p
  let x := lambda / (2 * r)
  have hr : 0 < r := Real.sqrt_pos.2 hp
  have hr0 : r ≠ 0 := hr.ne'
  have hlambda : 2 * r * x = lambda := by
    dsimp [x]
    field_simp
  have hU : ∀ s : ℝ, rBound < s →
      (fun n : ℕ =>
        (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x) =O[atTop]
          fun n : ℕ => s ^ (2 * n) := by
    intro s hs
    have hrs : rBound * r < r * s := by nlinarith
    have hraw := h (r * s) hrs
    have hscaled : (fun n : ℕ =>
        r ^ (2 * n) *
          (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x) =O[atTop]
        fun n : ℕ => (r * s) ^ (2 * n) := by
      apply hraw.congr'
      · filter_upwards [] with n
        rw [← hlambda, lpsHeckePolynomial_eval_two_mul_sqrt_mul hp.le]
        rfl
      · exact EventuallyEq.rfl
    have hdiv := (isBigO_mul_iff_isBigO_div
      (l := atTop)
      (f := fun n : ℕ => r ^ (2 * n))
      (g := fun n : ℕ =>
        (Polynomial.Chebyshev.U ℝ (2 * (n : ℤ))).eval x)
      (h := fun n : ℕ => (r * s) ^ (2 * n))
      (Eventually.of_forall fun n => pow_ne_zero _ hr0)).mp hscaled
    apply hdiv.congr' EventuallyEq.rfl
    filter_upwards [] with n
    rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ hr0)]
  have hx := abs_le_of_chebyshevU_even_isBigO x rBound hrBound hU
  rw [← hlambda, abs_mul, abs_mul, abs_of_pos hr]
  norm_num
  dsimp [r] at hr ⊢
  nlinarith [abs_nonneg x]

/-- Sharp Hecke-growth criterion for the Ramanujan interval. -/
theorem abs_le_two_mul_sqrt_of_lpsHeckePolynomial_even_isBigO
    {p : ℝ} (hp : 0 < p) (lambda : ℝ)
    (h : ∀ t : ℝ, Real.sqrt p < t →
      (fun n : ℕ =>
        (lpsHeckePolynomial ℝ p (2 * n)).eval lambda) =O[atTop]
          fun n : ℕ => t ^ (2 * n)) :
    |lambda| ≤ 2 * Real.sqrt p := by
  simpa using abs_le_two_mul_r_mul_sqrt_of_lpsHeckePolynomial_even_isBigO
    hp lambda 1 (by norm_num) (by simpa using h)

/-- A linear factor times `pⁿ` is exponentially bounded at every even-power
rate whose base is strictly larger than `√p`. -/
theorem odd_mul_pow_isBigO_evenPow
    {p t : ℝ} (hp : 0 ≤ p) (ht : Real.sqrt p < t) :
    (fun n : ℕ => ((2 * n + 1 : ℕ) : ℝ) * p ^ n) =O[atTop]
      fun n : ℕ => t ^ (2 * n) := by
  have ht0 : 0 < t := (Real.sqrt_nonneg p).trans_lt ht
  have hpt : |p| < t ^ 2 := by
    rw [abs_of_nonneg hp]
    have hs := mul_self_lt_mul_self (Real.sqrt_nonneg p) ht
    rw [← pow_two, Real.sq_sqrt hp, ← pow_two] at hs
    exact hs
  have hn := (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt
    (R := ℝ) 1 hpt).isBigO
  have hconst := (isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt
    (R := ℝ) 0 hpt).isBigO
  have hsum := (hn.const_mul_left 2).add hconst
  apply hsum.congr'
  · filter_upwards [] with n
    norm_num
    ring
  · filter_upwards [] with n
    rw [pow_mul]


end QEC.Coding.TannerLiftedProduct
