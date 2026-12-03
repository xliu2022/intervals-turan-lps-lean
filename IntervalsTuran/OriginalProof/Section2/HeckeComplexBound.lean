/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.QECert.HeckePolynomial

/-!
# Complex coefficient bounds from real Hecke eigenvalues

The even Hecke polynomial bound on the Ramanujan interval transfers along
the real-to-complex embedding. The finite-sum estimate keeps its constant
explicit, so it can be applied to the actual Fourier expansion of a cusp
form in a genuine Hecke eigenbasis.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.Hecke

open QEC.Coding.TannerLiftedProduct Polynomial

theorem complex_eval_ofReal (p x : ℝ) (n : ℕ) :
    (lpsHeckePolynomial ℂ (p : ℂ) n).eval (x : ℂ) =
      Complex.ofReal ((lpsHeckePolynomial ℝ p n).eval x) := by
  simpa [lpsHeckePolynomial, Polynomial.map_dickson, Complex.ofRealHom] using
    (Polynomial.eval_map_apply (p := Polynomial.dickson 2 p n)
      Complex.ofRealHom x)

theorem norm_complex_eval_even_le {p : ℝ} (hp : 0 < p) (x : ℝ)
    (hx : |x| ≤ 2 * Real.sqrt p) (n : ℕ) :
    ‖(lpsHeckePolynomial ℂ (p : ℂ) (2*n)).eval (x : ℂ)‖ ≤
      ((2*n+1 : ℕ) : ℝ) * p^n := by
  rw [complex_eval_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact abs_lpsHeckePolynomial_eval_even_le_of_ramanujan hp x hx n

/-- The coefficient constant is the finite sum of products of the two
actual expansion coefficients. No uniformity in the cusp space is needed. -/
theorem norm_sum_even_le {I : Type*} [Fintype I]
    {p : ℝ} (hp : 0 < p) (lambda : I → ℝ)
    (hbound : ∀ i, |lambda i| ≤ 2 * Real.sqrt p)
    (a b : I → ℂ) (n : ℕ) :
    ‖∑ i, a i * (lpsHeckePolynomial ℂ (p : ℂ) (2*n)).eval (lambda i : ℂ) * b i‖ ≤
      (∑ i, ‖a i‖ * ‖b i‖) * (((2*n+1 : ℕ) : ℝ) * p^n) := by
  classical
  calc
    _ ≤ ∑ i, ‖a i *
        (lpsHeckePolynomial ℂ (p : ℂ) (2*n)).eval (lambda i : ℂ) * b i‖ :=
      norm_sum_le _ _
    _ ≤ ∑ i, (‖a i‖ * ‖b i‖) * (((2*n+1 : ℕ) : ℝ) * p^n) := by
      apply Finset.sum_le_sum
      intro i _
      simp only [norm_mul]
      calc
        _ ≤ (‖a i‖ * (((2*n+1 : ℕ) : ℝ) * p^n)) * ‖b i‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left
              (norm_complex_eval_even_le hp (lambda i) (hbound i) n) (norm_nonneg _))
            (norm_nonneg _)
        _ = _ := by ring
    _ = _ := (Finset.sum_mul ..).symm

end IntervalsTuran.OriginalProof.Section2.Hecke
