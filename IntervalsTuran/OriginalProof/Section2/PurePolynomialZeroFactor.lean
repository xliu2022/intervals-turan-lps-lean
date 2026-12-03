/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PurePolynomialKernelIdentification

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Polynomial

namespace IntervalsTuran.OriginalProof.Section2.PurePolynomialZeroFactor

/-- Equality of cyclic root products identifies the polynomial up to its
zero roots. The pure polynomial has no zero root because its root norm is
strictly greater than one. No equality of degrees is assumed. -/
theorem exists_eq_X_pow_mul_of_cyclic_products
    (Q P : ℂ[X]) (hQ : Q.Monic) (hP : P.Monic)
    (c : ℝ) (hc : 1 < c) (hpure : ∀ z ∈ P.roots, ‖z‖ = c)
    (hprod : ∀ n : ℕ, 0 < n →
      (Q.roots.map (fun z => 1 - z ^ n)).prod =
        (P.roots.map (fun z => 1 - z ^ n)).prod) :
    ∃ k : ℕ, Q = X ^ k * P := by
  classical
  have hf := Multiset.filter_ne_zero_eq_of_forall_prod_one_sub_pow_eq
    Q.roots P.roots c hc hpure hprod
  have hd : Q.roots = Multiset.replicate (Q.roots.count 0) 0 + P.roots := by
    have hh := Multiset.filter_add_not (fun z : ℂ => z = 0) Q.roots
    rw [Multiset.filter_eq', hf] at hh
    exact hh.symm
  refine ⟨Q.roots.count 0, ?_⟩
  conv_lhs =>
    rw [(IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ, hd,
      Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
      C_0, sub_zero, Multiset.prod_replicate,
      ← (IsAlgClosed.splits P).eq_prod_roots_of_monic hP]

theorem exists_rational_eq_X_pow_integral_of_cyclic_resultants
    (Q : ℚ[X]) (P : ℤ[X]) (hQ : Q.Monic) (hP : P.Monic)
    (hQeven : Even Q.natDegree) (hPeven : Even P.natDegree)
    (c : ℝ) (hc : 1 < c)
    (hpure : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ = c)
    (hcycles : ∀ n : ℕ, 0 < n →
      (X ^ n - 1 : ℚ[X]).resultant Q =
        (((X ^ n - 1 : ℤ[X]).resultant P : ℤ) : ℚ)) :
    ∃ k : ℕ, Q = (X ^ k * P).map (Int.castRingHom ℚ) := by
  obtain ⟨k, hk⟩ := exists_eq_X_pow_mul_of_cyclic_products
    (Q.map (algebraMap ℚ ℂ)) (P.map (Int.castRingHom ℂ)) (hQ.map _) (hP.map _)
    c hc hpure (fun n hn => by
      rw [← PurePolynomialKernelIdentification.rational_resultant_X_pow_sub_one_eq_prod Q hQ hQeven,
        ← CyclicResultantAlgebra.resultant_X_pow_sub_one_eq_prod P hP hPeven]
      exact_mod_cast hcycles n hn)
  refine ⟨k, ?_⟩
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [hk, Polynomial.map_map]
  have hcomp : (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ :=
    RingHom.ext_int _ _
  rw [hcomp, Polynomial.map_mul, Polynomial.map_pow, map_X]

/-- Actual rational geometric kernel counts and pure cyclic fixed-point
counts agree up to zero roots, without comparing two different genera. -/
theorem exists_zero_factor_of_kernel_counts
    {M : Type*} [AddCommGroup M] (T : M →+ M) (R : Type*) [Field R]
    (Q : ℚ[X]) (P : ℤ[X]) (hQ : Q.Monic) (hP : P.Monic)
    (hQeven : Even Q.natDegree) (hPeven : Even P.natDegree)
    (c : ℝ) (hc : 1 < c)
    (hpure : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ = c)
    (hkernel : ∀ G : ℤ[X], G.Monic → ((G.coeff 0 : ℤ) : R) ≠ 0 →
      Finite (aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ∧
      (Nat.card (aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
        (G.map (Int.castRingHom ℚ)).resultant Q)
    (hcycles : ∀ n : ℕ, 0 < n →
      (X ^ n - 1 : ℤ[X]).resultant P = Nat.card (Function.fixedPoints (⇑T)^[n])) :
    ∃ k : ℕ, Q = (X ^ k * P).map (Int.castRingHom ℚ) := by
  apply exists_rational_eq_X_pow_integral_of_cyclic_resultants
    Q P hQ hP hQeven hPeven c hc hpure
  intro n hn
  have hG0 : ((((X ^ n - 1 : ℤ[X]).coeff 0) : ℤ) : R) ≠ 0 := by
    simp [Polynomial.coeff_X_pow, hn.ne', hn.ne]
  have hk := (hkernel (X ^ n - 1) (monic_X_pow_sub_one hn.ne') hG0).2
  have hmap : (X ^ n - 1 : ℤ[X]).map (Int.castRingHom ℚ) = X ^ n - 1 := by simp
  rw [hmap] at hk
  rw [← hk, Nat.card_congr (CyclicResultantAlgebra.kerEquivFixedPoints T n), hcycles n hn]
  simp

end IntervalsTuran.OriginalProof.Section2.PurePolynomialZeroFactor

#print axioms IntervalsTuran.OriginalProof.Section2.PurePolynomialZeroFactor.exists_zero_factor_of_kernel_counts
