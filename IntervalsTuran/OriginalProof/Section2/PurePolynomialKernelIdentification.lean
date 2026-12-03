/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CyclicRootProductRigidity
public import IntervalsTuran.OriginalProof.Section2.CyclicResultantAlgebra

/-! # Identify a geometric kernel polynomial with the pure point-count polynomial

This argument uses exact cyclic resultants over the rationals.  A polynomial
whose roots all have one fixed norm greater than one is rigid under these
products. Equality of degrees removes possible zero roots. Consequently the
geometric rational kernel polynomial is the already constructed integral
pure polynomial, without another Picard comparison or descent argument.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace IntervalsTuran.OriginalProof.Section2.PurePolynomialKernelIdentification
open Polynomial

theorem eq_of_same_degree_and_cyclic_products
    (P Q : ℂ[X]) (hP : P.Monic) (hQ : Q.Monic)
    (hdeg : P.natDegree = Q.natDegree)
    (c : ℝ) (hc : 1 < c) (hQr : ∀ z ∈ Q.roots, ‖z‖ = c)
    (hprod : ∀ n : ℕ, 0 < n →
      (P.roots.map (fun z => 1 - z ^ n)).prod =
        (Q.roots.map (fun z => 1 - z ^ n)).prod) : P = Q := by
  classical
  have hf := Multiset.filter_ne_zero_eq_of_forall_prod_one_sub_pow_eq
    P.roots Q.roots c hc hQr hprod
  have hcard : (P.roots.filter (fun z => z ≠ 0)).card = P.roots.card := by
    rw [hf, IsAlgClosed.card_roots_eq_natDegree, IsAlgClosed.card_roots_eq_natDegree, hdeg]
  have hself : P.roots.filter (fun z => z ≠ 0) = P.roots :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hcard.ge
  have hroots : P.roots = Q.roots := hself.symm.trans hf
  rw [(IsAlgClosed.splits P).eq_prod_roots_of_monic hP,
    (IsAlgClosed.splits Q).eq_prod_roots_of_monic hQ, hroots]

theorem rational_resultant_X_pow_sub_one_eq_prod
    (P : ℚ[X]) (hP : P.Monic) (heven : Even P.natDegree) (n : ℕ) :
    (((X ^ n - 1 : ℚ[X]).resultant P : ℚ) : ℂ) =
      ((P.map (algebraMap ℚ ℂ)).roots.map (fun z => 1 - z ^ n)).prod := by
  set G : ℚ[X] := X ^ n - 1 with hG
  set Pc : ℂ[X] := P.map (algebraMap ℚ ℂ) with hPc
  have hGdeg : G.natDegree = n := by
    rw [hG, ← C_1, natDegree_X_pow_sub_C]
  have hGc : G.map (algebraMap ℚ ℂ) = X ^ n - 1 := by
    rw [hG, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
  have hGcdeg : (X ^ n - 1 : ℂ[X]).natDegree = n := by
    rw [← C_1, natDegree_X_pow_sub_C]
  have hPcm : Pc.Monic := hP.map _
  have hPcdeg : Pc.natDegree = P.natDegree := hP.natDegree_map _
  have h1 : (((G.resultant P : ℚ)) : ℂ) =
      (X ^ n - 1 : ℂ[X]).resultant Pc n P.natDegree := by
    show (algebraMap ℚ ℂ) (G.resultant P G.natDegree P.natDegree) = _
    rw [← resultant_map_map, hGc, hGdeg]
  have h2 : (X ^ n - 1 : ℂ[X]).resultant Pc n P.natDegree =
      Pc.resultant (X ^ n - 1) Pc.natDegree n := by
    rw [resultant_comm, hPcdeg, Even.neg_one_pow (heven.mul_left n), one_mul]
  have h3 : Pc.resultant (X ^ n - 1) Pc.natDegree n =
      (Pc.roots.map (fun z => z ^ n - 1)).prod := by
    rw [resultant_eq_prod_eval Pc (X ^ n - 1) n hGcdeg.le (IsAlgClosed.splits Pc),
      hPcm.leadingCoeff, one_pow, one_mul]
    simp
  have h4 : (Pc.roots.map (fun z => z ^ n - 1)).prod =
      (Pc.roots.map (fun z => 1 - z ^ n)).prod := by
    have hcard : Multiset.card Pc.roots = P.natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hPcdeg]
    have hneg : Pc.roots.map (fun z => z ^ n - 1) =
        (Pc.roots.map (fun z => 1 - z ^ n)).map Neg.neg := by
      rw [Multiset.map_map]; congr 1; funext z; simp
    rw [hneg, Multiset.prod_map_neg, Multiset.card_map, hcard, Even.neg_one_pow heven, one_mul]
  rw [h1, h2, h3, h4]

theorem rational_eq_integral_of_cyclic_resultants
    (Q : ℚ[X]) (P : ℤ[X]) (hQ : Q.Monic) (hP : P.Monic)
    (hdeg : Q.natDegree = P.natDegree) (heven : Even P.natDegree)
    (c : ℝ) (hc : 1 < c) (hpure : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ = c)
    (hcycles : ∀ n : ℕ, 0 < n →
      (X ^ n - 1 : ℚ[X]).resultant Q = (((X ^ n - 1 : ℤ[X]).resultant P : ℤ) : ℚ)) :
    Q = P.map (Int.castRingHom ℚ) := by
  have hcomplex : Q.map (algebraMap ℚ ℂ) = P.map (Int.castRingHom ℂ) := by
    have hdeg' : (Q.map (algebraMap ℚ ℂ)).natDegree =
        (P.map (Int.castRingHom ℂ)).natDegree := by
      rw [hQ.natDegree_map, hP.natDegree_map, hdeg]
    apply eq_of_same_degree_and_cyclic_products _ _ (hQ.map _) (hP.map _) hdeg' c hc hpure
    intro n hn
    rw [← rational_resultant_X_pow_sub_one_eq_prod Q hQ (by rwa [hdeg]),
      ← CyclicResultantAlgebra.resultant_X_pow_sub_one_eq_prod P hP heven]
    exact_mod_cast hcycles n hn
  apply Polynomial.map_injective (algebraMap ℚ ℂ) (algebraMap ℚ ℂ).injective
  rw [hcomplex, Polynomial.map_map]
  congr 1

theorem identify_of_kernel_counts
    {M : Type*} [AddCommGroup M] (T : M →+ M) (R : Type*) [Field R]
    (Q : ℚ[X]) (P : ℤ[X]) (hQ : Q.Monic) (hP : P.Monic)
    (hdeg : Q.natDegree = P.natDegree) (heven : Even P.natDegree)
    (c : ℝ) (hc : 1 < c) (hpure : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ = c)
    (hkernel : ∀ G : ℤ[X], G.Monic → ((G.coeff 0 : ℤ) : R) ≠ 0 →
      Finite (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ∧
      (Nat.card (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
        (G.map (Int.castRingHom ℚ)).resultant Q)
    (hcycles : ∀ n : ℕ, 0 < n →
      (X ^ n - 1 : ℤ[X]).resultant P = Nat.card (Function.fixedPoints (⇑T)^[n])) :
    Q = P.map (Int.castRingHom ℚ) := by
  apply rational_eq_integral_of_cyclic_resultants Q P hQ hP hdeg heven c hc hpure
  intro n hn
  have hG0 : ((((X ^ n - 1 : ℤ[X]).coeff 0) : ℤ) : R) ≠ 0 := by
    simp [Polynomial.coeff_X_pow, hn.ne', hn.ne]
  have hk := (hkernel (X ^ n - 1) (monic_X_pow_sub_one hn.ne') hG0).2
  have hmap : (X ^ n - 1 : ℤ[X]).map (Int.castRingHom ℚ) = X ^ n - 1 := by simp
  rw [hmap] at hk
  rw [← hk, Nat.card_congr (CyclicResultantAlgebra.kerEquivFixedPoints T n), hcycles n hn]
  simp

end IntervalsTuran.OriginalProof.Section2.PurePolynomialKernelIdentification

#print axioms IntervalsTuran.OriginalProof.Section2.PurePolynomialKernelIdentification.identify_of_kernel_counts
