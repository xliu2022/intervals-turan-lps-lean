/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Polynomial.PartialFractions
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Algebraic.Basic

/-! # Rational functions are spanned by polynomials and their linear pole terms

This is a direct use of Mathlib's polynomial partial fractions. It keeps the
original scalar algebra and works in any field containing a transcendental
element over an algebraically closed field.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.RationalFunctionPartialFractions

open Polynomial
open scoped IntermediateField

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

theorem degree_lt_linear_eq_C {p : Polynomial K} {a : K}
    (hp : p.degree < (X - C a).degree) : p = C (p.coeff 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp
  have hd : p.natDegree < 1 := by
    rw [degree_eq_natDegree hp0, degree_X_sub_C] at hp
    exact WithBot.coe_lt_coe.mp hp
  exact eq_C_of_natDegree_eq_zero (by omega)

theorem mem_submodule_of_div_aeval (t : F) (ht : Transcendental K t)
    (S : Submodule K F)
    (hpoly : ∀ p : Polynomial K, aeval t p ∈ S)
    (hpole : ∀ a : K, ∀ n : ℕ, ((t - algebraMap K F a)⁻¹) ^ (n + 1) ∈ S)
    (p q : Polynomial K) : aeval t p / aeval t q ∈ S := by
  classical
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  let : Algebra (Polynomial K) F := (aeval t).toRingHom.toAlgebra
  have hmap (r : Polynomial K) : algebraMap (Polynomial K) F r = aeval t r := rfl
  have hlinear (a : K) : t - algebraMap K F a ≠ 0 := by
    intro h
    apply ht
    rw [sub_eq_zero.mp h]
    exact isAlgebraic_algebraMap a
  have hmonic (a : K) (_ : a ∈ q.roots.toFinset) : (X - C a : Polynomial K).Monic :=
    monic_X_sub_C a
  have hcop : Set.Pairwise (q.roots.toFinset : Set K)
      (fun a b => IsCoprime (X - C a) (X - C b)) := by
    intro a _ b _ hab
    exact isCoprime_X_sub_C_of_isUnit_sub ((sub_ne_zero.mpr hab).isUnit)
  have hinv (a : K) (_ : a ∈ q.roots.toFinset) :
      (t - algebraMap K F a)⁻¹ * algebraMap (Polynomial K) F (X - C a) = 1 := by
    rw [hmap]
    simp only [map_sub, aeval_X, aeval_C]
    exact inv_mul_cancel₀ (hlinear a)
  obtain ⟨Q, R, hR, hdecomp⟩ :=
    mul_prod_pow_inverse_eq_quo_add_sum_rem_mul_pow_inverse
      (K := F) (C (q.leadingCoeff)⁻¹ * p) hmonic hcop
      (fun a => rootMultiplicity a q) hinv
  have hqfactor : q = C q.leadingCoeff *
      ∏ a ∈ q.roots.toFinset, (X - C a) ^ rootMultiplicity a q := by
    conv_lhs => rw [(IsAlgClosed.splits q).eq_prod_roots]
    rw [prod_multiset_root_eq_finset_root]
  have hden : aeval t q = algebraMap K F q.leadingCoeff *
      ∏ a ∈ q.roots.toFinset,
        (t - algebraMap K F a) ^ rootMultiplicity a q := by
    conv_lhs => rw [hqfactor]
    simp only [map_mul, aeval_C, map_prod, map_pow, map_sub, aeval_X]
  have hnormalize : aeval t p / aeval t q =
      algebraMap (Polynomial K) F (C (q.leadingCoeff)⁻¹ * p) *
        ∏ a ∈ q.roots.toFinset, (t - algebraMap K F a)⁻¹ ^ rootMultiplicity a q := by
    rw [hden, hmap]
    simp only [div_eq_mul_inv, mul_inv, Finset.prod_inv_distrib, inv_pow,
      map_mul, aeval_C, map_inv₀]
    ring
  rw [hnormalize, hdecomp]
  apply S.add_mem
  · rw [hmap]
    exact hpoly Q
  · apply S.sum_mem
    intro a ha
    apply S.sum_mem
    intro n _
    rw [hmap, degree_lt_linear_eq_C (hR a ha n), aeval_C]
    simpa only [Algebra.smul_def] using S.smul_mem ((R a n).coeff 0) (hpole a n.val)

theorem mem_submodule_of_mem_adjoin (t : F) (ht : Transcendental K t)
    (S : Submodule K F)
    (hpoly : ∀ p : Polynomial K, aeval t p ∈ S)
    (hpole : ∀ a : K, ∀ n : ℕ, ((t - algebraMap K F a)⁻¹) ^ (n + 1) ∈ S)
    {f : F} (hf : f ∈ K⟮t⟯) : f ∈ S := by
  obtain ⟨p, q, rfl⟩ := (IntermediateField.mem_adjoin_simple_iff K f).mp hf
  exact mem_submodule_of_div_aeval t ht S hpoly hpole p q

end IntervalsTuran.OriginalProof.Section2.RationalFunctionPartialFractions
