/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/arithmetic/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.BombieriRationalPointBound
public import IntervalsTuran.OriginalProof.Section2.FiniteConstantFieldExtension
public import IntervalsTuran.OriginalProof.Section2.FiniteConstantFieldPlaceCount
public import Mathlib.Analysis.Real.Sqrt

/-! # Bombieri's upper bound for the native weighted closed-point counts

Finite constant extensions, their exact genus invariance and their exact
rational-place count turn the square-field estimate into the estimate for
every sufficiently large even extension degree.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

theorem sum_divisors_mul_card_places_lt_of_even_of_exists_transcendental
    (k F : Type*) [Field k] [Finite k] [Field F] [Algebra k F]
    (hfg : ∃ x : F, Transcendental k x ∧ FiniteDimensional k⟮x⟯ F)
    (hC : AlgebraicCurve.ConstantsAreBase k F) (r : ℕ) (hr : Even r)
    (hq : (AlgebraicCurve.genusFF k F + 1) ^ 4 < Nat.card k ^ r) :
    ((∑ d ∈ Nat.divisors r,
        d * Nat.card {v : AlgebraicCurve.Place k F | v.deg = d} : ℕ) : ℝ) <
      (Nat.card k : ℝ) ^ r + 1 +
        (2 * (AlgebraicCurve.genusFF k F : ℝ) + 1) * Real.sqrt (Nat.card k : ℝ) ^ r := by
  classical
  letI : IsCurveOver k F := isCurveOver_of_perfectField_of_exists_transcendental hfg
  obtain ⟨s, rfl⟩ := hr

  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · exfalso
      subst h
      have h1 : 1 ≤ (genusFF k F + 1) ^ 4 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      simp only [add_zero, pow_zero] at hq
      omega
    · exact h

  obtain ⟨k', F', _, _, _, _, _, _, _, _, _, _, _, hfg', hrank, hgen, hC'⟩ :=
    exists_constantFieldExtension_of_finite_of_exists_transcendental k F hfg hC
      (s + s) (by omega)

  have hconst : ∀ y : F, IsAlgebraic k y → y ∈ (algebraMap k F).range :=
    fun y hy => ConstFieldExtOfFinite.mem_range_of_isIntegral hC hy.isIntegral
  haveI : FiniteDimensional k k' := Module.finite_of_finrank_pos (by omega)
  haveI : Fintype k' := Fintype.ofFinite k'
  have hcard : Nat.card k' = Nat.card k ^ (s + s) := by
    rw [← hrank]; exact Module.natCard_eq_pow_finrank

  have hG : genusFF k' F' = genusFF k F :=
    genusFF_eq_of_finite_separable_constantExtension
      (K := k) (K' := k') (F := F) (F' := F') hgen hconst
  have hS : Nat.card {w : Place k' F' | w.deg = 1} =
      ∑ d ∈ Nat.divisors (s + s), d * Nat.card {v : Place k F | v.deg = d} := by
    rw [← hrank]
    exact card_places_deg_one_eq_sum_divisors_of_finite_constantExtension
      (k := k) (k' := k') (F := F) (F' := F') hgen hconst

  have hq₀ : Nat.card k' = (Nat.card k ^ s) ^ 2 := by rw [hcard, ← pow_mul, Nat.mul_two]
  have hq' : (genusFF k' F' + 1) ^ 4 < Nat.card k' := by rw [hG, hcard]; exact hq
  have hnat := BombieriSquare.card_places_deg_one_lt hfg' hC' (Nat.card k ^ s) hq₀ hq'
  rw [hS, hG] at hnat

  have hsqrt : Real.sqrt (Nat.card k : ℝ) ^ (s + s) = (Nat.card k : ℝ) ^ s := by
    rw [← two_mul, pow_mul, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [hsqrt]
  calc ((∑ d ∈ Nat.divisors (s + s), d * Nat.card {v : Place k F | v.deg = d} : ℕ) : ℝ)
      < (((Nat.card k ^ s) ^ 2 + 1 + (2 * genusFF k F + 1) * Nat.card k ^ s : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ = (Nat.card k : ℝ) ^ (s + s) + 1 + (2 * (genusFF k F : ℝ) + 1) * (Nat.card k : ℝ) ^ s := by
        push_cast; ring

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
