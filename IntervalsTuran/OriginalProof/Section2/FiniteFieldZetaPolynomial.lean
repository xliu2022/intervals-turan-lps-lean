/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FiniteFieldLPolynomial
public import IntervalsTuran.OriginalProof.Section2.FiniteEffectiveDivisors
public import IntervalsTuran.OriginalProof.Section2.ZetaRootPowerSums

/-! # The actual closed-point zeta polynomial

The numerator supplied by Riemann–Roch is combined with the actual
closed-place/effective-divisor recurrence. The resulting monic integral
polynomial has degree twice the native genus and its roots give every
weighted closed-point count.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

theorem exists_monic_closedPointCounts_of_exists_transcendental_of_degree_one
    {K F : Type*} [Field K] [Finite K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hC : ConstantsAreBase K F)
    (hD₁ : ∃ D : Divisor K F, Divisor.degree D = 1) :
    ∃ P : Polynomial ℤ, P.Monic ∧ P.natDegree = 2 * genusFF K F ∧
      P.coeff 0 = (Nat.card K : ℤ) ^ genusFF K F ∧
      ∀ r : ℕ, 0 < r →
        ((∑ d ∈ Nat.divisors r,
            d * Nat.card {v : Place K F | v.deg = d} : ℕ) : ℂ) =
          (Nat.card K : ℂ) ^ r + 1 -
            (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum) := by
  obtain ⟨L, hLdeg, hL0, hLfe, hLZ⟩ :=
    exists_LPolynomial_of_exists_transcendental_of_degree_one hfg hC hD₁
  exact ZetaRootPowerSums.core (genusFF K F) (Nat.card K)
    (fun n => Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)})
    (fun r => ∑ d ∈ Nat.divisors r, d * Nat.card {v : Place K F | v.deg = d})
    (by simp) L hLdeg hL0 hLfe hLZ
    (card_effectiveDivisors_mul_eq_sum_of_exists_transcendental hfg)

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
