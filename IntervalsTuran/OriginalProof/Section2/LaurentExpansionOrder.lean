/- Orders under the actual injective q-expansion endomorphism. -/
module
public import IntervalsTuran.OriginalProof.Section2.LaurentQExpansion
public import Mathlib.Tactic
@[expose] public section
set_option autoImplicit false
namespace ModularCurve
theorem order_qExpand (K : Type*) [Field K] (N : ℕ) [NeZero N] (f : LaurentSeries K) :
    (qExpand K N f).order = (N : ℤ) * f.order := by
  by_cases hf : f = 0
  · simp [hf]
  have hmap : qExpand K N f ≠ 0 := fun h => hf ((qExpand_injective N) (by simpa using h))
  apply le_antisymm
  · apply HahnSeries.order_le_of_coeff_ne_zero
    rw [qExpand_coeff_mul]
    exact fun h => hf (HahnSeries.coeff_order_eq_zero.mp h)
  · by_contra! h
    have hzero : (qExpand K N f).coeff (qExpand K N f).order = 0 := by
      by_cases hdvd : (N : ℤ) ∣ (qExpand K N f).order
      · obtain ⟨k, hk⟩ := hdvd
        rw [hk, qExpand_coeff_mul]
        apply HahnSeries.coeff_eq_zero_of_lt_order
        have hN : (0 : ℤ) < N := by exact_mod_cast NeZero.pos N
        rw [hk] at h
        exact lt_of_mul_lt_mul_left h hN.le
      · exact qExpand_coeff_of_not_dvd N f hdvd
    exact hmap (HahnSeries.coeff_order_eq_zero.mp hzero)
end ModularCurve
#print axioms ModularCurve.order_qExpand
