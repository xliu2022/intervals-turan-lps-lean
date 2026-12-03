/- The genuine fibre-degree sum bounds the number of zero places. -/
module
public import IntervalsTuran.OriginalProof.Section2.NativeFiberDegree

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeFiberDegree
open scoped IntermediateField

theorem mul_card_zeros_le_finrank_of_dvd
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    (x : F) (hx : Transcendental K x) (c : K) (n : ℕ) (hn : 0 < n)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F]
    (hord : ∀ P : Place K F, 0 < P.ord (x - algebraMap K F c) →
      (n : ℤ) ∣ P.ord (x - algebraMap K F c)) :
    n * Nat.card {P : Place K F // 0 < P.ord (x - algebraMap K F c)} ≤
      Module.finrank K⟮x⟯ F := by
  classical
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  have hxc : x - algebraMap K F c ≠ 0 := by
    intro h
    exact hx (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  obtain ⟨Z, hZ⟩ := exists_finset_zeros (K := K) hxc
  have hsum := sum_ord_sub_algebraMap_eq_finrank hx c Z hZ
  have hnz : (0 : ℤ) < n := by exact_mod_cast hn
  have hle : ∀ P ∈ Z, (n : ℤ) ≤ P.ord (x - algebraMap K F c) := by
    intro P hP
    have hp := (hZ P).mp hP
    obtain ⟨k, hk⟩ := hord P hp
    have hkpos : 0 < k := by nlinarith
    nlinarith
  have hbound := Finset.sum_le_sum hle
  rw [hsum] at hbound
  simp only [Finset.sum_const, nsmul_eq_mul] at hbound
  rw [natCard_subtype_eq_card Z _ hZ]
  exact_mod_cast (show (n : ℤ) * Z.card ≤ Module.finrank K⟮x⟯ F by
    simpa only [mul_comm] using hbound)

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeFiberDegree
