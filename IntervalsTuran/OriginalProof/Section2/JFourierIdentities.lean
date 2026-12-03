/- Exact analytic and characteristic-p identities for the original integral j-series. -/
module
public import IntervalsTuran.OriginalProof.Section2.IntegralJFunction
public import IntervalsTuran.OriginalProof.Section2.LaurentCharacteristicFrobenius
@[expose] public section
noncomputable section
open HahnSeries UpperHalfPlane EisensteinSeries
namespace ModularCurve

theorem jqModC_eq_qExpansion_E4_cube_div_discriminant :
    jqModC ℂ =
      HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)) ^ 3 /
        HahnSeries.ofPowerSeries ℤ ℂ (qExpansion 1 ModularForm.discriminant) := by
  rw [IntervalsTuran.OriginalProof.Section2.IntegralJFunction.jqModC_eq_div,
    intSeriesC, intSeriesC, map_pow, map_pow,
    ← IntervalsTuran.OriginalProof.Section2.IntegralJFunction.isIntegralQExp_E4,
    qExpansion_discriminant_eq_map_X_mul_dedekindEtaUnit]

theorem map_intCast_pow_char_eq_qExpand {K : Type*} [CommRing K]
    (p : ℕ) [Fact p.Prime] [CharP K p] (s : LaurentSeries ℤ) :
    (s.map (Int.castRingHom K)) ^ p = qExpand K p (s.map (Int.castRingHom K)) := by
  rw [pow_char_eq_coeffMap_frobenius_qExpand]
  ext k
  rw [coeffMap_coeff]
  by_cases hk : (p : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [qExpand_coeff_mul, HahnSeries.map_coeff]
    exact RingHom.congr_fun
      (RingHom.ext_int ((frobenius K p).comp (Int.castRingHom K)) (Int.castRingHom K))
      (s.coeff m)
  · rw [qExpand_coeff_of_not_dvd p _ hk, map_zero]

theorem qExpand_jqModC_eq_pow_unconditional (K : Type*) [CommRing K]
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    qExpand K p (jqModC K) = jqModC K ^ p := by
  rw [jqModC_eq_map_intCast]
  exact (map_intCast_pow_char_eq_qExpand p (jqModC ℤ)).symm

end ModularCurve
end
