/- Bounded denominators in every weight, using the integral weight-one theta form. -/
module
public import IntervalsTuran.OriginalProof.Section2.ModularFormEvenIntegralFourier
public import IntervalsTuran.OriginalProof.Section2.GammaOneWeightOneTheta

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Complex UpperHalfPlane ModularForm CongruenceSubgroup ModularCurve
open scoped MatrixGroups ModularForm
namespace X1BoundedDenominators
local notation "Γ₁(" M ")" => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

open IntervalsTuran.OriginalProof.Section2.GammaOneWeightOneTheta.Source.A2Theta3 in
theorem exists_integral_weight_one : ∃ (E : ModularForm Γ₁(3) 1) (P : PowerSeries ℤ),
    P.map (Int.castRingHom ℂ) = qExpansion 1 (E : ℍ → ℂ) ∧ PowerSeries.constantCoeff P = 1 := by
  refine ⟨thetaForm, PowerSeries.mk (fun n => (LatticeSum.repCount n : ℤ)), ?_, ?_⟩
  · ext n
    rw [PowerSeries.coeff_map, PowerSeries.coeff_mk, qExpansion_coeff_thetaForm]
    simp
  · rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk,
      LatticeSum.repCount_zero]
    rfl

theorem isBdd_of_odd {M : ℕ} [NeZero M] {k : ℤ} (hk : Odd k)
    (f : ModularForm Γ₁(M) k) (hf : IsRat (qExpansion 1 f)) : IsBdd (qExpansion 1 f) := by
  obtain ⟨E, P, hE, hE0⟩ := exists_integral_weight_one
  haveI : NeZero (3 * M) := ⟨mul_ne_zero three_ne_zero (NeZero.ne M)⟩
  set f3 : ModularForm Γ₁(3 * M) k := res (dvd_mul_left M 3) f with hf3
  set E3 : ModularForm Γ₁(3 * M) 1 := res (dvd_mul_right 3 M) E with hE3
  set F : ModularForm Γ₁(3 * M) (k + 1) := f3.mul E3 with hF
  have hprod : qExpansion 1 (F : ℍ → ℂ) = qExpansion 1 (f : ℍ → ℂ) *
      P.map (Int.castRingHom ℂ) := by
    rw [hF, coe_mul, ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods (3 * M)) f3 E3, hE]
    rfl
  have hFrat : IsRat (qExpansion 1 F) := by
    rw [hprod]
    exact hf.mul (isRat_of_int _ rfl)
  exact IsBdd.of_mul_eq hE0 (isBdd_of_even hk.add_one F hFrat) hprod.symm

theorem isBdd_of_isRat {M : ℕ} [NeZero M] {k : ℤ} (f : ModularForm Γ₁(M) k)
    (hf : IsRat (qExpansion 1 f)) : IsBdd (qExpansion 1 f) := by
  rcases Int.even_or_odd k with hk | hk
  · exact isBdd_of_even hk f hf
  · exact isBdd_of_odd hk f hf
end X1BoundedDenominators

theorem ModularCurve.exists_isIntegralQExp_smul_of_ratCast_qExpansion
    (M : ℕ) [NeZero M] {k : ℤ}
    (f : ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
    (hf : ∀ n : ℕ, ∃ r : ℚ, (UpperHalfPlane.qExpansion 1 f).coeff n = (r : ℂ)) :
    ∃ (D : ℤ) (p : PowerSeries ℤ), D ≠ 0 ∧
      ModularCurve.IsIntegralQExp ((D : ℂ) • (⇑f : UpperHalfPlane → ℂ)) p := by
  obtain ⟨D, P, hD, hP⟩ := X1BoundedDenominators.isBdd_of_isRat f hf
  refine ⟨D, P, hD, ?_⟩
  rw [IsIntegralQExp, hP]
  have : ((D : ℂ) • (⇑f : ℍ → ℂ)) = ⇑((D : ℂ) • f) := by rw [IsGLPos.coe_smul]
  rw [this, ← ModularForm.qExpansion_smul one_pos (X1BoundedDenominators.one_mem_strictPeriods M)]
  rfl
#print axioms ModularCurve.exists_isIntegralQExp_smul_of_ratCast_qExpansion
