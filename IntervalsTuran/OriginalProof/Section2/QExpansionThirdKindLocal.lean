/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionNativeResidues
public import IntervalsTuran.OriginalProof.Section2.QExpansionDifferentialCuspDecay
public import IntervalsTuran.OriginalProof.Section2.PerfectDifferentialSupport

/-! # Actual local and differential data for the third-kind construction -/
@[expose] public section
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
open IntervalsTuran.OriginalProof.Section2

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 30000
set_option linter.unusedSectionVars false

noncomputable section

open UpperHalfPlane Filter AlgebraicCurve
open scoped MatrixGroups Topology ModularForm

namespace ModularCurve
namespace ComplexPlaceDictionaryOf
namespace ResidueNeZeroAuxH

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem hT : ModularGroup.T ∈ CohCarrier.GammaH M H := ModularCurve.translation_mem_GammaH M H

scoped instance finiteIndex_GammaH : (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (ModularCurve.Gamma1_le_GammaH M H)

abbrev CF : Type := ↥(laurentBaseChange ℂ (xHFunctionField M H))

scoped instance (priority := 2000) algebra_CF : Algebra ℂ (CF M H) :=
  (laurentBaseChange ℂ (xHFunctionField M H)).toSubalgebra.algebra

attribute [local instance] algebra_CF

theorem jqModC_mem_CF : jqModC ℂ ∈ laurentBaseChange ℂ (xHFunctionField M H) := by
  have h := coeffEmb_mem_laurentBaseChange ℂ
    (intFormRatiosC_subset ℚ (CohCarrier.GammaH M H) (jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH M H)))
  have e : coeffEmb ℂ (jqModC ℚ) = jqModC ℂ := map_jqModC (algebraMap ℚ ℂ)
  rwa [e] at h

def Xj : CF M H := ⟨jqModC ℂ, jqModC_mem_CF M H⟩

@[scoped simp] theorem coe_Xj : ((Xj M H : CF M H) : LaurentSeries ℂ) = jqModC ℂ := rfl

theorem transcendental_Xj : Transcendental ℂ (Xj M H) :=
  (transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC ℂ
    (CohCarrier.GammaH M H) (hT M H) (Xj M H) rfl).1

scoped instance finiteDimensional_adjoin_Xj :
    FiniteDimensional (IntermediateField.adjoin ℂ ({Xj M H} : Set (CF M H))) (CF M H) :=
  (transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC ℂ
    (CohCarrier.GammaH M H) (hT M H) (Xj M H) rfl).2

scoped instance isCurveOver_CF : IsCurveOver ℂ (CF M H) :=
  JacobianBaseChange.complex_xHFunctionField_isCurveOver M H

scoped instance hasCanonicalDivisor_CF : HasCanonicalDivisor (K := ℂ) (F := CF M H) :=
  PerfectDifferentialSupport.hasCanonicalDivisor (transcendental_Xj M H)

scoped instance dCoordGenerates_CF (w : Place ℂ (CF M H)) : w.DCoordGenerates :=
  ModularCurve.QExpansionNativeDifferentials.dCoordGenerates M H w

section ModularForms

theorem GammaH_le_SL :
    ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ :=
  Subgroup.map_le_range _ _

def restrict {F : Type*} [FunLike F ℍ ℂ] {Γ Γ' : Subgroup (GL (Fin 2) ℝ)} (hle : Γ' ≤ Γ)
    {k : ℤ} (f : F) [ModularFormClass F Γ k] : ModularForm Γ' k where
  toFun := f
  slash_action_eq' γ hγ := SlashInvariantFormClass.slash_action_eq f γ (hle hγ)
  holo' := ModularFormClass.holo f
  bdd_at_cusps' hc := ModularFormClass.bdd_at_cusps f (hc.mono hle)

@[scoped simp]
theorem coe_restrict {F : Type*} [FunLike F ℍ ℂ] {Γ Γ' : Subgroup (GL (Fin 2) ℝ)}
    (hle : Γ' ≤ Γ) {k : ℤ} (f : F) [ModularFormClass F Γ k] :
    ((restrict hle f : ModularForm Γ' k) : ℍ → ℂ) = f := rfl

def formG : ModularForm (CohCarrier.GammaH M H) 12 :=
  restrict (GammaH_le_SL M H) (ModularForm.mcast (by decide) (ModularForm.E₄.pow 3))

def formH : ModularForm (CohCarrier.GammaH M H) 12 :=
  restrict (GammaH_le_SL M H) CuspForm.discriminant

theorem coe_formG : ((formG M H : ModularForm _ 12) : ℍ → ℂ) =
    ((ModularForm.E₄.pow 3 : ModularForm 𝒮ℒ (3 * 4)) : ℍ → ℂ) := rfl

theorem coe_formH : ((formH M H : ModularForm _ 12) : ℍ → ℂ) = ModularForm.discriminant := rfl

theorem formH_apply_ne_zero (z : ℍ) : (formH M H : ℍ → ℂ) z ≠ 0 := by
  rw [coe_formH]
  exact ModularForm.discriminant_ne_zero z

abbrev qL {k : ℤ} (f : ModularForm (CohCarrier.GammaH M H) k) : LaurentSeries ℂ :=
  ((qExpansion 1 (f : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)

theorem one_mem_strictPeriods :
    (1 : ℝ) ∈ (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (hT M H)]
  exact AddSubgroup.mem_zmultiples _

theorem continuous_coe {k : ℤ} (f : ModularForm (CohCarrier.GammaH M H) k) :
    Continuous (f : ℍ → ℂ) :=
  (ModularFormClass.holo f).continuous

theorem qL_ne_zero {k : ℤ} (f : ModularForm (CohCarrier.GammaH M H) k) (hf : f ≠ 0) :
    qL M H f ≠ 0 := by
  intro h
  apply hf
  rw [← ModularForm.qExpansion_eq_zero_iff one_pos (one_mem_strictPeriods M H)]
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ))
  simpa [qL] using h

theorem formH_ne_zero : formH M H ≠ 0 := by
  intro h
  have := congrArg (fun f : ModularForm (CohCarrier.GammaH M H) 12 => (f : ℍ → ℂ) I) h
  exact formH_apply_ne_zero M H I (by simpa using this)

theorem qL_formG : qL M H (formG M H) =
    ((qExpansion 1 (ModularForm.E₄ : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) ^ 3 := by
  have h : qExpansion 1 ((formG M H : ModularForm _ 12) : ℍ → ℂ) =
      (qExpansion 1 (ModularForm.E₄ : ℍ → ℂ)) ^ 3 := by
    rw [coe_formG, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  rw [qL, h, PowerSeries.coe_pow]

theorem qL_formH : qL M H (formH M H) =
    ((qExpansion 1 (ModularForm.discriminant : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) :=
  rfl

theorem jqModC_mul_qL_formH : jqModC ℂ * qL M H (formH M H) = qL M H (formG M H) := by
  rw [jqModC_eq_qExpansion_E4_cube_div_discriminant, qL_formG, ← qL_formH M H]
  exact div_mul_cancel₀ _ (qL_ne_zero M H (formH M H) (formH_ne_zero M H))

theorem realizeOf_jqModC (z : ℍ) :
    realizeOf (CohCarrier.GammaH M H) (jqModC ℂ) z = (formG M H : ℍ → ℂ) z / (formH M H : ℍ → ℂ) z :=
  ModularCurve.realizeOf_eq_div (CohCarrier.GammaH M H) (hT M H) (formG M H) (formH M H) (jqModC ℂ)
    (jqModC_mul_qL_formH M H) z (formH_apply_ne_zero M H z)

theorem isBoundedUnder_realizeOf_jqModC (τ : ℍ) :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] τ) (fun z : ℍ => ‖realizeOf (CohCarrier.GammaH M H) (jqModC ℂ) z‖) := by
  have hcont : Continuous (fun z : ℍ => (formG M H : ℍ → ℂ) z / (formH M H : ℍ → ℂ) z) :=
    (continuous_coe M H (formG M H)).div (continuous_coe M H (formH M H)) (formH_apply_ne_zero M H)
  have hbd : IsBoundedUnder (· ≤ ·) (𝓝 τ)
      (fun z : ℍ => ‖(formG M H : ℍ → ℂ) z / (formH M H : ℍ → ℂ) z‖) :=
    (hcont.continuousAt.norm.tendsto).isBoundedUnder_le
  have hfun : (fun z : ℍ => ‖realizeOf (CohCarrier.GammaH M H) (jqModC ℂ) z‖) =
      fun z : ℍ => ‖(formG M H : ℍ → ℂ) z / (formH M H : ℍ → ℂ) z‖ :=
    funext fun z => by rw [realizeOf_jqModC]
  rw [hfun]
  exact hbd.mono nhdsWithin_le_nhds

end ModularForms

theorem Xj_mem_pt (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) (τ : ℍ) :
    Xj M H ∈ (D.pt τ).toValuationSubring :=
  (D.mem_pt_iff τ (Xj M H)).mpr (isBoundedUnder_realizeOf_jqModC M H τ)

theorem realizeOf_smul (x : LaurentSeries ℂ) {γ : SL(2, ℤ)} (hγ : γ ∈ CohCarrier.GammaH M H)
    (τ : ℍ) : realizeOf (CohCarrier.GammaH M H) x (γ • τ) = realizeOf (CohCarrier.GammaH M H) x τ := by
  classical

  have law : ∀ {k : ℤ} (f : ModularForm (CohCarrier.GammaH M H) k),
      (f : ℍ → ℂ) (γ • τ) = denom (γ : GL (Fin 2) ℝ) τ ^ k * (f : ℍ → ℂ) τ :=
    fun f => SlashInvariantForm.slash_action_eqn_SL'' f hγ τ
  have hd : ∀ k : ℤ, (denom (γ : GL (Fin 2) ℝ) τ : ℂ) ^ k ≠ 0 :=
    fun k => zpow_ne_zero _ (denom_ne_zero _ _)
  by_cases hex : ∃ p : (k : ℤ) × (ModularForm (CohCarrier.GammaH M H) k ×
        ModularForm (CohCarrier.GammaH M H) k),
      (p.2.2 : ℍ → ℂ) τ ≠ 0 ∧
        x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
          ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)
  · obtain ⟨⟨k, g, h⟩, hτ, heq⟩ := hex
    have hγτ : (h : ℍ → ℂ) (γ • τ) ≠ 0 := by
      rw [law h]; exact mul_ne_zero (hd k) hτ
    rw [ModularCurve.realizeOf_eq_div _ (hT M H) g h x heq _ hγτ,
      ModularCurve.realizeOf_eq_div _ (hT M H) g h x heq _ hτ,
      law g, law h, mul_div_mul_left _ _ (hd k)]
  · have hex' : ¬ ∃ p : (k : ℤ) × (ModularForm (CohCarrier.GammaH M H) k ×
          ModularForm (CohCarrier.GammaH M H) k),
        (p.2.2 : ℍ → ℂ) (γ • τ) ≠ 0 ∧
          x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
            ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) := by
      rintro ⟨p, hp, heq⟩
      refine hex ⟨p, ?_, heq⟩
      intro h0
      exact hp (by rw [law p.2.2, h0, mul_zero])
    rw [realizeOf_def, realizeOf_def, dif_neg hex, dif_neg hex']

def μ (g : SL(2, ℤ)) (z : ℂ) : ℂ := ((g • ofComplex z : ℍ) : ℂ)

theorem μ_coe (g : SL(2, ℤ)) (τ : ℍ) : μ g τ = ((g • τ : ℍ) : ℂ) := by
  simp [μ, ofComplex_apply]

theorem hasDerivAt_μ (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (μ γ) (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) ↑τ := by
  set G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hG
  have hdet : (G : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hG, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  have hpos : (0:ℝ) < (G : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [hdet]; norm_num
  have h1 := (UpperHalfPlane.hasStrictDerivAt_smul hpos τ).hasDerivAt
  have h2 : (fun z : ℂ => ((G • ofComplex z : ℍ) : ℂ)) = μ γ := by
    funext z
    rw [μ, MulAction.compHom_smul_def]
  rw [h2] at h1
  convert h1 using 1 <;> try rfl
  rw [hdet]
  push_cast
  rw [zpow_neg, one_div]
  norm_cast

theorem slash_two_apply (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[(2 : ℤ)] γ) τ =
      f (γ • τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ) :=
  ModularForm.SL_slash_apply f γ τ

theorem comp_μ_eq {f : ℍ → ℂ} {γ : SL(2, ℤ)} (hf : ∀ τ : ℍ, f (γ • τ) = f τ) :
    (fun w : ℂ => f (ofComplex w)) ∘ μ γ = fun w : ℂ => f (ofComplex w) := by
  funext z
  simp only [Function.comp_apply, μ, ofComplex_apply]
  exact hf _

theorem deriv_comp_ofComplex_smul {f : ℍ → ℂ} {γ : SL(2, ℤ)} (hf : ∀ τ : ℍ, f (γ • τ) = f τ)
    (τ : ℍ) :
    deriv (fun w : ℂ => f (ofComplex w)) ↑(γ • τ) *
        denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ) =
      deriv (fun w : ℂ => f (ofComplex w)) ↑τ := by
  set F : ℂ → ℂ := fun w => f (ofComplex w) with hF
  have hf' : ∀ τ : ℍ, f (γ⁻¹ • τ) = f τ := fun τ => by
    conv_rhs => rw [← smul_inv_smul γ τ]
    exact (hf _).symm
  by_cases hd : DifferentiableAt ℂ F ↑(γ • τ)
  · have h1 : HasDerivAt F (deriv F ↑(γ • τ)) (μ γ ↑τ) := by
      rw [μ_coe]; exact hd.hasDerivAt
    have h2 := h1.comp ((τ : ℍ) : ℂ) (hasDerivAt_μ γ τ)
    rw [comp_μ_eq hf] at h2
    exact h2.deriv.symm
  · have hd' : ¬ DifferentiableAt ℂ F ↑τ := by
      intro hτ
      apply hd
      have h1 : DifferentiableAt ℂ F (μ γ⁻¹ ↑(γ • τ)) := by
        rwa [μ_coe, inv_smul_smul]
      have h2 := h1.comp (((γ • τ : ℍ)) : ℂ) (hasDerivAt_μ γ⁻¹ (γ • τ)).differentiableAt
      rwa [comp_μ_eq hf'] at h2
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', zero_mul]

theorem eq_of_sub_algebraMap_mem_nonunits {F : Type*} [Field F] [Algebra ℂ F] (v : Place ℂ F)
    {y : F} {ρ ρ' : ℂ}
    (h : y - algebraMap ℂ F ρ ∈ v.toValuationSubring.nonunits)
    (h' : y - algebraMap ℂ F ρ' ∈ v.toValuationSubring.nonunits) : ρ = ρ' := by
  by_contra hne
  rw [ValuationSubring.mem_nonunits_iff_exists_mem_maximalIdeal] at h h'
  obtain ⟨hm, hmax⟩ := h
  obtain ⟨hm', hmax'⟩ := h'
  have hsub := Ideal.sub_mem _ hmax' hmax
  have hcalc : (⟨y - algebraMap ℂ F ρ', hm'⟩ : v.toValuationSubring) - ⟨y - algebraMap ℂ F ρ, hm⟩ =
      algebraMap ℂ v.toValuationSubring (ρ - ρ') := by
    apply Subtype.ext
    simp only [AddSubgroupClass.coe_sub, Place.coe_algebraMap, map_sub]
    ring
  rw [hcalc] at hsub
  have hu : IsUnit (algebraMap ℂ v.toValuationSubring (ρ - ρ')) :=
    (IsUnit.mk0 _ (sub_ne_zero.mpr hne)).map _
  exact (IsLocalRing.mem_maximalIdeal _).mp hsub hu

end ModularCurve.ComplexPlaceDictionaryOf.ResidueNeZeroAuxH
end
