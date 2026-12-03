/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a, original WeightTwo proof.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspOrder

/-! # Weight-two transformation from the quotient derivative identity -/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldAnalyticSlash
open UpperHalfPlane Filter Topology Function
open LevelNFunctionRing LevelNFunctionField FunctionFieldMeromorphicRealization
open FunctionFieldCuspOrder
open scoped Manifold MatrixGroups ModularForm LevelNFunctionField
variable (N : ℕ) [NeZero N]

theorem analyticOnNhd_up_of_mdifferentiable {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) :
    AnalyticOnNhd ℂ (up F) 𝕌 := by
  intro z hz
  have hd : DifferentiableOn ℂ (up F) 𝕌 := UpperHalfPlane.mdifferentiable_iff.mp hF
  exact hd.analyticAt (isOpen_𝕌.mem_nhds hz)

theorem differentiableAt_up {F : ℍ → ℂ} (hF : F ∈ ring N) (τ : ℍ) :
    DifferentiableAt ℂ (up F) τ :=
  FunctionFieldMeromorphicRealization.differentiableAt_up N hF (coe_mem_𝕌 τ)

theorem eventually_ne_zero {F : ℍ → ℂ} (hF : F ∈ ring N) (hF0 : F ≠ 0) (τ : ℍ) :
    ∀ᶠ z in 𝓝[≠] (τ : ℂ), up F z ≠ 0 :=
  eventually_nhdsNE_of_𝓕 (FunctionFieldMeromorphicRealization.eventually_ne_zero N hF hF0)
    (coe_mem_𝕌 τ)

theorem eq_zero_of_mul_eq_zero {G : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G) {p : ℍ → ℂ}
    (hp : p ∈ ring N) (hp0 : p ≠ 0) (h : ∀ τ : ℍ, p τ ≠ 0 → G τ = 0) : G = 0 := by
  funext τ
  have hcont : ContinuousAt (up G) τ :=
    (analyticOnNhd_up_of_mdifferentiable hG τ (coe_mem_𝕌 τ)).continuousAt
  have hev : ∀ᶠ z in 𝓝[≠] (τ : ℂ), up G z = 0 := by
    filter_upwards [eventually_ne_zero N hp hp0 τ,
      mem_nhdsWithin_of_mem_nhds (isOpen_𝕌.mem_nhds (coe_mem_𝕌 τ))] with z hz hzU
    have hz' : p ⟨z, hzU⟩ ≠ 0 := by
      simpa [up, ofComplex_apply_of_im_pos hzU] using hz
    have := h ⟨z, hzU⟩ hz'
    simpa [up, ofComplex_apply_of_im_pos hzU] using this
  have h1 : Tendsto (up G) (𝓝[≠] (τ : ℂ)) (𝓝 (up G τ)) := hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (up G) (𝓝[≠] (τ : ℂ)) (𝓝 0) :=
    tendsto_const_nhds.congr' (hev.mono fun z hz => hz.symm)
  have := tendsto_nhds_unique h1 h2
  rwa [up_apply_coe] at this

def moeb (g : SL(2, ℤ)) (z : ℂ) : ℂ := ((g • ofComplex z : ℍ) : ℂ)

theorem moeb_coe (g : SL(2, ℤ)) (τ : ℍ) : moeb g τ = ((g • τ : ℍ) : ℂ) := by
  simp [moeb, ofComplex_apply]

theorem hasDerivAt_moeb (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (moeb γ) (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) ↑τ := by
  set G : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ γ with hG
  have hdet : (G : Matrix (Fin 2) (Fin 2) ℝ).det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, hG, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  have hpos : (0:ℝ) < (G : Matrix (Fin 2) (Fin 2) ℝ).det := by rw [hdet]; norm_num
  have h1 := (UpperHalfPlane.hasStrictDerivAt_smul hpos τ).hasDerivAt
  have h2 : (fun z : ℂ => ((G • ofComplex z : ℍ) : ℂ)) = moeb γ := by
    funext z
    rw [moeb, MulAction.compHom_smul_def]
  rw [h2] at h1
  convert h1 using 1 <;> try rfl
  rw [hdet]
  push_cast
  rw [zpow_neg, one_div]
  norm_cast

theorem deriv_up_smul {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) {c : ℍ → ℂ}
    (hc : c ∈ ring N) (τ : ℍ) :
    deriv (up c) ↑(γ • τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ) =
      deriv (up c) τ := by
  have hinv : up c ∘ moeb γ = up c := by
    funext z
    simp only [comp_apply, up, moeb, ofComplex_apply]
    exact apply_smul_of_mem N hγ hc _
  have h1 : HasDerivAt (up c ∘ moeb γ)
      (deriv (up c) (moeb γ τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) τ := by
    refine HasDerivAt.comp (τ : ℂ) ?_ (hasDerivAt_moeb γ τ)
    rw [moeb_coe]
    exact (differentiableAt_up N hc (γ • τ)).hasDerivAt
  rw [hinv] at h1
  rw [← moeb_coe]
  exact h1.deriv.symm

theorem slash_two_apply (f : ℍ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    (f ∣[(2 : ℤ)] γ) τ =
      f (γ • τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ) :=
  ModularForm.SL_slash_apply f γ τ

theorem slash_apply_eq_of_ne {F : ℍ → ℂ} {a b c e : ℍ → ℂ} (ha : a ∈ ring N) (hb : b ∈ ring N)
    (hc : c ∈ ring N) (he : e ∈ ring N)
    (h : ∀ τ : ℍ, F τ * b τ * e τ ^ 2 =
      a τ * (e τ * deriv (c ∘ ofComplex) τ - c τ * deriv (e ∘ ofComplex) τ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) (τ : ℍ) (hbe : b τ * e τ ≠ 0) :
    (F ∣[(2 : ℤ)] γ) τ = F τ := by
  set D : ℂ := denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ) with hD
  have hD0 : D ≠ 0 := zpow_ne_zero _ (denom_ne_zero _ _)
  have h1 := h (γ • τ)
  rw [apply_smul_of_mem N hγ ha, apply_smul_of_mem N hγ hb, apply_smul_of_mem N hγ hc,
    apply_smul_of_mem N hγ he] at h1
  have hc' : deriv (c ∘ ofComplex) ↑(γ • τ) = deriv (c ∘ ofComplex) τ * D⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hD0]
    exact deriv_up_smul N hγ hc τ
  have he' : deriv (e ∘ ofComplex) ↑(γ • τ) = deriv (e ∘ ofComplex) τ * D⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hD0]
    exact deriv_up_smul N hγ he τ
  rw [hc', he'] at h1
  have h2 := h τ
  rw [slash_two_apply]

  have h3 : F (γ • τ) * (b τ * e τ ^ 2) = (F τ * D⁻¹) * (b τ * e τ ^ 2) := by
    calc F (γ • τ) * (b τ * e τ ^ 2) = F (γ • τ) * b τ * e τ ^ 2 := by ring
      _ = a τ * (e τ * (deriv (c ∘ ofComplex) τ * D⁻¹) - c τ * (deriv (e ∘ ofComplex) τ * D⁻¹)) := h1
      _ = (a τ * (e τ * deriv (c ∘ ofComplex) τ - c τ * deriv (e ∘ ofComplex) τ)) * D⁻¹ := by ring
      _ = (F τ * b τ * e τ ^ 2) * D⁻¹ := by rw [h2]
      _ = (F τ * D⁻¹) * (b τ * e τ ^ 2) := by ring
  have hbe2 : b τ * e τ ^ 2 ≠ 0 := by
    have hb0 : b τ ≠ 0 := left_ne_zero_of_mul hbe
    have he0 : e τ ≠ 0 := right_ne_zero_of_mul hbe
    exact mul_ne_zero hb0 (pow_ne_zero 2 he0)
  have h4 : F (γ • τ) = F τ * D⁻¹ := mul_right_cancel₀ hbe2 h3
  rw [h4, mul_assoc, inv_mul_cancel₀ hD0, mul_one]

theorem slash_eq_self {F : ℍ → ℂ} (hF : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F) {a b c e : ℍ → ℂ}
    (ha : a ∈ ring N) (hb : b ∈ ring N) (hc : c ∈ ring N) (he : e ∈ ring N) (hb0 : b ≠ 0)
    (he0 : e ≠ 0)
    (h : ∀ τ : ℍ, F τ * b τ * e τ ^ 2 =
      a τ * (e τ * deriv (c ∘ ofComplex) τ - c τ * deriv (e ∘ ofComplex) τ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) :
    F ∣[(2 : ℤ)] γ = F := by
  have hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (F ∣[(2 : ℤ)] γ - F) := (hF.slash 2 _).sub hF
  have hp : b * e ∈ ring N := (ring N).mul_mem hb he
  have hp0 : b * e ≠ 0 := fun h0 =>
    mul_ne_zero_of_mem N hb he hb0 he0 h0
  have := eq_zero_of_mul_eq_zero N hG hp hp0 (fun τ hτ => by
    rw [Pi.sub_apply, slash_apply_eq_of_ne N ha hb hc he h hγ τ hτ, sub_self])
  exact sub_eq_zero.mp this


end IntervalsTuran.OriginalProof.Section2.FunctionFieldAnalyticSlash
