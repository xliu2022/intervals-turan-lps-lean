/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected Möbius analytic suppliers: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
The meromorphic-order action integration is authored for the actual field.
Complete sources and exact adaptations are retained in
external-audit/adapter-v0.16/function-field-point-action/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldMeromorphicRealization
public import IntervalsTuran.OriginalProof.Section2.LevelNFunctionAction

/-!
# Actual modular action on finite-point meromorphic orders

Möbius transformations have nonzero derivative on the upper half plane.
The existing inverse-precomposition action on the actual fraction field
therefore carries the order at a point to the order at its inverse image.
In particular, every modular transformation fixing the point preserves the
same local order map. No assumed compatibility for an arbitrary action is used.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldPointAction

open UpperHalfPlane Filter Topology
open LevelNFunctionRing LevelNFunctionField LevelNFunctionAction FunctionFieldMeromorphicRealization
open scoped MatrixGroups Manifold LevelNFunctionField LevelNFunctionAction


def moeb (δ : SL(2, ℤ)) (z : ℂ) : ℂ :=
  (((δ 0 0 : ℤ) : ℂ) * z + ((δ 0 1 : ℤ) : ℂ)) / (((δ 1 0 : ℤ) : ℂ) * z + ((δ 1 1 : ℤ) : ℂ))

theorem coe_smul_eq_moeb (δ : SL(2, ℤ)) (τ : ℍ) : ((δ • τ : ℍ) : ℂ) = moeb δ τ := by
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp [moeb]

theorem moeb_denom_ne_zero (δ : SL(2, ℤ)) (τ : ℍ) :
    ((δ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((δ 1 1 : ℤ) : ℂ) ≠ 0 := by
  intro h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.mul_im, Complex.intCast_re, Complex.intCast_im, zero_mul,
    add_zero, Complex.zero_im] at him

  have hc : ((δ 1 0 : ℤ) : ℝ) = 0 := by
    rcases mul_eq_zero.mp him with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  have hc' : (δ 1 0 : ℤ) = 0 := by exact_mod_cast hc
  have hre := congrArg Complex.re h
  simp only [Complex.intCast_re, zero_mul, Complex.zero_re, hc', Int.cast_zero, zero_add] at hre
  have hd' : (δ 1 1 : ℤ) = 0 := by exact_mod_cast hre
  have hdet := δ.2
  rw [Matrix.det_fin_two, hc', hd'] at hdet
  simp at hdet

theorem analyticAt_moeb (δ : SL(2, ℤ)) (τ : ℍ) : AnalyticAt ℂ (moeb δ) τ := by
  unfold moeb
  exact ((analyticAt_const.mul analyticAt_id).add analyticAt_const).div
    ((analyticAt_const.mul analyticAt_id).add analyticAt_const) (moeb_denom_ne_zero δ τ)

theorem hasDerivAt_moeb (δ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (moeb δ) ((((δ 1 0 : ℤ) : ℂ) * (τ : ℂ) + ((δ 1 1 : ℤ) : ℂ)) ^ 2)⁻¹ τ := by
  have hden := moeb_denom_ne_zero δ τ
  have hnum : HasDerivAt (fun z : ℂ => ((δ 0 0 : ℤ) : ℂ) * z + ((δ 0 1 : ℤ) : ℂ))
      ((δ 0 0 : ℤ) : ℂ) (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul ((δ 0 0 : ℤ) : ℂ)).add_const ((δ 0 1 : ℤ) : ℂ)
  have hden' : HasDerivAt (fun z : ℂ => ((δ 1 0 : ℤ) : ℂ) * z + ((δ 1 1 : ℤ) : ℂ))
      ((δ 1 0 : ℤ) : ℂ) (τ : ℂ) := by
    simpa using ((hasDerivAt_id (τ : ℂ)).const_mul ((δ 1 0 : ℤ) : ℂ)).add_const ((δ 1 1 : ℤ) : ℂ)
  have h := hnum.div hden' hden
  have hdet : ((δ 0 0 : ℤ) : ℂ) * ((δ 1 1 : ℤ) : ℂ) - ((δ 0 1 : ℤ) : ℂ) * ((δ 1 0 : ℤ) : ℂ) = 1 := by
    have := δ.2
    rw [Matrix.det_fin_two] at this
    exact_mod_cast this
  convert h using 1 <;> try rfl
  rw [inv_eq_one_div]
  congr 1
  linear_combination -hdet

theorem deriv_moeb_ne_zero (δ : SL(2, ℤ)) (τ : ℍ) : deriv (moeb δ) τ ≠ 0 := by
  rw [(hasDerivAt_moeb δ τ).deriv]
  exact inv_ne_zero (pow_ne_zero _ (moeb_denom_ne_zero δ τ))


theorem up_comp_smul_eventuallyEq (δ : SL(2, ℤ)) (F : ℍ → ℂ) (τ₀ : ℍ) :
    up (fun τ : ℍ => F (δ • τ)) =ᶠ[𝓝 (τ₀ : ℂ)] (up F ∘ moeb δ) := by
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ₀.im_pos] with z hz
  have hz' : 0 < z.im := hz
  simp only [up, Function.comp_apply, ofComplex_apply_of_im_pos hz']
  have hmem : 0 < (moeb δ z).im := by
    have := (δ • (⟨z, hz'⟩ : ℍ)).im_pos
    rwa [show ((δ • (⟨z, hz'⟩ : ℍ) : ℍ).im) = (moeb δ z).im by
      rw [← UpperHalfPlane.coe_im, coe_smul_eq_moeb]] at this
  rw [ofComplex_apply_of_im_pos hmem]
  congr 1
  ext1
  simpa using coe_smul_eq_moeb δ ⟨z, hz'⟩


variable (N : ℕ) [NeZero N]

theorem real_fieldAction_eventuallyEq (γ : SL(2, ℤ)) (τ₀ : ℍ) (x : FunctionField N) :
    real N (fieldActionHom N γ x) =ᶠ[𝓝[≠] (τ₀ : ℂ)] real N x ∘ moeb γ⁻¹ := by
  have hb : ((γ • den N x : ring N) : ℍ → ℂ) ≠ 0 := by
    intro h
    apply den_ne_zero N x
    funext τ
    have hv := congrFun h (γ • τ)
    simpa only [levelRing_smul_apply, inv_smul_smul, Pi.zero_apply] using hv
  have hrep :
      algebraMap (ring N) (FunctionField N) (γ • num N x) /
        algebraMap (ring N) (FunctionField N) (γ • den N x) = fieldActionHom N γ x := by
    rw [← fieldActionHom_algebraMap, ← fieldActionHom_algebraMap, ← map_div₀, num_div_den]
  have he := eventually_nhdsNE_of_𝓕 (real_eventuallyEq N hb hrep) (coe_mem_𝕌 τ₀)
  have hn := (up_comp_smul_eventuallyEq γ⁻¹ (num N x : ℍ → ℂ) τ₀).filter_mono
    (show 𝓝[≠] (τ₀ : ℂ) ≤ 𝓝 (τ₀ : ℂ) from nhdsWithin_le_nhds)
  have hd := (up_comp_smul_eventuallyEq γ⁻¹ (den N x : ℍ → ℂ) τ₀).filter_mono
    (show 𝓝[≠] (τ₀ : ℂ) ≤ 𝓝 (τ₀ : ℂ) from nhdsWithin_le_nhds)
  filter_upwards [he, hn, hd] with z hz hnz hdz
  rw [hz]
  change up (fun τ : ℍ => (num N x : ℍ → ℂ) (γ⁻¹ • τ)) z /
      up (fun τ : ℍ => (den N x : ℍ → ℂ) (γ⁻¹ • τ)) z = _
  rw [hnz, hdz]
  rfl

theorem ν_fieldAction (γ : SL(2, ℤ)) (τ₀ : ℍ) (x : FunctionField N) :
    ν N τ₀ (fieldActionHom N γ x) = ν N (γ⁻¹ • τ₀) x := by
  unfold ν
  rw [meromorphicOrderAt_congr (real_fieldAction_eventuallyEq N γ τ₀ x),
    meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_moeb γ⁻¹ τ₀)
      (deriv_moeb_ne_zero γ⁻¹ τ₀), ← coe_smul_eq_moeb]

theorem ν_fieldAction_of_fixed (γ : SL(2, ℤ)) (τ₀ : ℍ) (hγ : γ • τ₀ = τ₀)
    (x : FunctionField N) : ν N τ₀ (fieldActionHom N γ x) = ν N τ₀ x := by
  have hγinv : γ⁻¹ • τ₀ = τ₀ := by
    conv_lhs => rw [← hγ]
    rw [inv_smul_smul]
  rw [ν_fieldAction, hγinv]

end IntervalsTuran.OriginalProof.Section2.FunctionFieldPointAction
