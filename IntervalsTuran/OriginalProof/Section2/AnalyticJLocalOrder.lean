/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptation and derivative proofs copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The local-order argument is adapted from the fixed upstream supplier
S_ModularCurve_meromorphicOrderAt_E4_cube_div_discriminant_sub_eq_card_stabilizer_div_two,
retained under verification/resume-work/abel/upstream. Derivative identities below
are proved directly from the pinned Mathlib Ramanujan formulas.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AnalyticJBasic
public import Mathlib.NumberTheory.ModularForms.RamanujanFormula
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.Meromorphic.Order

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AnalyticJLocalOrder

open UpperHalfPlane ModularForm Complex Derivative Filter AnalyticJBasic
open scoped MatrixGroups Real Topology Manifold ModularForm Derivative

abbrev K : ℂ := 2 * Real.pi * Complex.I

private theorem K_ne_zero : K ≠ 0 := by
  simp [K, Real.pi_ne_zero, Complex.I_ne_zero]

theorem analyticAt_comp {G : ℍ → ℂ} (hG : MDiff G) (τ : ℍ) :
    AnalyticAt ℂ (G ∘ ofComplex) (τ : ℂ) :=
  ((UpperHalfPlane.mdifferentiable_iff.mp hG).analyticOnNhd
    isOpen_upperHalfPlaneSet) (τ : ℂ) τ.im_pos

theorem mdiff_E4 : MDiff (E₄ : ℍ → ℂ) := E₄.holo'

theorem mdiff_E6 : MDiff (E₆ : ℍ → ℂ) := E₆.holo'

theorem mdiff_discriminant : MDiff (ModularForm.discriminant : ℍ → ℂ) :=
  CuspForm.discriminant.holo'

theorem deriv_E4 (τ : ℍ) :
    deriv ((E₄ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) =
      K * (EisensteinSeries.E2 τ * E₄ τ - E₆ τ) / 3 := by
  have h := congrFun normalizedDerivOfComplex_E₄ τ
  change K⁻¹ * deriv ((E₄ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) =
    (3 : ℂ)⁻¹ * (EisensteinSeries.E2 τ * E₄ τ - E₆ τ) at h
  calc
    _ = K * (K⁻¹ * deriv ((E₄ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ K_ne_zero, one_mul]
    _ = _ := by rw [h]; ring

theorem deriv_E6 (τ : ℍ) :
    deriv ((E₆ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) =
      K * (EisensteinSeries.E2 τ * E₆ τ - E₄ τ ^ 2) / 2 := by
  have h := congrFun normalizedDerivOfComplex_E₆ τ
  change K⁻¹ * deriv ((E₆ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) =
    (2 : ℂ)⁻¹ * (EisensteinSeries.E2 τ * E₆ τ - E₄ τ ^ 2) at h
  calc
    _ = K * (K⁻¹ * deriv ((E₆ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ)) := by
      rw [← mul_assoc, mul_inv_cancel₀ K_ne_zero, one_mul]
    _ = _ := by rw [h]; ring

theorem hasDerivAt_E4 (τ : ℍ) :
    HasDerivAt ((E₄ : ℍ → ℂ) ∘ ofComplex)
      (K * (EisensteinSeries.E2 τ * E₄ τ - E₆ τ) / 3) (τ : ℂ) := by
  rw [← deriv_E4]
  exact (UpperHalfPlane.mdifferentiableAt_iff.mp (mdiff_E4 τ)).hasDerivAt

theorem hasDerivAt_E6 (τ : ℍ) :
    HasDerivAt ((E₆ : ℍ → ℂ) ∘ ofComplex)
      (K * (EisensteinSeries.E2 τ * E₆ τ - E₄ τ ^ 2) / 2) (τ : ℂ) := by
  rw [← deriv_E6]
  exact (UpperHalfPlane.mdifferentiableAt_iff.mp (mdiff_E6 τ)).hasDerivAt

theorem hasDerivAt_discriminant (τ : ℍ) :
    HasDerivAt (ModularForm.discriminant ∘ ofComplex)
      (K * EisensteinSeries.E2 τ * ModularForm.discriminant τ) (τ : ℂ) := by
  have h := (((hasDerivAt_E4 τ).pow 3).sub ((hasDerivAt_E6 τ).pow 2)).div_const 1728
  convert h using 1
  · funext z
    exact discriminant_eq_E₄_cube_sub_E₆_sq (ofComplex z)
  · simp only [Function.comp_apply, ofComplex_apply]
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring

theorem hasDerivAt_j (τ : ℍ) :
    HasDerivAt (j ∘ ofComplex)
      (-(K * E₄ τ ^ 2 * E₆ τ) / ModularForm.discriminant τ) (τ : ℂ) := by
  have h := ((hasDerivAt_E4 τ).pow 3).div (hasDerivAt_discriminant τ)
    (by simpa only [Function.comp_apply, ofComplex_apply] using discriminant_ne_zero τ)
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, ofComplex_apply, Pi.pow_apply]
    field_simp
    ring

theorem E6_ne_zero_of_E4_eq_zero {τ : ℍ} (h4 : E₄ τ = 0) : E₆ τ ≠ 0 := by
  intro h6
  have hΔ := discriminant_ne_zero τ
  rw [discriminant_eq_E₄_cube_sub_E₆_sq, h4, h6] at hΔ
  norm_num at hΔ

theorem analyticOrderAt_E4_of_eq_zero {τ : ℍ} (h4 : E₄ τ = 0) :
    analyticOrderAt ((E₄ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) = 1 := by
  apply (analyticAt_comp mdiff_E4 τ).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simpa only [Function.comp_apply, ofComplex_apply] using h4
  · rw [deriv_E4, h4]
    simp [E6_ne_zero_of_E4_eq_zero h4]

theorem analyticOrderAt_E6_of_eq_zero {τ : ℍ} (h6 : E₆ τ = 0) :
    analyticOrderAt ((E₆ : ℍ → ℂ) ∘ ofComplex) (τ : ℂ) = 1 := by
  have h4 : E₄ τ ≠ 0 := fun h4 => E6_ne_zero_of_E4_eq_zero h4 h6
  apply (analyticAt_comp mdiff_E6 τ).analyticOrderAt_eq_one_of_zero_deriv_ne_zero
  · simpa only [Function.comp_apply, ofComplex_apply] using h6
  · rw [deriv_E6, h6]
    simp [h4]

theorem analyticAt_j (τ : ℍ) : AnalyticAt ℂ (j ∘ ofComplex) (τ : ℂ) :=
  analyticAt_comp ((mdiff_E4.pow 3).div mdiff_discriminant
    discriminant_ne_zero) τ

theorem analyticOrderAt_j_sub_of_regular {τ : ℍ}
    (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    analyticOrderAt (fun z : ℂ => j (ofComplex z) - j τ) (τ : ℂ) = 1 := by
  have hd : deriv (j ∘ ofComplex) (τ : ℂ) ≠ 0 := by
    rw [(hasDerivAt_j τ).deriv]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero
      (mul_ne_zero K_ne_zero (pow_ne_zero _ h4)) h6)) (discriminant_ne_zero τ)
  simpa only [Function.comp_apply, ofComplex_apply] using
    (analyticAt_j τ).analyticOrderAt_sub_eq_one_of_deriv_ne_zero hd

theorem analyticOrderAt_j_sub_of_E4_eq_zero {τ : ℍ} (h4 : E₄ τ = 0) :
    analyticOrderAt (fun z : ℂ => j (ofComplex z) - j τ) (τ : ℂ) = 3 := by
  have hF : (fun z : ℂ => j (ofComplex z) - j τ) =
      ((E₄ : ℍ → ℂ) ∘ ofComplex) ^ 3 *
        fun z => ((ModularForm.discriminant ∘ ofComplex) z)⁻¹ := by
    funext z
    simp [j, h4, div_eq_mul_inv]
  have h4a := analyticAt_comp mdiff_E4 τ
  have hΔi : AnalyticAt ℂ (fun z => ((ModularForm.discriminant ∘ ofComplex) z)⁻¹)
      (τ : ℂ) := (analyticAt_comp mdiff_discriminant τ).inv
        (by simpa only [Function.comp_apply, ofComplex_apply] using discriminant_ne_zero τ)
  rw [hF, analyticOrderAt_mul (h4a.pow 3) hΔi, analyticOrderAt_pow h4a,
    analyticOrderAt_E4_of_eq_zero h4,
    hΔi.analyticOrderAt_eq_zero.mpr (by
      simpa only [Function.comp_apply, ofComplex_apply] using inv_ne_zero (discriminant_ne_zero τ))]
  norm_num

theorem j_eq_of_E6_eq_zero {τ : ℍ} (h6 : E₆ τ = 0) : j τ = 1728 := by
  rw [j, div_eq_iff (discriminant_ne_zero τ), discriminant_eq_E₄_cube_sub_E₆_sq, h6]
  ring

theorem analyticOrderAt_j_sub_of_E6_eq_zero {τ : ℍ} (h6 : E₆ τ = 0) :
    analyticOrderAt (fun z : ℂ => j (ofComplex z) - j τ) (τ : ℂ) = 2 := by
  have hF : (fun z : ℂ => j (ofComplex z) - j τ) =
      ((E₆ : ℍ → ℂ) ∘ ofComplex) ^ 2 *
        fun z => ((ModularForm.discriminant ∘ ofComplex) z)⁻¹ := by
    funext z
    rw [j_eq_of_E6_eq_zero h6]
    simp only [j, Pi.mul_apply, Pi.pow_apply, Function.comp_apply]
    rw [div_sub' (discriminant_ne_zero _), div_eq_mul_inv]
    congr 1
    rw [discriminant_eq_E₄_cube_sub_E₆_sq]
    ring
  have h6a := analyticAt_comp mdiff_E6 τ
  have hΔi : AnalyticAt ℂ (fun z => ((ModularForm.discriminant ∘ ofComplex) z)⁻¹)
      (τ : ℂ) := (analyticAt_comp mdiff_discriminant τ).inv
        (by simpa only [Function.comp_apply, ofComplex_apply] using discriminant_ne_zero τ)
  rw [hF, analyticOrderAt_mul (h6a.pow 2) hΔi, analyticOrderAt_pow h6a,
    analyticOrderAt_E6_of_eq_zero h6,
    hΔi.analyticOrderAt_eq_zero.mpr (by
      simpa only [Function.comp_apply, ofComplex_apply] using inv_ne_zero (discriminant_ne_zero τ))]
  norm_num

/-- The actual local multiplicity of the classical modular invariant. -/
def jMultiplicity (τ : ℍ) : ℕ := if E₄ τ = 0 then 3 else if E₆ τ = 0 then 2 else 1

theorem meromorphicOrderAt_j_sub (τ : ℍ) :
    meromorphicOrderAt (fun z : ℂ => j (ofComplex z) - j τ) (τ : ℂ) =
      ((jMultiplicity τ : ℤ) : WithTop ℤ) := by
  have ha := (analyticAt_j τ).sub (analyticAt_const (v := j τ))
  change AnalyticAt ℂ (fun z : ℂ => j (ofComplex z) - j τ) (τ : ℂ) at ha
  rw [ha.meromorphicOrderAt_eq]
  unfold jMultiplicity
  split_ifs with h4 h6
  · rw [analyticOrderAt_j_sub_of_E4_eq_zero h4]; rfl
  · rw [analyticOrderAt_j_sub_of_E6_eq_zero h6]; rfl
  · rw [analyticOrderAt_j_sub_of_regular h4 h6]; rfl

end IntervalsTuran.OriginalProof.Section2.AnalyticJLocalOrder
