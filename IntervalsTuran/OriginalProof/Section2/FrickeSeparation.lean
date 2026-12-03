/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The q-expansion cancellation and separation argument is selected from
TianyiPeng/fermats-last-theorem at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete sources and exact adaptations are retained in
external-audit/adapter-v0.15/fricke-separation/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.WeierstrassTorsionQExpansion
public import IntervalsTuran.OriginalProof.Section2.FrickeModularity

/-!
# Separation of the actual Fricke functions

The nonzero constant coefficient of E₄ E₆ permits cancellation in the
power-series domain. Clearing the actual discriminant then reduces equality
of the existing Fricke functions to equality of the existing normalized
Weierstrass functions. Their coefficients determine the index up to sign.

No separation, injectivity or faithful-action hypothesis is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FrickeSeparation

open UpperHalfPlane ModularForm
open scoped Manifold
open LevelNFunctionRing FrickeHolomorphy WeierstrassTorsionQExpansion

lemma periodic_E4E6 (N : ℕ) :
    Function.Periodic ((⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ) ∘ ofComplex) N := by
  have h4 := (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
    one_mem_strictPeriods_SL).nat_mul N
  have h6 := (SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₆
    one_mem_strictPeriods_SL).nat_mul N
  intro τ
  have e4 := h4 τ
  have e6 := h6 τ
  simp only [Complex.ofReal_one, mul_one, Function.comp_apply] at e4 e6
  simp only [Function.comp_apply, Pi.mul_apply, e4, e6]

lemma analyticAt_cuspFunction_E4E6 {N : ℕ} (hN : N ≠ 0) :
    AnalyticAt ℂ (cuspFunction N (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ)) 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  exact analyticAt_cuspFunction_zero hN' (periodic_E4E6 N)
    (ModularForm.E₄.holo'.mul ModularForm.E₆.holo')
    ((ModularFormClass.bdd_at_infty ModularForm.E₄).mul
      (ModularFormClass.bdd_at_infty ModularForm.E₆))

lemma analyticAt_cuspFunction_wp {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    AnalyticAt ℂ (cuspFunction N (wp N a)) 0 := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  exact analyticAt_cuspFunction_zero hN (periodic_wp ha)
    (mdifferentiable_wp ha) (isBoundedAtImInfty_wp ha)

lemma qExpansion_E4E6_coeff_zero {N : ℕ} (hN : N ≠ 0) :
    (qExpansion N (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ)).coeff 0 = 1 := by
  rw [qExpansion_coeff_width (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ)
    hN (by simpa using periodic_E4E6 1)
    (ModularForm.E₄.holo'.mul ModularForm.E₆.holo')
    ((ModularFormClass.bdd_at_infty ModularForm.E₄).mul
      (ModularFormClass.bdd_at_infty ModularForm.E₆)) 0,
    ite_eq_left (dvd_zero N), Nat.zero_div,
    ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
    PowerSeries.coeff_zero_eq_constantCoeff, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) (by decide),
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) (by decide), mul_one]

theorem qExpansion_wp_eq_of_E4E6_mul_eq {N : ℕ} [NeZero N] {a b : Fin 2 → ZMod N}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ) * wp N a =
      (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ) * wp N b) :
    qExpansion N (wp N a) = qExpansion N (wp N b) := by
  have hE := analyticAt_cuspFunction_E4E6 (NeZero.ne N)
  have hq := congrArg (qExpansion (N : ℝ)) h
  rw [qExpansion_mul hE (analyticAt_cuspFunction_wp ha),
    qExpansion_mul hE (analyticAt_cuspFunction_wp hb)] at hq
  have hne : qExpansion N (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ) ≠ 0 := by
    intro h0
    have := qExpansion_E4E6_coeff_zero (NeZero.ne N)
    rw [h0, map_zero] at this
    exact zero_ne_one this
  exact mul_left_cancel₀ hne hq

theorem wp_eq_of_fricke_eq {N : ℕ} [NeZero N] {a b : Fin 2 → ZMod N}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : fricke N a = fricke N b) : wp N a = wp N b := by
  have hH : (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ) * wp N a =
      (⇑ModularForm.E₄ * ⇑ModularForm.E₆ : ℍ → ℂ) * wp N b := by
    funext τ
    have ea := fricke_mul_discriminant a τ
    have eb := fricke_mul_discriminant b τ
    rw [congrFun h τ] at ea
    simp only [Pi.mul_apply]
    linear_combination (2592) * (ea - eb)
  have hq := qExpansion_wp_eq_of_E4E6_mul_eq ha hb hH
  funext τ
  have hsa := hasSum_qExpansion_wp ha τ
  have hsb := hasSum_qExpansion_wp hb τ
  rw [← hq] at hsb
  exact hsa.unique hsb

theorem fricke_eq_imp {N : ℕ} [NeZero N] {a b : Fin 2 → ZMod N}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : fricke N a = fricke N b) : b = a ∨ b = -a :=
  wp_eq_imp ha hb (wp_eq_of_fricke_eq ha hb h)

theorem fricke_eq_iff {N : ℕ} [NeZero N] {a b : Fin 2 → ZMod N}
    (ha : a ≠ 0) (hb : b ≠ 0) : fricke N a = fricke N b ↔ b = a ∨ b = -a := by
  constructor
  · exact fricke_eq_imp ha hb
  · rintro (rfl | rfl)
    · rfl
    · exact (FrickeModularity.fricke_neg_fun a).symm

end IntervalsTuran.OriginalProof.Section2.FrickeSeparation
