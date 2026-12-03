/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The analytic bounds and Fricke holomorphy argument are selected from
TianyiPeng/fermats-last-theorem at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, originally copyright Anthropic, PBC.
See external-audit/adapter-v0.14/fricke-holomorphy/ for source and provenance.
-/
module

public import IntervalsTuran.OriginalProof.Section2.WeierstrassTorsionHolomorphy
public import Mathlib.Tactic.FinCases

/-!
# Holomorphy and bounds for the actual Fricke functions

For a positive level and a nonzero index, the canonical normalized Weierstrass
and Fricke functions are holomorphic on the upper half-plane. The normalized
Weierstrass function is bounded at infinity, and the Fricke function becomes
bounded after multiplication by the discriminant.

All analytic inputs are proved from the lattice series and standard modular
forms. No holomorphy or boundedness hypothesis on a Fricke function is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FrickeHolomorphy

open Complex Real
open UpperHalfPlane hiding I
open scoped Manifold
open LevelNFunctionRing WeierstrassTorsionHolomorphy

lemma val_hyps {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    (a 0).val < N ∧ (a 1).val < N ∧ ((a 0).val ≠ 0 ∨ (a 1).val ≠ 0) := by
  refine ⟨ZMod.val_lt _, ZMod.val_lt _, ?_⟩
  by_contra h
  push Not at h
  apply ha
  funext j
  fin_cases j
  · exact (ZMod.val_eq_zero _).mp h.1
  · exact (ZMod.val_eq_zero _).mp h.2

theorem mdifferentiable_wp {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (wp N a) := by
  obtain ⟨h1, h2, h0⟩ := val_hyps ha
  exact (mdifferentiable_wpTorsion h1 h2 h0).const_smul ((2 * π * I) ^ 2)⁻¹

theorem mdifferentiable_fricke {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke N a) := by
  have hW : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (wp N a) := mdifferentiable_wp ha
  have hE : MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
      (fun τ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) :=
    (ModularForm.E₄.holo'.mul ModularForm.E₆.holo').div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero
  have hc : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ ↦ (-1 / 2592 : ℂ)) := mdifferentiable_const
  have heq : fricke N a = (fun _ : ℍ ↦ (-1 / 2592 : ℂ)) *
      (fun τ ↦ ModularForm.E₄ τ * ModularForm.E₆ τ / ModularForm.discriminant τ) *
        wp N a := by
    funext τ
    simp only [fricke, Pi.mul_apply]
    ring
  rw [heq]
  exact (hc.mul hE).mul hW

def wpNormSeries (N a₁ a₂ : ℕ) (τ : ℂ) : ℂ :=
  zetaN N ^ a₂ * qN N τ ^ a₁ / (1 - zetaN N ^ a₂ * qN N τ ^ a₁) ^ 2 + 1 / 12 +
    ∑' p : ℕ+ × ℕ+, wpTail N a₁ a₂ p τ

lemma wpTorsionSeries_eq (N a₁ a₂ : ℕ) (τ : ℂ) :
    wpTorsionSeries N a₁ a₂ τ = (2 * π * I) ^ 2 * wpNormSeries N a₁ a₂ τ := rfl


lemma wp_eq_wpNormSeries {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N} (ha : a ≠ 0) (τ : ℍ) :
    wp N a τ = wpNormSeries N (a 0).val (a 1).val τ := by
  obtain ⟨h1, h2, h0⟩ := val_hyps ha
  change ((2 * π * I) ^ 2)⁻¹ * wpTorsion N (a 0).val (a 1).val τ = _
  rw [wpTorsion_eq_wpTorsionSeries h1 h2 h0, wpTorsionSeries_eq,
    inv_mul_cancel_left₀ (pow_ne_zero 2 Complex.two_pi_I_ne_zero)]

lemma norm_wpNormSeries_le {N a₁ : ℕ} (ha₁ : a₁ < N) (a₂ : ℕ) :
    ∃ M : ℝ, ∀ τ : ℂ, 1 ≤ τ.im → ‖wpNormSeries N a₁ a₂ τ‖ ≤ M := by
  have hN : 0 < N := by omega
  set ρ : ℝ := Real.exp (-(2 * π * 1 / N)) with hρ
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := by
    rw [hρ, Real.exp_lt_one_iff, neg_lt_zero]
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  obtain ⟨T, hT⟩ := summable_wpTail_majorant hρ0 hρ1
  set K : ℂ := zetaN N ^ a₂ / (1 - zetaN N ^ a₂) ^ 2 with hK
  refine ⟨‖K‖ + 1 / (1 - ρ) ^ 2 + ‖(1 / 12 : ℂ)‖ + T, fun τ hτ ↦ ?_⟩
  have hq : ‖qN N τ‖ ≤ ρ := norm_qN_le_of_le_im N hτ
  have hqa : ‖zetaN N ^ a₂ * qN N τ ^ a₁‖ ≤ ρ ^ a₁ := by
    rw [norm_mul, norm_pow, norm_zetaN, one_pow, one_mul, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hq a₁
  have hhead : ‖zetaN N ^ a₂ * qN N τ ^ a₁ / (1 - zetaN N ^ a₂ * qN N τ ^ a₁) ^ 2‖ ≤
      ‖K‖ + 1 / (1 - ρ) ^ 2 := by
    have hKn : 0 ≤ ‖K‖ := norm_nonneg _
    have hρn : (0 : ℝ) ≤ 1 / (1 - ρ) ^ 2 := by positivity
    rcases Nat.eq_zero_or_pos a₁ with ha | ha
    · subst ha
      simp only [pow_zero, mul_one, ← hK]
      linarith
    · set r := zetaN N ^ a₂ * qN N τ ^ a₁ with hr
      have hr1 : ‖r‖ ≤ ρ := hqa.trans (pow_le_of_le_one hρ0 hρ1.le ha.ne')
      have h1r : 1 - ρ ≤ ‖1 - r‖ := by
        have := norm_sub_norm_le (1 : ℂ) r
        rw [norm_one] at this
        linarith
      have hpos : 0 < 1 - ρ := by linarith
      have : ‖r / (1 - r) ^ 2‖ ≤ 1 / (1 - ρ) ^ 2 := by
        rw [norm_div, norm_pow]
        have hr' : ‖r‖ ≤ 1 := hr1.trans hρ1.le
        have hden : (1 - ρ) ^ 2 ≤ ‖1 - r‖ ^ 2 := pow_le_pow_left₀ hpos.le h1r 2
        have hden0 : 0 < ‖1 - r‖ ^ 2 := lt_of_lt_of_le (by positivity) hden
        rw [div_le_div_iff₀ hden0 (by positivity), one_mul]
        nlinarith [norm_nonneg r]
      linarith
  have htail : ‖∑' p : ℕ+ × ℕ+, wpTail N a₁ a₂ p τ‖ ≤ T :=
    tsum_of_norm_bounded hT fun p ↦ (norm_wpTail_le ha₁ a₂ p (by linarith)).trans (by gcongr)
  unfold wpNormSeries
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
  linarith


theorem isBoundedAtImInfty_wp {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    IsBoundedAtImInfty (wp N a) := by
  obtain ⟨M, hM⟩ := norm_wpNormSeries_le (ZMod.val_lt (a 0)) (a 1).val
  rw [isBoundedAtImInfty_iff]
  exact ⟨M, 1, fun τ hτ ↦ by rw [wp_eq_wpNormSeries ha]; exact hM τ hτ⟩

theorem fricke_mul_discriminant {N : ℕ} (a : Fin 2 → ZMod N) (τ : ℍ) :
    fricke N a τ * CuspForm.discriminant τ =
      (-1 / 2592 : ℂ) * (ModularForm.E₄ τ * ModularForm.E₆ τ) * wp N a τ := by
  rw [CuspForm.coe_discriminant]
  have hΔ0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  simp only [fricke]
  field_simp

theorem isBoundedAtImInfty_fricke_mul_discriminant {N : ℕ} [NeZero N]
    {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    IsBoundedAtImInfty (fricke N a * ⇑CuspForm.discriminant) := by
  have hB := ((ModularFormClass.bdd_at_infty ModularForm.E₄).mul
    (ModularFormClass.bdd_at_infty ModularForm.E₆)).mul (isBoundedAtImInfty_wp ha)
  have heq : (fricke N a * ⇑CuspForm.discriminant : ℍ → ℂ) =
      fun τ ↦ (-1 / 2592 : ℂ) *
        ((ModularForm.E₄ τ * ModularForm.E₆ τ) * wp N a τ) := by
    funext τ
    rw [Pi.mul_apply, fricke_mul_discriminant]
    ring
  rw [heq]
  exact hB.const_mul_left _

end IntervalsTuran.OriginalProof.Section2.FrickeHolomorphy
