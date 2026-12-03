/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The actual j definition and the elliptic-point proofs are selected from
TianyiPeng/fermats-last-theorem at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, originally copyright Anthropic, PBC.
See external-audit/adapter-v0.13/analytic-j-basic/ for the complete sources,
licenses, selected declarations, and exact adaptation record.
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The actual modular j function and its elliptic-point values

The shared function is literally E₄³/Δ on the upper half-plane. The selected
proofs show its values at rho and i using the actual S and ST actions; no
abstract function with assumed special values is substituted. This module
supplies neither a level-N function field nor the geometric dimension bound.
-/

@[expose] public section
set_option autoImplicit false

open UpperHalfPlane ModularForm SlashInvariantForm
open scoped MatrixGroups

noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AnalyticJBasic

def j : ℍ → ℂ := fun z => E₄ z ^ 3 / ModularForm.discriminant z

lemma j_mul_discriminant (z : ℍ) : j z * ModularForm.discriminant z = E₄ z ^ 3 :=
  div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero z)

def rho : ℍ := ⟨-1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I, by
  simp only [Complex.add_im, Complex.div_ofNat_im, Complex.neg_im, Complex.one_im, neg_zero,
    zero_div, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
    Complex.I_re, mul_zero, add_zero, zero_add]
  positivity⟩

theorem coe_rho : ((rho : ℍ) : ℂ) = -1 / 2 + (Real.sqrt 3 / 2 : ℝ) * Complex.I := rfl

theorem rho_sq : ((rho : ℍ) : ℂ) ^ 2 + (rho : ℂ) + 1 = 0 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num
  rw [coe_rho]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  linear_combination (1 / 4 : ℂ) * h3 - (1/4:ℂ) * h3 + (-(1:ℂ)/4) * (h3)

theorem ST_smul_rho : (ModularGroup.S * ModularGroup.T) • rho = rho := by
  have hρ := rho_sq
  have hne : ((rho : ℍ) : ℂ) + 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    rw [coe_rho] at him
    simp at him
  apply UpperHalfPlane.ext
  rw [UpperHalfPlane.specialLinearGroup_apply]
  simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T]
  simp only [Matrix.cons_mul, Matrix.vecMul_cons, Matrix.head_cons, Matrix.tail_cons,
    Matrix.empty_vecMul, Matrix.empty_mul]
  simp
  field_simp
  linear_combination -hρ

theorem E₄_rho : ModularForm.E₄ rho = 0 := by
  set γ : SL(2, ℤ) := ModularGroup.S * ModularGroup.T with hγ
  have hmem : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have h4 : (ModularForm.E₄ : ℍ → ℂ) ((γ : GL (Fin 2) ℝ) • rho) =
      denom (γ : GL (Fin 2) ℝ) rho ^ (4 : ℤ) * ModularForm.E₄ rho :=
    SlashInvariantForm.slash_action_eqn'' _ hmem rho
  rw [← ModularGroup.sl_moeb, hγ, ST_smul_rho] at h4
  have hden : denom ((ModularGroup.S * ModularGroup.T : SL(2, ℤ)) : GL (Fin 2) ℝ) rho =
      (rho : ℂ) + 1 := by
    simp [denom, ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hden] at h4

  have hω : ((rho : ℂ) + 1) ^ 2 = ((rho : ℂ) + 1) - 1 := by linear_combination rho_sq
  have hω4 : ((rho : ℂ) + 1) ^ (4 : ℤ) = -((rho : ℂ) + 1) := by
    rw [show ((rho : ℂ) + 1) ^ (4 : ℤ) = (((rho : ℂ) + 1) ^ 2) ^ 2 by norm_cast; ring, hω]
    linear_combination rho_sq
  rw [hω4] at h4
  have hne : -((rho : ℂ) + 1) - 1 ≠ 0 := by
    intro h
    have him := congrArg Complex.im h
    rw [coe_rho] at him
    simp at him
  have : (-((rho : ℂ) + 1) - 1) * ModularForm.E₄ rho = 0 := by linear_combination -h4
  rcases mul_eq_zero.mp this with h | h
  · exact absurd h hne
  · exact h

theorem j_rho : j rho = 0 := by
  rw [j, E₄_rho]
  simp

theorem S_smul_I : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [modular_S_smul]
  change (-(UpperHalfPlane.I : ℂ))⁻¹ = (UpperHalfPlane.I : ℂ)
  rw [coe_I, Complex.inv_def]
  simp

theorem E₆_I : ModularForm.E₆ UpperHalfPlane.I = 0 := by
  have hmem : ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨ModularGroup.S, rfl⟩
  have h6 : (ModularForm.E₆ : ℍ → ℂ) (((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) • UpperHalfPlane.I) =
      denom ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) UpperHalfPlane.I ^ (6 : ℤ) *
        ModularForm.E₆ UpperHalfPlane.I :=
    SlashInvariantForm.slash_action_eqn'' _ hmem UpperHalfPlane.I
  rw [← ModularGroup.sl_moeb, S_smul_I] at h6
  have hden : denom ((ModularGroup.S : SL(2, ℤ)) : GL (Fin 2) ℝ) UpperHalfPlane.I = Complex.I := by
    simp [denom, ModularGroup.coe_S]
  rw [hden, show (Complex.I) ^ (6 : ℤ) = -1 by
    rw [show (6 : ℤ) = ((6 : ℕ) : ℤ) from rfl, zpow_natCast]
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Complex.I_sq]; norm_num] at h6
  linear_combination h6 / 2

theorem j_I : j UpperHalfPlane.I = 1728 := by
  have hΔ := ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq UpperHalfPlane.I
  rw [E₆_I] at hΔ
  have hΔ0 := ModularForm.discriminant_ne_zero UpperHalfPlane.I
  have hE4 : ModularForm.E₄ UpperHalfPlane.I ≠ 0 := by
    intro h
    apply hΔ0
    rw [hΔ, h]
    norm_num
  rw [j, hΔ]
  field_simp
  ring

end IntervalsTuran.OriginalProof.Section2.AnalyticJBasic
end
