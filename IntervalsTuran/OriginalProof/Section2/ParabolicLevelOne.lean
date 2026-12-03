/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under the Apache License, Version 2.0; see LICENSE.

The level-one proof is extracted from TianyiPeng/fermats-last-theorem,
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a. The original argument is
retained with explicit API adaptations. This is a current-pin split port, not an
original-pin build. See external-audit/adapter-v0.7/parabolic-level-one/.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriods.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups

namespace IntervalsTuran.OriginalProof.Section2.ParabolicLevelOne

open ModularCurve.Period CongruenceSubgroup

theorem trace_T_sq : ((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4 := by
  rw [Matrix.trace_fin_two]
  simp [ModularGroup.T]

theorem trace_neg_one_sq : ((-1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4 := by
  rw [Matrix.trace_fin_two]
  simp

theorem S_mul_S : (ModularGroup.S : SL(2, ℤ)) * ModularGroup.S = -1 := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simpa using ModularGroup.S_mul_S_eq

def toGammaOne (g : SL(2, ℤ)) : Gamma 1 :=
  ⟨g, by simp [CongruenceSubgroup.Gamma_one_top]⟩

@[scoped simp]
theorem coe_toGammaOne (g : SL(2, ℤ)) : ((toGammaOne g : Gamma 1) : SL(2, ℤ)) = g := rfl

theorem toGammaOne_mul (g h : SL(2, ℤ)) : toGammaOne (g * h) = toGammaOne g * toGammaOne h := rfl

theorem toGammaOne_one : toGammaOne 1 = 1 := rfl

theorem toGammaOne_inv (g : SL(2, ℤ)) : toGammaOne g⁻¹ = (toGammaOne g)⁻¹ := rfl

theorem toGammaOne_coe (γ : Gamma 1) : toGammaOne (γ : SL(2, ℤ)) = γ := by
  ext; rfl

theorem eq_zero_of_mem_parabolicHoms_gamma_one (φ : Additive (Gamma 1) →+ ℤ)
    (hφ : φ ∈ parabolicHoms ℤ (Gamma 1) ℤ) : φ = 0 := by
  rw [mem_parabolicHoms_iff] at hφ

  let ψ : SL(2, ℤ) → ℤ := fun g => φ (Additive.ofMul (toGammaOne g))
  have hψ_mul : ∀ g h, ψ (g * h) = ψ g + ψ h := by
    intro g h
    simp only [ψ, toGammaOne_mul, ofMul_mul, map_add]
  have hψ_one : ψ 1 = 0 := by
    simp only [ψ, toGammaOne_one, ofMul_one, map_zero]
  have hψ_inv : ∀ g, ψ g⁻¹ = -ψ g := by
    intro g
    have h := hψ_mul g g⁻¹
    rw [mul_inv_cancel, hψ_one] at h
    omega

  have hT : ψ ModularGroup.T = 0 := hφ (toGammaOne ModularGroup.T) trace_T_sq

  have hneg : ψ (-1) = 0 := hφ (toGammaOne (-1)) trace_neg_one_sq

  have hS : ψ ModularGroup.S = 0 := by
    have h := hψ_mul ModularGroup.S ModularGroup.S
    rw [S_mul_S, hneg] at h
    omega

  have hall : ∀ g : SL(2, ℤ), ψ g = 0 := by
    intro g
    have hg : g ∈ Subgroup.closure ({ModularGroup.S, ModularGroup.T} : Set SL(2, ℤ)) := by
      rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
        rcases hx with rfl | rfl
        · exact hS
        · exact hT
    | one => exact hψ_one
    | mul x y _ _ hx hy => rw [hψ_mul, hx, hy, add_zero]
    | inv x _ hx => rw [hψ_inv, hx, neg_zero]
  ext γ
  have h := hall (Additive.toMul γ : Gamma 1)
  simp only [ψ, toGammaOne_coe, ofMul_toMul] at h
  simp at h ⊢
  exact h

theorem parabolicHoms_gamma_one_eq_bot : parabolicHoms ℤ (Gamma 1) ℤ = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  exact eq_zero_of_mem_parabolicHoms_gamma_one φ hφ

theorem finrank_parabolicHoms_gamma_one : Module.finrank ℤ (parabolicHoms ℤ (Gamma 1) ℤ) = 0 := by
  rw [parabolicHoms_gamma_one_eq_bot, finrank_bot]

/-- The genuine principal-level-one parabolic rank bound, with no geometric input. -/
theorem finrank_parabolicHoms_gamma_one_le_two_mul_finrank_cuspForm :
    Module.finrank ℤ (parabolicHoms ℤ (Gamma 1) ℤ) ≤
      2 * Module.finrank ℂ (CuspForm (Gamma 1) 2) := by
  rw [finrank_parabolicHoms_gamma_one]
  exact Nat.zero_le _

/-- The same zero-space statement for the full modular subgroup. -/
theorem parabolicHoms_top_eq_bot :
    parabolicHoms ℤ (⊤ : Subgroup SL(2, ℤ)) ℤ = ⊥ := by
  rw [← Gamma_one_top]
  exact parabolicHoms_gamma_one_eq_bot

/-- The full modular subgroup has no nonzero integer parabolic characters. -/
theorem finrank_parabolicHoms_top :
    Module.finrank ℤ (parabolicHoms ℤ (⊤ : Subgroup SL(2, ℤ)) ℤ) = 0 := by
  rw [parabolicHoms_top_eq_bot, finrank_bot]

theorem finrank_parabolicHoms_top_le_two_mul_finrank_cuspForm :
    Module.finrank ℤ (parabolicHoms ℤ (⊤ : Subgroup SL(2, ℤ)) ℤ) ≤
      2 * Module.finrank ℂ (CuspForm (⊤ : Subgroup SL(2, ℤ)) 2) := by
  rw [finrank_parabolicHoms_top]
  exact Nat.zero_le _

end IntervalsTuran.OriginalProof.Section2.ParabolicLevelOne
