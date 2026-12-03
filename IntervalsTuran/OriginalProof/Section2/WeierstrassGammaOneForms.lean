/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Actual weight-two forms built from the already proved normalized Weierstrass
torsion holomorphy, Fourier bound and modular transformation.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeHolomorphy
public import IntervalsTuran.OriginalProof.Section2.FrickeModularity

/-! # Weierstrass torsion values as actual weight-two Gamma-one forms -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped MatrixGroups ModularForm Manifold

namespace IntervalsTuran.OriginalProof.Section2.WeierstrassGammaOneForms
open LevelNFunctionRing FrickeIndexAction FrickeModularity

variable (N : ℕ) [NeZero N]

lemma wp_zero : wp N 0 = 0 := by
  funext τ
  simp [wp, PeriodPair.weierstrassP_zero]

theorem mdifferentiable_wp (a : Fin 2 → ZMod N) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (wp N a) := by
  by_cases ha : a = 0
  · rw [ha, wp_zero]
    exact mdifferentiable_const
  · exact FrickeHolomorphy.mdifferentiable_wp ha

theorem isBoundedAtImInfty_wp (a : Fin 2 → ZMod N) :
    IsBoundedAtImInfty (wp N a) := by
  by_cases ha : a = 0
  · rw [ha, wp_zero]
    exact UpperHalfPlane.zero_form_isBoundedAtImInfty
  · exact FrickeHolomorphy.isBoundedAtImInfty_wp ha

theorem wp_SL_slash (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    wp N a ∣[(2 : ℤ)] γ = wp N (vecMulSL N a γ) := by
  funext τ
  rw [ModularForm.SL_slash_apply, wp_slash]
  change denomZ γ τ ^ 2 * wp N (vecMulSL N a γ) τ * denomZ γ τ ^ (-(2 : ℤ)) = _
  rw [zpow_neg, zpow_ofNat]
  field_simp [denomZ_ne_zero γ τ]

def wpForm (a : Fin 2 → ZMod N) : ModularForm Γ(N) 2 where
  toFun := wp N a
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := hA
    have h := wp_SL_slash N a γ
    rw [vecMulSL_of_mem_Gamma a hγ] at h
    simpa [Matrix.SpecialLinearGroup.mapGL, ← ModularForm.SL_slash] using h
  holo' := mdifferentiable_wp N a
  bdd_at_cusps' {c} hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    change IsBoundedAtImInfty (wp N a ∣[(2 : ℤ)] γ)
    rw [wp_SL_slash]
    exact isBoundedAtImInfty_wp N _

def W (t : ZMod N) : ℍ → ℂ := (12 : ℂ) • wp N ![0, t]

theorem W_slash (t : ZMod N) (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 N) :
    W N t ∣[(2 : ℤ)] γ = W N (t * ((γ 1 1 : ℤ) : ZMod N)) := by
  have h10 : ((γ 1 0 : ℤ) : ZMod N) = 0 := Gamma0_mem.mp hγ
  have hv : vecMulSL N ![0, t] γ = ![0, t * ((γ 1 1 : ℤ) : ZMod N)] := by
    ext i
    fin_cases i <;> simp [vecMulSL_apply, h10]
  rw [W, ModularForm.SL_smul_slash, wp_SL_slash, hv]
  rfl

def Wform (t : ZMod N) : ModularForm (Gamma1 N) 2 where
  toFun := W N t
  slash_action_eq' A hA := by
    obtain ⟨γ, hγ, rfl⟩ := hA
    have h := W_slash N t γ (Gamma1_in_Gamma0 N hγ)
    have h11 := ((Gamma1_mem N γ).mp hγ).2.1
    rw [h11, mul_one] at h
    simpa [Matrix.SpecialLinearGroup.mapGL, ← ModularForm.SL_slash] using h
  holo' := (mdifferentiable_wp N ![0, t]).const_smul 12
  bdd_at_cusps' {c} hc := by
    let F : ModularForm Γ(N) 2 := (12 : ℂ) • wpForm N ![0, t]
    have hF : (F : ℍ → ℂ) = W N t := rfl
    rw [← hF]
    apply F.bdd_at_cusps'
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc ⊢
    exact hc

/-- The actual normalized Weierstrass torsion family and its diamond action. -/
theorem exists_gamma1_two_eq_weierstrassP_and_slash :
    ∃ F : ZMod N → ModularForm (Gamma1 N) 2,
      (∀ (t : ZMod N) (τ : ℍ), F t τ =
        12 * ((2 * (Real.pi : ℂ) * Complex.I) ^ 2)⁻¹ *
          (ofTau τ).weierstrassP ((t.val : ℂ) / N)) ∧
      (∀ (t : ZMod N) (γ : SL(2, ℤ)), γ ∈ Gamma0 N →
        (F t : ℍ → ℂ) ∣[(2 : ℤ)] γ = F (t * ((γ 1 1 : ℤ) : ZMod N))) := by
  refine ⟨Wform N, ?_, W_slash N⟩
  intro t τ
  change 12 * wp N ![0, t] τ = _
  simp [wp, mul_assoc]

end IntervalsTuran.OriginalProof.Section2.WeierstrassGammaOneForms
