/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Complete fixed upstream case split, supplied by proved actual Gamma-zero
and diamond-orbit separation theorems.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GammaHDiamondSeparation
public import IntervalsTuran.OriginalProof.Section2.GammaZeroOrbitSeparation

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
namespace IntervalsTuran.OriginalProof.Section2.GammaHOrbitSeparation

theorem exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) (τ τ' : UpperHalfPlane)
    (hτ : ∀ γ ∈ CohCarrier.GammaH N H, γ • τ ≠ τ') :
    ∃ (k : ℤ) (g h : ModularForm (CohCarrier.GammaH N H : Subgroup (GL (Fin 2) ℝ)) k),
      (g : UpperHalfPlane → ℂ) τ * (h : UpperHalfPlane → ℂ) τ' ≠
        (g : UpperHalfPlane → ℂ) τ' * (h : UpperHalfPlane → ℂ) τ := by
  classical
  by_cases hex : ∃ γ₀ : SL(2, ℤ), γ₀ ∈ CongruenceSubgroup.Gamma0 N ∧ γ₀ • τ = τ'
  · obtain ⟨γ₀, hγ₀, hτ'⟩ := hex
    exact GammaHDiamondSeparation.exists_gammaH_apply_mul_apply_ne_of_forall_smul_ne_of_gamma0_smul_eq N H τ τ' hτ γ₀ hγ₀ hτ'
  · have h0 : ∀ γ : CongruenceSubgroup.Gamma0 N, (γ : SL(2, ℤ)) • τ ≠ τ' :=
      fun γ hγ => hex ⟨γ.1, γ.2, hγ⟩
    obtain ⟨k, g, h, hne⟩ := GammaZeroOrbitSeparation.exists_gamma0_apply_mul_apply_ne_of_forall_smul_ne N τ τ' h0
    have hle : ((CohCarrier.GammaH N H : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
        ((CongruenceSubgroup.Gamma0 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) :=
      Subgroup.map_mono (CohCarrier.GammaH_le_Gamma0 H)
    refine ⟨k, ModularCurve.restrictForm hle g, ModularCurve.restrictForm hle h, ?_⟩
    rw [ModularCurve.coe_restrictForm, ModularCurve.coe_restrictForm]
    exact hne

end IntervalsTuran.OriginalProof.Section2.GammaHOrbitSeparation
