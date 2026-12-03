/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
The rational slash calculations are adapted from the pinned upstream
Atkin-Lehner source retained in verification/resume-work/hecke/upstream.
-/
module
public import IntervalsTuran.OriginalProof.Section2.AtkinLehnerRationalAutomorphism

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped MatrixGroups ModularForm Pointwise

namespace A2K1A
open UpperHalfPlane CongruenceSubgroup ModularCurve Matrix IntermediateField HahnSeries
open scoped ALData
section Main

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {ℓ : ℕ} [NeZero ℓ] (d : ALData M ℓ)

local notation "L" => AlgebraicClosure ℚ

theorem σ₀_apply_bot {k : ℤ} (f g : ModularForm (Γb M H) k) (pf pg : PowerSeries ℤ)
    (hf : IsIntegralQExp f pf) (hg : IsIntegralQExp g pg) (hg0 : intSeriesC ℚ pg ≠ 0)
    (hzt : intSeriesC ℚ pf / intSeriesC ℚ pg ∈ xHTopFunctionFieldC ℚ M H (M * ℓ)) :
    ((σ₀ d ⟨intSeriesC ℚ pf / intSeriesC ℚ pg, hzt⟩ : xHTopFunctionFieldC ℚ M H (M * ℓ)) :
        LaurentSeries ℚ) = qExpand ℚ ℓ (intSeriesC ℚ pf / intSeriesC ℚ pg) := by
  have key := σ₀_spec d (x := ⟨_, hzt⟩) (restrictForm Γt_le_Γb f) (restrictForm Γt_le_Γb g) pf pg
    hf hg hg0 rfl
  rw [alForm_γ₁_restrict, alForm_γ₁_restrict, qC_levelRaise, qC_levelRaise, ← ιC_intSeriesC hf,
    ← ιC_intSeriesC hg, ← coeffMap_qExpand, ← coeffMap_qExpand, ← map_mul] at key
  have key' := ιC_injective key
  have hne : qExpand ℚ ℓ (intSeriesC ℚ pg) ≠ 0 := fun h => hg0 (qExpand_injective ℓ (by rw [h, map_zero]))
  rw [map_div₀, eq_div_iff hne]
  exact key'

theorem σ₀_apply_levelRaise {k : ℤ} (f g : ModularForm (Γb M H) k) (pf pg : PowerSeries ℤ)
    (hf : IsIntegralQExp f pf) (hg : IsIntegralQExp g pg) (hg0 : intSeriesC ℚ pg ≠ 0)
    (hzt : qExpand ℚ ℓ (intSeriesC ℚ pf / intSeriesC ℚ pg) ∈ xHTopFunctionFieldC ℚ M H (M * ℓ)) :
    ιC ((σ₀ d ⟨qExpand ℚ ℓ (intSeriesC ℚ pf / intSeriesC ℚ pg), hzt⟩ : xHTopFunctionFieldC ℚ M H (M * ℓ)) :
        LaurentSeries ℚ) * qC (⇑g ∣[k] d.γ₄) = qC (⇑f ∣[k] d.γ₄) := by
  have hℓ : ((ℓ : ℂ) ^ k)⁻¹ ≠ 0 := inv_ne_zero (zpow_ne_zero _ (by exact_mod_cast NeZero.ne ℓ))
  have hg0' : intSeriesC ℚ (expandPS ℓ pg) ≠ 0 := by
    rw [intSeriesC_expandPS]
    exact fun h => hg0 (qExpand_injective ℓ (by rw [h, map_zero]))
  have key := σ₀_spec d (x := ⟨_, hzt⟩) (levelRaise f) (levelRaise g) (expandPS ℓ pf) (expandPS ℓ pg)
    (isIntegralQExp_levelRaise hf) (isIntegralQExp_levelRaise hg) hg0'
    (by rw [intSeriesC_expandPS, intSeriesC_expandPS, ← map_div₀])

  set F' := alForm d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ (levelRaise (ℓ := ℓ) f) with hF'
  set G' := alForm d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ (levelRaise (ℓ := ℓ) g) with hG'
  have hf4 : (⇑f ∣[k] d.γ₄) = ((ℓ : ℂ) ^ k)⁻¹⁻¹ • ⇑F' := by
    rw [hF', alForm_γ₁_levelRaise, smul_smul, inv_mul_cancel₀ hℓ, one_smul]
  have hg4 : (⇑g ∣[k] d.γ₄) = ((ℓ : ℂ) ^ k)⁻¹⁻¹ • ⇑G' := by
    rw [hG', alForm_γ₁_levelRaise, smul_smul, inv_mul_cancel₀ hℓ, one_smul]
  rw [hf4, hg4, qC_smul, qC_smul, ← key]
  ring

end Main

theorem σ₀_apply_levelRaise_top {M : ℕ} [NeZero M] {ℓ : ℕ} [NeZero ℓ]
    (d : ALData M ℓ) {k : ℤ} (f g : ModularForm (Γb M ⊤) k)
    (pf pg : PowerSeries ℤ) (hf : IsIntegralQExp f pf) (hg : IsIntegralQExp g pg)
    (hg0 : intSeriesC ℚ pg ≠ 0)
    (hzt : qExpand ℚ ℓ (intSeriesC ℚ pf / intSeriesC ℚ pg) ∈
      xHTopFunctionFieldC ℚ M ⊤ (M * ℓ)) :
    ((σ₀ d ⟨qExpand ℚ ℓ (intSeriesC ℚ pf / intSeriesC ℚ pg), hzt⟩ :
      xHTopFunctionFieldC ℚ M ⊤ (M * ℓ)) : LaurentSeries ℚ) =
        intSeriesC ℚ pf / intSeriesC ℚ pg := by
  have hγ : d.γ₄ ∈ CohCarrier.GammaH M ⊤ := by
    simpa only [CohCarrier.GammaH_top] using d.γ₄_mem_Gamma0
  have hslash (h : ModularForm (Γb M ⊤) k) : (⇑h ∣[k] d.γ₄) = ⇑h := by
    rw [ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq h _ (Subgroup.mem_map_of_mem _ hγ)
  have hspec := σ₀_apply_levelRaise d f g pf pg hf hg hg0 hzt
  rw [hslash f, hslash g, ← ιC_intSeriesC hf, ← ιC_intSeriesC hg, ← map_mul] at hspec
  exact (eq_div_iff hg0).mpr (ιC_injective hspec)

end A2K1A


#print axioms A2K1A.σ₀_apply_bot
#print axioms A2K1A.σ₀_apply_levelRaise
#print axioms A2K1A.σ₀_apply_levelRaise_top
