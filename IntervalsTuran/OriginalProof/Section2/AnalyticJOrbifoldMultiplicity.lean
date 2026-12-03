/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptation and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
The elementary stabilizer computation adapts the fixed upstream supplier
retained in verification/resume-work/abel/upstream.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AnalyticJLocalOrder
public import IntervalsTuran.OriginalProof.Section2.AnalyticJOrbitSeparation

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AnalyticJOrbifoldMultiplicity

open UpperHalfPlane ModularForm Complex SlashInvariantForm ModularGroup
open AnalyticJBasic AnalyticJLocalOrder
open scoped MatrixGroups Real Topology ModularForm Manifold Modular

lemma E₄_smul (γ : SL(2, ℤ)) (τ : ℍ) : E₄ (γ • τ) = denom γ τ ^ (4 : ℤ) * E₄ τ := by
  have h := slash_action_eqn'' (Γ := 𝒮ℒ) (k := (4 : ℤ)) E₄ (γ := (γ : GL (Fin 2) ℝ)) ⟨γ, rfl⟩ τ
  simpa [ModularGroup.sl_moeb] using h

lemma E₆_smul (γ : SL(2, ℤ)) (τ : ℍ) : E₆ (γ • τ) = denom γ τ ^ (6 : ℤ) * E₆ τ := by
  have h := slash_action_eqn'' (Γ := 𝒮ℒ) (k := (6 : ℤ)) E₆ (γ := (γ : GL (Fin 2) ℝ)) ⟨γ, rfl⟩ τ
  simpa [ModularGroup.sl_moeb] using h

lemma E₄_smul_eq_zero_iff (γ : SL(2, ℤ)) (τ : ℍ) : E₄ (γ • τ) = 0 ↔ E₄ τ = 0 := by
  rw [E₄_smul, mul_eq_zero, or_iff_right]
  exact zpow_ne_zero _ (denom_ne_zero _ _)

lemma E₆_smul_eq_zero_iff (γ : SL(2, ℤ)) (τ : ℍ) : E₆ (γ • τ) = 0 ↔ E₆ τ = 0 := by
  rw [E₆_smul, mul_eq_zero, or_iff_right]
  exact zpow_ne_zero _ (denom_ne_zero _ _)

lemma natCard_stabilizer_I : Nat.card (MulAction.stabilizer SL(2, ℤ) UpperHalfPlane.I) = 4 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun g => g ∈ ({1, -1, ModularGroup.S, -ModularGroup.S} : Finset SL(2, ℤ)))
    (fun g => (MulAction.mem_stabilizer_iff).trans ModularGroup.stabilizer_I)),
    Nat.card_eq_finsetCard]
  decide

lemma natCard_stabilizer_ρ : Nat.card (MulAction.stabilizer SL(2, ℤ) ρ) = 6 := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun g => g ∈ ({1, -1, ModularGroup.S * ModularGroup.T, -(ModularGroup.S * ModularGroup.T),
      ModularGroup.T⁻¹ * ModularGroup.S, -(ModularGroup.T⁻¹ * ModularGroup.S)} : Finset SL(2, ℤ)))
    (fun g => (MulAction.mem_stabilizer_iff).trans ModularGroup.stabilizer_ρ)),
    Nat.card_eq_finsetCard]
  decide

lemma natCard_stabilizer_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    Nat.card (MulAction.stabilizer SL(2, ℤ) (γ • τ)) =
      Nat.card (MulAction.stabilizer SL(2, ℤ) τ) :=
  (Nat.card_congr (MulAction.stabilizerEquivStabilizer (rfl : γ • τ = γ • τ)).toEquiv).symm

lemma orbit_trichotomy (τ : ℍ) :
    (∃ γ : SL(2, ℤ), τ = γ • UpperHalfPlane.I) ∨ (∃ γ : SL(2, ℤ), τ = γ • ρ) ∨
      (∀ g : SL(2, ℤ), g • τ = τ → g = 1 ∨ g = -1) := by
  obtain ⟨g₀, hg₀⟩ := ModularGroup.exists_smul_mem_fd τ
  by_cases hI : g₀ • τ = UpperHalfPlane.I
  · exact Or.inl ⟨g₀⁻¹, by rw [← hI, inv_smul_smul]⟩
  by_cases hρ : g₀ • τ = ρ
  · exact Or.inr (Or.inl ⟨g₀⁻¹, by rw [← hρ, inv_smul_smul]⟩)
  by_cases hρ' : g₀ • τ = (1 : ℝ) +ᵥ ρ
  · refine Or.inr (Or.inl ⟨g₀⁻¹ * ModularGroup.T, ?_⟩)
    rw [mul_smul, UpperHalfPlane.modular_T_smul, ← hρ', inv_smul_smul]
  refine Or.inr (Or.inr fun g hg => ?_)
  have h : (g₀ * g * g₀⁻¹) • (g₀ • τ) = g₀ • τ := by
    rw [mul_smul, mul_smul, inv_smul_smul, hg]
  rcases ModularGroup.stabilizer_of_ne hg₀ h hI hρ hρ' with h1 | h1
  · left
    have := congrArg (fun x => g₀⁻¹ * x * g₀) h1
    simpa [mul_assoc] using this
  · right
    have := congrArg (fun x => g₀⁻¹ * x * g₀) h1
    simpa [mul_assoc] using this

lemma natCard_stabilizer_eq_two {τ : ℍ} (h : ∀ g : SL(2, ℤ), g • τ = τ → g = 1 ∨ g = -1) :
    Nat.card (MulAction.stabilizer SL(2, ℤ) τ) = 2 := by
  have hiff : ∀ g : SL(2, ℤ), g ∈ MulAction.stabilizer SL(2, ℤ) τ ↔
      g ∈ ({1, -1} : Finset SL(2, ℤ)) := by
    intro g
    rw [MulAction.mem_stabilizer_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨h g, ?_⟩
    rintro (rfl | rfl)
    · exact one_smul _ _
    · rw [ModularGroup.SL_neg_smul, one_smul]
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun g => g ∈ ({1, -1} : Finset SL(2, ℤ))) hiff), Nat.card_eq_finsetCard]
  decide


theorem rho_eq : AnalyticJBasic.rho = UpperHalfPlane.ρ := by
  apply UpperHalfPlane.ext
  apply Complex.ext <;> norm_num [AnalyticJBasic.rho, UpperHalfPlane.ρ]

theorem E4_rho_zero : E₄ UpperHalfPlane.ρ = 0 := by
  rw [← rho_eq]
  exact AnalyticJBasic.E₄_rho

theorem card_stabilizer_of_E4_eq_zero {τ : ℍ} (h4 : E₄ τ = 0) :
    Nat.card (MulAction.stabilizer SL(2, ℤ) τ) = 6 := by
  obtain ⟨γ, hγ⟩ := (j_eq_iff_exists_smul UpperHalfPlane.ρ τ).mp
    (by simp [j, E4_rho_zero, h4])
  rw [← hγ, natCard_stabilizer_smul, natCard_stabilizer_ρ]

theorem card_stabilizer_of_E6_eq_zero {τ : ℍ} (h6 : E₆ τ = 0) :
    Nat.card (MulAction.stabilizer SL(2, ℤ) τ) = 4 := by
  obtain ⟨γ, hγ⟩ := (j_eq_iff_exists_smul UpperHalfPlane.I τ).mp
    (j_I.trans (j_eq_of_E6_eq_zero h6).symm)
  rw [← hγ, natCard_stabilizer_smul, natCard_stabilizer_I]

theorem card_stabilizer_of_regular {τ : ℍ} (h4 : E₄ τ ≠ 0) (h6 : E₆ τ ≠ 0) :
    Nat.card (MulAction.stabilizer SL(2, ℤ) τ) = 2 := by
  rcases orbit_trichotomy τ with ⟨γ, rfl⟩ | ⟨γ, rfl⟩ | h
  · exact False.elim (h6 ((E₆_smul_eq_zero_iff γ UpperHalfPlane.I).mpr AnalyticJBasic.E₆_I))
  · exact False.elim (h4 ((E₄_smul_eq_zero_iff γ UpperHalfPlane.ρ).mpr E4_rho_zero))
  · exact natCard_stabilizer_eq_two h

/-- The exact local j multiplicity equals the effective full modular stabilizer. -/
theorem jMultiplicity_eq_card_stabilizer_div_two (τ : ℍ) :
    jMultiplicity τ = Nat.card (MulAction.stabilizer SL(2, ℤ) τ) / 2 := by
  unfold jMultiplicity
  split_ifs with h4 h6
  · rw [card_stabilizer_of_E4_eq_zero h4]
  · rw [card_stabilizer_of_E6_eq_zero h6]
  · rw [card_stabilizer_of_regular h4 h6]

/-- The actual local-order formula used in ramification comparison over ℂ(j). -/
theorem meromorphicOrderAt_j_sub_eq_card_stabilizer_div_two (τ : ℍ) :
    meromorphicOrderAt (fun z : ℂ => j (ofComplex z) - j τ) (τ : ℂ) =
      ((Nat.card (MulAction.stabilizer SL(2, ℤ) τ) / 2 : ℕ) : ℤ) := by
  rw [meromorphicOrderAt_j_sub, jMultiplicity_eq_card_stabilizer_div_two]

end IntervalsTuran.OriginalProof.Section2.AnalyticJOrbifoldMultiplicity

