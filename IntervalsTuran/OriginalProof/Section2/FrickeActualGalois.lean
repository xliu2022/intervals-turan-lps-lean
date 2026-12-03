/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeLevelNInterface

/-! # The actual Fricke field action and its exact fixed field -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open UpperHalfPlane
open scoped MatrixGroups
open IntervalsTuran.OriginalProof.Section2
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField
namespace ModularCurve.LevelN.ActualGalois
variable (N : ℕ) [NeZero N]
abbrev K := LevelNFunctionField.FunctionField N
abbrev sigma := LevelNFunctionAction.fieldActionHom N

theorem comp_mem (γ : SL(2, ℤ)) (F : ℍ → ℂ) (hF : F ∈ ring N) :
    (fun τ : ℍ => F (γ • τ)) ∈ ring N :=
  FunctionFieldCuspOrder.precomp_mem N γ hF

theorem sigma_algebraMap (γ : SL(2, ℤ)) (F : ℍ → ℂ) (hF : F ∈ ring N) :
    sigma N γ (algebraMap (ring N) (K N) ⟨F, hF⟩) =
      algebraMap (ring N) (K N) ⟨fun τ : ℍ => F (γ⁻¹ • τ), comp_mem N γ⁻¹ F hF⟩ :=
  LevelNFunctionAction.fieldActionHom_algebraMap N γ ⟨F, hF⟩

theorem ker_sigma : (sigma N).ker =
    CongruenceSubgroup.Gamma N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) :=
  LevelNExactDegree.ker_fieldActionHom_eq_Gpm N

theorem fixedField_sigma : IntermediateField.fixedField (sigma N).range =
    IntermediateField.adjoin ℂ ({algebraMap (ring N) (K N) (jGen N)} : Set (K N)) := by
  change IntermediateField.fixedField (sigma N).range =
    IntermediateField.adjoin ℂ ({LevelNFunctionField.jField N} : Set (K N))
  ext x
  rw [IntermediateField.mem_fixedField_iff, LevelNFixedField.mem_adjoin_jField_iff]
  constructor
  · intro hx γ; exact hx _ ⟨γ, rfl⟩
  · intro hx f hf; obtain ⟨γ, rfl⟩ := hf; exact hx γ

theorem transcendental_j : Transcendental ℂ (algebraMap (ring N) (K N) (jGen N)) :=
  LevelNFunctionField.transcendental_jField N

theorem finiteDimensional : FiniteDimensional
    (IntermediateField.adjoin ℂ ({algebraMap (ring N) (K N) (jGen N)} : Set (K N))) (K N) :=
  LevelNFixedField.functionFieldFiniteDimensional N

theorem finrank_eq : Module.finrank
    (IntermediateField.adjoin ℂ ({algebraMap (ring N) (K N) (jGen N)} : Set (K N))) (K N) =
      (CongruenceSubgroup.Gamma N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))).index :=
  LevelNExactDegree.finrank_adjoin_jField_eq_Gpm_index N

theorem isGalois : IsGalois
    (IntermediateField.adjoin ℂ ({algebraMap (ring N) (K N) (jGen N)} : Set (K N))) (K N) :=
  LevelNFixedField.functionFieldIsGalois N
end ModularCurve.LevelN.ActualGalois
