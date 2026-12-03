/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/jacobian-work/source/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionJacobian
public import IntervalsTuran.OriginalProof.Section2.LaurentBaseChangeFiniteGeneration
public import IntervalsTuran.OriginalProof.Section2.ComplexAlgebraicConstants

/-! # Actual q-expansion field extension from algebraic to complex constants

The coefficientwise embedding uses the original q-expansion function field.
Its target is generated over the complex constants by the arithmetic field.
Finite generation is supplied by the proved modular-form norm argument.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ModularCurve.JacobianBaseChange

local notation "Qb" => AlgebraicClosure ℚ

local notation "FQ" F₀:max => laurentBaseChange (AlgebraicClosure ℚ) F₀

local notation "FC" F₀:max => laurentBaseChange ℂ F₀

def HFG (L : Type*) [Field L] [Algebra ℚ L] (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) : Prop :=
  ∃ x : ↥(laurentBaseChange L F₀), Transcendental L x ∧
    FiniteDimensional ↥(IntermediateField.adjoin L ({x} : Set ↥(laurentBaseChange L F₀))) ↥(laurentBaseChange L F₀)

scoped instance gammaH_finiteIndex (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) : (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)

scoped instance gammaH_inf_finiteIndex (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] :
    (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ)).FiniteIndex := by
  have : NeZero (M * ℓ) := NeZero.mul
  refine Subgroup.finiteIndex_of_le (H := CongruenceSubgroup.Gamma1 (M * ℓ))
    (le_inf ?_ (CongruenceSubgroup.Gamma1_in_Gamma0 _))
  exact (ModularCurve.Gamma1_le_of_dvd (dvd_mul_right M ℓ)).trans (Gamma1_le_GammaH M H)

theorem T_mem_inf (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) :
    ModularGroup.T ∈ CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ) := by
  refine Subgroup.mem_inf.mpr ⟨translation_mem_GammaH M H, ?_⟩
  rw [CongruenceSubgroup.Gamma0_mem]
  simp [ModularGroup.T]

scoped instance fact_hfg_xH (L : Type*) [Field L] [Algebra ℚ L] (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    Fact (HFG L (xHFunctionField M H)) :=
  ⟨ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange L (CohCarrier.GammaH M H)
    (translation_mem_GammaH M H)⟩

scoped instance fact_hfg_xHTop (L : Type*) [Field L] [Algebra ℚ L] (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (ℓ : ℕ) [NeZero ℓ] : Fact (HFG L (xHTopFunctionFieldC ℚ M H (M * ℓ))) :=
  ⟨ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange L
    (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ)) (T_mem_inf M H ℓ)⟩

def sigmaR : Qb →+* ℂ := (complexEmbedding : Qb →ₐ[ℚ] ℂ).toRingHom

theorem sigmaR_comp_algebraMap : sigmaR.comp (algebraMap ℚ Qb) = algebraMap ℚ ℂ :=
  complexEmbedding.comp_algebraMap

theorem coeffMap_sigma_algebraMap (a : Qb) :
    coeffMap sigmaR (algebraMap Qb (LaurentSeries Qb) a) = algebraMap ℂ (LaurentSeries ℂ) (sigmaR a) := by
  rw [algebraMap_laurentSeries_eq_single, algebraMap_laurentSeries_eq_single, coeffMap_single]

theorem coeffMap_sigma_coeffEmb (z : LaurentSeries ℚ) : coeffMap sigmaR (coeffEmb Qb z) = coeffEmb ℂ z := by
  rw [coeffEmb, coeffEmb, coeffMap_coeffMap]
  exact coeffMap_congr sigmaR_comp_algebraMap z


section Field

variable (F₀ : IntermediateField ℚ (LaurentSeries ℚ))

theorem coeffMap_sigma_mem {x : LaurentSeries Qb} (hx : x ∈ FQ F₀) : coeffMap sigmaR x ∈ FC F₀ := by
  rw [mem_laurentBaseChange_iff] at hx
  induction hx using Subfield.closure_induction with
  | mem y hy =>
      rcases hy with ⟨a, rfl⟩ | ⟨z, hz, rfl⟩
      · rw [coeffMap_sigma_algebraMap]
        exact (laurentBaseChange ℂ _).algebraMap_mem _
      · rw [coeffMap_sigma_coeffEmb]
        exact coeffEmb_mem_laurentBaseChange ℂ hz
  | one => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | neg x _ hx => simpa using neg_mem hx
  | inv x _ hx => simpa using inv_mem hx
  | mul x y _ _ hx hy => simpa using mul_mem hx hy

def phi : (FQ F₀) →+* (FC F₀) where
  toFun x := ⟨coeffMap sigmaR (x : LaurentSeries Qb), coeffMap_sigma_mem F₀ x.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)

@[scoped simp] theorem coe_phi (x : FQ F₀) : (phi F₀ x : LaurentSeries ℂ) = coeffMap sigmaR x := rfl

theorem phi_algebraMap (a : Qb) : phi F₀ (algebraMap Qb (FQ F₀) a) = algebraMap ℂ (FC F₀) (sigmaR a) :=
  Subtype.ext (coeffMap_sigma_algebraMap a)

theorem phi_injective : Function.Injective (phi F₀) := (phi F₀).injective

theorem phi_ne_zero {f : FQ F₀} (hf : f ≠ 0) : phi F₀ f ≠ 0 := (map_ne_zero_iff _ (phi_injective F₀)).2 hf

@[reducible] def algQbC : Algebra Qb ℂ := sigmaR.toAlgebra

@[reducible] def algF : Algebra (FQ F₀) (FC F₀) := (phi F₀).toAlgebra

@[reducible] def algQbFC : Algebra Qb (FC F₀) := ((algebraMap ℂ (FC F₀)).comp sigmaR).toAlgebra

attribute [local instance] algQbC algF algQbFC

theorem algebraMap_FQ_FC : algebraMap (FQ F₀) (FC F₀) = phi F₀ := rfl

set_option synthInstance.maxHeartbeats 1600000 in
theorem isScalarTower_Qb_C_FC : IsScalarTower Qb ℂ (FC F₀) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

set_option synthInstance.maxHeartbeats 1600000 in
theorem isScalarTower_Qb_FQ_FC : IsScalarTower Qb (FQ F₀) (FC F₀) :=
  IsScalarTower.of_algebraMap_eq fun a => (phi_algebraMap F₀ a).symm

attribute [local instance] isScalarTower_Qb_C_FC isScalarTower_Qb_FQ_FC

theorem hfgQ [h : Fact (HFG Qb F₀)] : ∃ x : FQ F₀, Transcendental Qb x ∧
    FiniteDimensional (IntermediateField.adjoin Qb ({x} : Set (FQ F₀))) (FQ F₀) := h.out

theorem hfgC [h : Fact (HFG ℂ F₀)] : ∃ x : FC F₀, Transcendental ℂ x ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set (FC F₀))) (FC F₀) := h.out


theorem adjoin_range_phi : IntermediateField.adjoin ℂ (Set.range (phi F₀)) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hle : (FC F₀) ≤ IntermediateField.lift (IntermediateField.adjoin ℂ (Set.range (phi F₀))) := by
    rw [IntermediateField.lift_adjoin]
    change IntermediateField.adjoin ℂ _ ≤ _
    refine IntermediateField.adjoin.mono ℂ _ _ ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨phi F₀ ⟨coeffEmb Qb z, coeffEmb_mem_laurentBaseChange _ hz⟩, ⟨_, rfl⟩, coeffMap_sigma_coeffEmb z⟩
  exact (IntermediateField.mem_lift y).1 (hle y.2)

theorem adjoin_range_algebraMap : IntermediateField.adjoin ℂ (Set.range (algebraMap (FQ F₀) (FC F₀))) = ⊤ :=
  adjoin_range_phi F₀

end Field

end ModularCurve.JacobianBaseChange
