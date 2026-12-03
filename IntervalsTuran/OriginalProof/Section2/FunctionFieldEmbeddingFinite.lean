/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ConstantFieldDerivations
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurvePushforwardNorm

/-! # Finiteness of nonconstant embeddings into function fields

An embedding into an actual one-variable function field is finite as soon as
the source contains a transcendental element. This supplies the finiteness,
integrality, separability, fundamental degree formula, and norm formula for
the embeddings used by the q-expansion Hecke correspondence.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

open scoped IntermediateField

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']

/-- A nonconstant field embedding into a one-variable function field is finite. -/
theorem finiteAlong_of_transcendental (φ : F →ₐ[K] F')
    (hF' : ∃ x : F', Transcendental K x ∧ FiniteDimensional K⟮x⟯ F')
    {t : F} (ht : Transcendental K t) : FiniteAlong K φ := by
  let := algebraAlong φ
  have ht' : Transcendental K (φ t) := by
    intro h
    exact ht ((isAlgebraic_algHom_iff φ φ.injective).mp h)
  let E := IntermediateField.adjoin K ({φ t} : Set F')
  have hE : E ≤ φ.fieldRange := by
    apply IntermediateField.adjoin_le_iff.mpr
    intro x hx
    rcases Set.mem_singleton_iff.mp hx with rfl
    exact ⟨t, rfl⟩
  let ρ : E →ₐ[K] F :=
    φ.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion hE)
  let : Algebra E F := ρ.toRingHom.toAlgebra
  have : IsScalarTower E F F' := IsScalarTower.of_algebraMap_eq fun x => by
    change (x : F') = φ (φ.equivFieldRange.symm (IntermediateField.inclusion hE x))
    have h := φ.equivFieldRange.apply_symm_apply (IntermediateField.inclusion hE x)
    exact (congrArg (fun y : φ.fieldRange => (y : F')) h).symm
  have : FiniteDimensional E F' :=
    HorizDeriv.finiteDimensional_adjoin_of_transcendental hF' ht'
  exact Module.Finite.of_restrictScalars_finite E F F'

/-- Integrality is a consequence of the proved finiteness, with no extra input. -/
theorem integralAlong_of_finiteAlong (φ : F →ₐ[K] F') (hfin : FiniteAlong K φ) :
    φ.toRingHom.IsIntegral := by
  let := algebraAlong φ
  have : Module.Finite F F' := hfin
  intro y
  exact Algebra.IsIntegral.isIntegral (R := F) y

/-- In characteristic zero the same actual embedding is separable. -/
theorem separableAlong_of_finiteAlong [CharZero K] (φ : F →ₐ[K] F')
    (hfin : FiniteAlong K φ) : SeparableAlong K φ := by
  let := algebraAlong φ
  have : Module.Finite F F' := hfin
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  exact Algebra.IsSeparable.of_integral F F'

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
