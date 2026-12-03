/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPlaceAction
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialParameters

/-! # Galois action on the native differentials

An automorphism over the literal C(j) acts on a native differential by acting
on its coefficient in the proved dj basis. The universal differential property
proves that this is the genuine action on df. Uniformizer independence then
identifies its local orders at the transported places.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialAction

open AlgebraicCurve LevelNFunctionField FunctionFieldRamification
open FunctionFieldDifferentials KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates AlgebraicCurve.Place

variable (N : ℕ) [NeZero N]

def jDeriv : Derivation ℂ (FunctionField N) (FunctionField N) :=
  (jCoeff N).compDer (D ℂ (FunctionField N))

@[simp]
theorem jDeriv_apply (f : FunctionField N) :
    jDeriv N f = jCoeff N (D ℂ (FunctionField N) f) := rfl

@[simp]
theorem jDeriv_j : jDeriv N (jField N) = 1 := jCoeff_D_j N

theorem derivation_apply_eq (d : Derivation ℂ (FunctionField N) (FunctionField N))
    (f : FunctionField N) : d f = jDeriv N f * d (jField N) := by
  have h := congrArg d.liftKaehlerDifferential
    (jCoeff_smul_D_j N (D ℂ (FunctionField N) f))
  simpa only [map_smul, Derivation.liftKaehlerDifferential_comp_D,
    smul_eq_mul, jDeriv_apply] using h.symm

theorem derivation_eq_jDeriv (d : Derivation ℂ (FunctionField N) (FunctionField N))
    (hd : d (jField N) = 1) : d = jDeriv N := by
  ext f
  rw [derivation_apply_eq N d f, hd, mul_one]

theorem galoisAut_j (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N) :
    σ (jField N) = jField N :=
  σ.commutes (jBase N)

def conjugateJDeriv (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N) :
    Derivation ℂ (FunctionField N) (FunctionField N) where
  toLinearMap := (σ.restrictScalars ℂ).symm.toLinearMap.comp
    ((jDeriv N).toLinearMap.comp (σ.restrictScalars ℂ).toLinearMap)
  map_one_eq_zero' := by simp
  leibniz' f g := by
    simp only [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply,
      AlgEquiv.coe_restrictScalars, AlgEquiv.symm_apply_apply,
      Derivation.coeFn_coe, map_mul, Derivation.leibniz, map_add, smul_eq_mul]
    simp

theorem conjugateJDeriv_eq (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N) :
    conjugateJDeriv N σ = jDeriv N := by
  apply derivation_eq_jDeriv N
  change σ.symm (jDeriv N (σ (jField N))) = 1
  rw [galoisAut_j, jDeriv_j, map_one]

theorem jDeriv_galoisAut (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (f : FunctionField N) : jDeriv N (σ f) = σ (jDeriv N f) := by
  have h := Derivation.congr_fun (conjugateJDeriv_eq N σ) f
  change σ.symm (jDeriv N (σ f)) = jDeriv N f at h
  exact σ.symm_apply_eq.mp h

def action (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N) :
    Ω[FunctionField N⁄ℂ] →ₗ[ℂ] Ω[FunctionField N⁄ℂ] :=
  ((LinearMap.toSpanSingleton (FunctionField N) Ω[FunctionField N⁄ℂ]
      (D ℂ (FunctionField N) (jField N))).restrictScalars ℂ).comp
    ((σ.restrictScalars ℂ).toLinearMap.comp ((jCoeff N).restrictScalars ℂ))

@[simp]
theorem action_apply (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (ω : Ω[FunctionField N⁄ℂ]) :
    action N σ ω = σ (jCoeff N ω) • D ℂ (FunctionField N) (jField N) := rfl

@[simp]
theorem jCoeff_action (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (ω : Ω[FunctionField N⁄ℂ]) : jCoeff N (action N σ ω) = σ (jCoeff N ω) := by
  rw [action_apply, map_smul, jCoeff_D_j, smul_eq_mul, mul_one]

theorem action_smul (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (f : FunctionField N) (ω : Ω[FunctionField N⁄ℂ]) :
    action N σ (f • ω) = σ f • action N σ ω := by
  rw [action_apply, map_smul, smul_eq_mul, map_mul, mul_smul, action_apply]

@[simp]
theorem action_D (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (f : FunctionField N) :
    action N σ (D ℂ (FunctionField N) f) = D ℂ (FunctionField N) (σ f) := by
  rw [action_apply, ← jDeriv_apply, ← jDeriv_galoisAut, jDeriv_apply, jCoeff_smul_D_j]

theorem action_symm_action (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (ω : Ω[FunctionField N⁄ℂ]) : action N σ.symm (action N σ ω) = ω := by
  apply jCoeff_injective N
  simp only [jCoeff_action, AlgEquiv.symm_apply_apply]

def actionEquiv (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N) :
    Ω[FunctionField N⁄ℂ] ≃ₗ[ℂ] Ω[FunctionField N⁄ℂ] := by
  apply LinearEquiv.ofBijective (action N σ)
  constructor
  · exact Function.LeftInverse.injective (action_symm_action N σ)
  · intro ω
    refine ⟨action N σ.symm ω, ?_⟩
    simpa only [AlgEquiv.symm_symm] using action_symm_action N σ.symm ω

theorem ordDifferential_action
    (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (P : Place ℂ (FunctionField N)) (ω : Ω[FunctionField N⁄ℂ]) :
    ((σ.restrictScalars ℂ) • P).ordDifferential (action N σ ω) = P.ordDifferential ω := by
  have hπ : ((σ.restrictScalars ℂ) • P).ord (σ P.uniformizer) = 1 := by
    change ((σ.restrictScalars ℂ) • P).ord ((σ.restrictScalars ℂ) P.uniformizer) = 1
    rw [Place.ord_algAut_smul, P.ord_uniformizer]
  have hrep : action N σ ω = σ (P.differentialCoeff ω) •
      D ℂ (FunctionField N) (σ P.uniformizer) := by
    rw [← action_D, ← action_smul]
    apply congrArg (action N σ)
    exact (P.differentialCoeff_smul_dCoord ω).symm
  rw [FunctionFieldDifferentialParameters.ordDifferential_eq_ord_of_eq_smul_D N
    ((σ.restrictScalars ℂ) • P) (σ P.uniformizer) hπ _ _ hrep]
  exact Place.ord_algAut_smul (σ.restrictScalars ℂ) P (P.differentialCoeff ω)

theorem action_mem_regular_iff
    (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (ω : Ω[FunctionField N⁄ℂ]) :
    action N σ ω ∈ regularDifferentials ℂ (FunctionField N) ↔
      ω ∈ regularDifferentials ℂ (FunctionField N) := by
  rw [FunctionFieldDifferentialCoordinates.mem_regularDifferentials_iff_ord_nonneg,
    FunctionFieldDifferentialCoordinates.mem_regularDifferentials_iff_ord_nonneg]
  constructor
  · intro h P
    rw [← ordDifferential_action N σ P ω]
    exact h _
  · intro h Q
    obtain ⟨P, rfl⟩ := MulAction.surjective (σ.restrictScalars ℂ) Q
    rw [ordDifferential_action]
    exact h P

end IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialAction
