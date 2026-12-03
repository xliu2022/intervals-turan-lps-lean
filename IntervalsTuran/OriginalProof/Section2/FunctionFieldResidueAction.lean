/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialAction
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueCalculus

/-! # Galois equivariance of actual differential residues

The functional obtained by transporting a differential and its place has the
same normalization on local Laurent coefficients. Uniqueness of the original
coefficient residue proves equivariance, without requiring the transported
chosen uniformizer to equal the new place's chosen uniformizer.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueAction

open AlgebraicCurve LevelNFunctionField FunctionFieldRamification
open FunctionFieldDifferentialAction FunctionFieldLocalResidue FunctionFieldResidueCalculus
open KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates FunctionFieldLocalResidue AlgebraicCurve.Place

variable (N : ℕ) [NeZero N]

def residueAfterAction
    (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (P : Place ℂ (FunctionField N)) : FunctionField N →ₗ[ℂ] ℂ :=
  (differentialResidue N ((σ.restrictScalars ℂ) • P)).comp
    ((action N σ).comp
      ((LinearMap.toSpanSingleton (FunctionField N) Ω[FunctionField N⁄ℂ] P.dCoord).restrictScalars ℂ))

theorem residueAfterAction_apply
    (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (P : Place ℂ (FunctionField N)) (f : FunctionField N) :
    residueAfterAction N σ P f =
      differentialResidue N ((σ.restrictScalars ℂ) • P) (action N σ (f • P.dCoord)) := rfl

theorem residueAfterAction_eq
    (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (P : Place ℂ (FunctionField N)) :
    residueAfterAction N σ P = coefficientResidue N P := by
  apply coefficientResidue_unique_of_normalized N P
  · intro f hf
    rw [residueAfterAction_apply]
    apply differentialResidue_of_ord_nonneg
    rw [ordDifferential_action]
    rw [FunctionFieldDifferentialParameters.ordDifferential_eq_ord_of_eq_smul_D N P
      P.uniformizer P.ord_uniformizer (f • P.dCoord) f rfl]
    exact P.ord_nonneg_of_mem hf
  · rw [residueAfterAction_apply]
    change differentialResidue N ((σ.restrictScalars ℂ) • P)
      (action N σ (P.uniformizer⁻¹ • D ℂ (FunctionField N) P.uniformizer)) = 1
    rw [action_smul, action_D, map_inv₀]
    have hσπ : σ P.uniformizer ≠ 0 := by simpa using P.uniformizer_ne_zero
    rw [differentialResidue_log N _ hσπ]
    change (((σ.restrictScalars ℂ) • P).ord ((σ.restrictScalars ℂ) P.uniformizer) : ℂ) = 1
    rw [Place.ord_algAut_smul, P.ord_uniformizer, Int.cast_one]
  · intro n hn
    rw [residueAfterAction_apply]
    change differentialResidue N ((σ.restrictScalars ℂ) • P)
      (action N σ ((P.uniformizer ^ (n + 1))⁻¹ •
        D ℂ (FunctionField N) P.uniformizer)) = 0
    rw [action_smul, action_D, map_inv₀, map_pow]
    exact differentialResidue_higherPole_parameter N _ (σ P.uniformizer) n hn

theorem differentialResidue_action
    (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (P : Place ℂ (FunctionField N)) (ω : Ω[FunctionField N⁄ℂ]) :
    differentialResidue N ((σ.restrictScalars ℂ) • P) (action N σ ω) =
      differentialResidue N P ω := by
  have h := LinearMap.congr_fun (residueAfterAction_eq N σ P) (P.differentialCoeff ω)
  rw [residueAfterAction_apply, P.differentialCoeff_smul_dCoord] at h
  exact h

end IntervalsTuran.OriginalProof.Section2.FunctionFieldResidueAction
