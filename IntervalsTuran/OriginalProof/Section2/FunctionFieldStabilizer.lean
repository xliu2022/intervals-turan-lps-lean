/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldFiberCounting
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.OrderOfElement

/-! # Actual Galois stabilizers and ramification

The action is the original semilinear action composed with restriction of
scalars. Its orbit equals the actual finite fiber. Orbit-stabilizer and the
proved fiber-degree formula then identify stabilizer order with ramification.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldStabilizer

open AlgebraicCurve LevelNFunctionField LevelNFunctionAction FunctionFieldRamification
open FunctionFieldFiber
open scoped MatrixGroups LevelNFunctionField LevelNFunctionAction LevelNFixedField
open scoped FunctionFieldRamification FunctionFieldFiber

variable (N : ℕ) [NeZero N]

scoped instance galoisPlaceAction :
    MulAction (FunctionField N ≃ₐ[BaseField N] FunctionField N) (Place ℂ (FunctionField N)) :=
  MulAction.compHom (M := SemilinearAut ℂ (FunctionField N)) (Place ℂ (FunctionField N))
    ((SemilinearAut.ofAlgAut (K := ℂ) (F := FunctionField N)).comp
      (AlgEquiv.restrictScalarsHom ℂ (S := BaseField N) (A := FunctionField N)))

theorem galois_smul_eq (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (P : Place ℂ (FunctionField N)) :
    σ • P = SemilinearAut.ofAlgAut (σ.restrictScalars ℂ) • P := rfl

def stabilizer (P : Place ℂ (FunctionField N)) :
    Subgroup (FunctionField N ≃ₐ[BaseField N] FunctionField N) :=
  MulAction.stabilizer (FunctionField N ≃ₐ[BaseField N] FunctionField N) P

@[simp]
theorem mem_stabilizer_iff (P : Place ℂ (FunctionField N))
    (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N) :
    σ ∈ stabilizer N P ↔ σ • P = P := MulAction.mem_stabilizer_iff

theorem orbit_eq_fiber (P : Place ℂ (FunctionField N)) :
    MulAction.orbit (FunctionField N ≃ₐ[BaseField N] FunctionField N) P =
      (fiber N (P.restrict (BaseField N)) : Set (Place ℂ (FunctionField N))) := by
  ext P'
  simp only [MulAction.mem_orbit_iff, Finset.mem_coe, mem_fiber]
  constructor
  · rintro ⟨σ, rfl⟩
    exact FunctionFieldPlaceAction.restrict_galoisAut N σ P
  · intro h
    obtain ⟨σ, hσ⟩ := exists_galoisAut_of_restrict_eq N P P' h
    exact ⟨σ, hσ⟩

theorem card_orbit_eq_fiber (P : Place ℂ (FunctionField N)) :
    Nat.card (MulAction.orbit (FunctionField N ≃ₐ[BaseField N] FunctionField N) P) =
      (fiber N (P.restrict (BaseField N))).card := by
  rw [orbit_eq_fiber]
  exact Nat.card_eq_finsetCard _

theorem card_fiber_mul_card_stabilizer (P : Place ℂ (FunctionField N)) :
    (fiber N (P.restrict (BaseField N))).card * Nat.card (stabilizer N P) =
      (PrincipalCuspWidth.Gpm N).index := by
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup
    (FunctionField N ≃ₐ[BaseField N] FunctionField N) P)
  rw [Nat.card_prod, card_orbit_eq_fiber, IsGalois.card_aut_eq_finrank,
    LevelNExactDegree.finrank_adjoin_jField_eq_Gpm_index] at h
  exact h

theorem card_stabilizer_eq_ramificationIndex (P : Place ℂ (FunctionField N)) :
    Nat.card (stabilizer N P) = P.ramificationIndex (F := BaseField N) := by
  have hne : (fiber N (P.restrict (BaseField N))).card ≠ 0 :=
    Finset.card_ne_zero.mpr (FunctionFieldFiberCounting.fiber_restrict_nonempty N P)
  exact mul_left_cancel₀ hne ((card_fiber_mul_card_stabilizer N P).trans
    (FunctionFieldFiberCounting.card_fiber_mul_ramificationIndex N P).symm)

theorem orderOf_dvd_ramificationIndex (P : Place ℂ (FunctionField N))
    (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N) (h : σ ∈ stabilizer N P) :
    orderOf σ ∣ P.ramificationIndex (F := BaseField N) := by
  have hdvd := (stabilizer N P).orderOf_dvd_natCard h
  rwa [card_stabilizer_eq_ramificationIndex] at hdvd

theorem galoisActionHom_mem_stabilizer (P : Place ℂ (FunctionField N)) (γ : SL(2, ℤ))
    (h : SemilinearAut.ofAlgAut (fieldActionHom N γ) • P = P) :
    LevelNExactDegree.galoisActionHom N γ ∈ stabilizer N P := by
  rw [mem_stabilizer_iff, galois_smul_eq, LevelNExactDegree.restrictScalars_galoisActionHom]
  exact h

end IntervalsTuran.OriginalProof.Section2.FunctionFieldStabilizer
