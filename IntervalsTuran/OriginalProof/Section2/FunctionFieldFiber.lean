/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceFiniteFiber
public import IntervalsTuran.OriginalProof.Section2.PlaceGaloisFiber
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPlaceAction
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldResidue

/-! # Finite fibers and transitivity for the actual level-N function field

Each fiber is the finite set of actual places restricting to a specified place
of the literal C(j) field. Galois transitivity transfers to the original modular
action by its already-proved surjectivity. Residue degrees on the standard
finite and infinite fibers are inherited from the actual residue suppliers.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldFiber

open UpperHalfPlane AlgebraicCurve LevelNFunctionField LevelNFunctionAction FunctionFieldPlaces
open FunctionFieldRamification
open scoped MatrixGroups LevelNFunctionField LevelNFunctionAction LevelNFixedField
open scoped FunctionFieldRamification

variable (N : ℕ) [NeZero N]

scoped instance baseSeparable : Algebra.IsSeparable (BaseField N) (FunctionField N) :=
  (LevelNFixedField.functionFieldIsGalois N).to_isSeparable

def fiber (Q : Place ℂ (BaseField N)) : Finset (Place ℂ (FunctionField N)) :=
  Q.fiberOver (FunctionField N)

@[simp]
theorem mem_fiber (Q : Place ℂ (BaseField N)) {P : Place ℂ (FunctionField N)} :
    P ∈ fiber N Q ↔ P.restrict (BaseField N) = Q :=
  Place.mem_fiberOver (F' := FunctionField N) Q

theorem finite_setOf_restrict_eq (Q : Place ℂ (BaseField N)) :
    {P : Place ℂ (FunctionField N) | P.restrict (BaseField N) = Q}.Finite :=
  Place.finite_setOf_restrict_eq Q

theorem exists_galoisAut_of_restrict_eq (P P' : Place ℂ (FunctionField N))
    (h : P'.restrict (BaseField N) = P.restrict (BaseField N)) :
    ∃ σ : FunctionField N ≃ₐ[BaseField N] FunctionField N,
      SemilinearAut.ofAlgAut (σ.restrictScalars ℂ) • P = P' :=
  Place.exists_algEquiv_smul_eq_of_restrict_eq P P' h

theorem exists_modularAction_of_restrict_eq (P P' : Place ℂ (FunctionField N))
    (h : P'.restrict (BaseField N) = P.restrict (BaseField N)) :
    ∃ γ : SL(2, ℤ), SemilinearAut.ofAlgAut (fieldActionHom N γ) • P = P' := by
  obtain ⟨σ, hσ⟩ := exists_galoisAut_of_restrict_eq N P P' h
  obtain ⟨γ, hγ⟩ := LevelNExactDegree.galoisActionHom_surjective N σ
  refine ⟨γ, ?_⟩
  rw [← hγ, LevelNExactDegree.restrictScalars_galoisActionHom] at hσ
  exact hσ

theorem ramificationIndex_eq_of_restrict_eq (P P' : Place ℂ (FunctionField N))
    (h : P'.restrict (BaseField N) = P.restrict (BaseField N)) :
    P'.ramificationIndex (F := BaseField N) = P.ramificationIndex (F := BaseField N) :=
  Place.ramificationIndex_eq_of_restrict_eq P P' h

theorem pointPlace_mem_fiber (τ : ℍ) :
    pointPlace N τ ∈ fiber N (finiteBasePlace N (AnalyticJBasic.j τ)) :=
  (mem_fiber N _).mpr (pointPlace_restrict N τ)

theorem cuspPlace_mem_fiber (δ : SL(2, ℤ)) :
    cuspPlace N δ ∈ fiber N (inftyBasePlace N) :=
  (mem_fiber N _).mpr (cuspPlace_restrict N δ)

theorem pointPlace_rho_mem_fiber :
    pointPlace N AnalyticJBasic.rho ∈ fiber N (finiteBasePlace N 0) :=
  (mem_fiber N _).mpr (pointPlace_rho_restrict N)

theorem pointPlace_I_mem_fiber :
    pointPlace N UpperHalfPlane.I ∈ fiber N (finiteBasePlace N 1728) :=
  (mem_fiber N _).mpr (pointPlace_I_restrict N)

theorem deg_eq_one_of_mem_finiteFiber (P : Place ℂ (FunctionField N)) (c : ℂ)
    (h : P ∈ fiber N (finiteBasePlace N c)) : P.deg = 1 :=
  FunctionFieldResidue.deg_eq_one_of_restrict_finite N P c ((mem_fiber N _).mp h)

theorem inertiaDeg_eq_one_of_mem_finiteFiber (P : Place ℂ (FunctionField N)) (c : ℂ)
    (h : P ∈ fiber N (finiteBasePlace N c)) : P.inertiaDeg (BaseField N) = 1 :=
  FunctionFieldResidue.inertiaDeg_eq_one_of_restrict_finite N P c ((mem_fiber N _).mp h)

theorem deg_eq_one_of_mem_inftyFiber (P : Place ℂ (FunctionField N))
    (h : P ∈ fiber N (inftyBasePlace N)) : P.deg = 1 :=
  FunctionFieldResidue.deg_eq_one_of_restrict_infty N P ((mem_fiber N _).mp h)

theorem inertiaDeg_eq_one_of_mem_inftyFiber (P : Place ℂ (FunctionField N))
    (h : P ∈ fiber N (inftyBasePlace N)) : P.inertiaDeg (BaseField N) = 1 :=
  FunctionFieldResidue.inertiaDeg_eq_one_of_restrict_infty N P ((mem_fiber N _).mp h)

end IntervalsTuran.OriginalProof.Section2.FunctionFieldFiber
