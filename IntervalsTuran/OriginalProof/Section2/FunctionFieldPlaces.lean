/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

Authored integration of the actual meromorphic order maps with the normalized
place construction and actual modular actions. Complete provenance:
external-audit/adapter-v0.16/function-field-places/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPointAction
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspAction
public import IntervalsTuran.OriginalProof.Section2.PlaceOfOrderMap
public import IntervalsTuran.OriginalProof.Section2.PlaceAction

/-!
# Actual finite-point and cusp places on the same Fricke function field

At every point of the upper half plane, and every chosen cusp coordinate, the
analytic order defines a genuine discrete place over the complex numbers. The
positive normalization factor is retained explicitly, and the comparison with
normalized place order is used only for nonzero field elements. Point stabilizers
and the actual T action fix the corresponding places.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldPlaces

open UpperHalfPlane
open LevelNFunctionField LevelNFunctionAction
open scoped MatrixGroups LevelNFunctionField LevelNFunctionAction

variable (N : ℕ) [NeZero N]

theorem exists_pointPlace (τ : ℍ) :
    ∃ (P : AlgebraicCurve.Place ℂ (FunctionField N)) (e : ℕ), 0 < e ∧
      (∀ x, x ∈ P.toValuationSubring ↔ 0 ≤ FunctionFieldMeromorphicRealization.ν N τ x) ∧
      ∀ x, x ≠ 0 → FunctionFieldMeromorphicRealization.ν N τ x =
        (((e : ℤ) * P.ord x : ℤ) : WithTop ℤ) :=
  AlgebraicCurve.Place.exists_of_orderMap (FunctionFieldMeromorphicRealization.ν N τ)
    (FunctionFieldMeromorphicRealization.ν_eq_top_iff N τ)
    (FunctionFieldMeromorphicRealization.ν_mul N τ)
    (FunctionFieldMeromorphicRealization.ν_add N τ)
    (FunctionFieldMeromorphicRealization.ν_const N τ)
    ⟨jField N - algebraMap ℂ (FunctionField N) (AnalyticJBasic.j τ),
      FunctionFieldMeromorphicRealization.ν_jField_sub_pos N τ,
      FunctionFieldMeromorphicRealization.ν_jField_sub_ne_top N τ⟩

def pointPlace (τ : ℍ) : AlgebraicCurve.Place ℂ (FunctionField N) :=
  (exists_pointPlace N τ).choose

def pointScale (τ : ℍ) : ℕ := (exists_pointPlace N τ).choose_spec.choose

theorem pointScale_pos (τ : ℍ) : 0 < pointScale N τ :=
  (exists_pointPlace N τ).choose_spec.choose_spec.1

theorem mem_pointPlace_iff (τ : ℍ) (x : FunctionField N) :
    x ∈ (pointPlace N τ).toValuationSubring ↔ 0 ≤ FunctionFieldMeromorphicRealization.ν N τ x :=
  (exists_pointPlace N τ).choose_spec.choose_spec.2.1 x

theorem pointOrder_eq (τ : ℍ) (x : FunctionField N) (hx : x ≠ 0) :
    FunctionFieldMeromorphicRealization.ν N τ x =
      (((pointScale N τ : ℤ) * (pointPlace N τ).ord x : ℤ) : WithTop ℤ) :=
  (exists_pointPlace N τ).choose_spec.choose_spec.2.2 x hx

theorem ord_point_jSub_pos (τ : ℍ) :
    0 < (pointPlace N τ).ord (jField N - algebraMap ℂ (FunctionField N) (AnalyticJBasic.j τ)) := by
  have h := FunctionFieldMeromorphicRealization.ν_jField_sub_pos N τ
  rw [pointOrder_eq N τ _ (FunctionFieldMeromorphicRealization.jField_sub_ne_zero N τ),
    ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
  exact (mul_pos_iff_of_pos_left (Nat.cast_pos.mpr (pointScale_pos N τ))).mp h

theorem pointPlace_fixed (τ : ℍ) (γ : SL(2, ℤ)) (hγ : γ • τ = τ) :
    AlgebraicCurve.SemilinearAut.ofAlgAut (fieldActionHom N γ) • pointPlace N τ = pointPlace N τ :=
  AlgebraicCurve.Place.smul_eq_of_orderMap _ (FunctionFieldMeromorphicRealization.ν N τ)
    (mem_pointPlace_iff N τ) (fieldActionHom N γ)
    (FunctionFieldPointAction.ν_fieldAction_of_fixed N γ τ hγ)

theorem exists_cuspPlace (δ : SL(2, ℤ)) :
    ∃ (P : AlgebraicCurve.Place ℂ (FunctionField N)) (e : ℕ), 0 < e ∧
      (∀ x, x ∈ P.toValuationSubring ↔ 0 ≤ FunctionFieldCuspOrder.ν N δ x) ∧
      ∀ x, x ≠ 0 → FunctionFieldCuspOrder.ν N δ x =
        (((e : ℤ) * P.ord x : ℤ) : WithTop ℤ) :=
  AlgebraicCurve.Place.exists_of_orderMap (FunctionFieldCuspOrder.ν N δ)
    (FunctionFieldCuspOrder.ν_eq_top_iff N δ) (FunctionFieldCuspOrder.ν_mul N δ)
    (FunctionFieldCuspOrder.ν_add N δ) (FunctionFieldCuspOrder.ν_const N δ)
    (FunctionFieldCuspOrder.exists_ν_pos N δ)

def cuspPlace (δ : SL(2, ℤ)) : AlgebraicCurve.Place ℂ (FunctionField N) :=
  (exists_cuspPlace N δ).choose

def cuspScale (δ : SL(2, ℤ)) : ℕ := (exists_cuspPlace N δ).choose_spec.choose

theorem cuspScale_pos (δ : SL(2, ℤ)) : 0 < cuspScale N δ :=
  (exists_cuspPlace N δ).choose_spec.choose_spec.1

theorem mem_cuspPlace_iff (δ : SL(2, ℤ)) (x : FunctionField N) :
    x ∈ (cuspPlace N δ).toValuationSubring ↔ 0 ≤ FunctionFieldCuspOrder.ν N δ x :=
  (exists_cuspPlace N δ).choose_spec.choose_spec.2.1 x

theorem cuspOrder_eq (δ : SL(2, ℤ)) (x : FunctionField N) (hx : x ≠ 0) :
    FunctionFieldCuspOrder.ν N δ x =
      (((cuspScale N δ : ℤ) * (cuspPlace N δ).ord x : ℤ) : WithTop ℤ) :=
  (exists_cuspPlace N δ).choose_spec.choose_spec.2.2 x hx

theorem ord_cusp_j_neg (δ : SL(2, ℤ)) : (cuspPlace N δ).ord (jField N) < 0 := by
  have h := FunctionFieldCuspOrder.ν_jField_neg N δ
  rw [cuspOrder_eq N δ _ (FunctionFieldCuspOrder.jField_ne_zero N),
    ← WithTop.coe_zero, WithTop.coe_lt_coe] at h
  by_contra hnonneg
  exact (not_lt_of_ge (mul_nonneg (Int.natCast_nonneg _) (le_of_not_gt hnonneg))) h

theorem cuspPlace_T_fixed :
    AlgebraicCurve.SemilinearAut.ofAlgAut (fieldActionHom N ModularGroup.T) • cuspPlace N 1 =
      cuspPlace N 1 :=
  AlgebraicCurve.Place.smul_eq_of_orderMap _ (FunctionFieldCuspOrder.ν N 1)
    (mem_cuspPlace_iff N 1) (fieldActionHom N ModularGroup.T)
    (FunctionFieldCuspAction.ν_fieldActionHom_T N)

theorem exists_place_over_zero :
    ∃ P : AlgebraicCurve.Place ℂ (FunctionField N), 0 < P.ord (jField N) ∧
      AlgebraicCurve.SemilinearAut.ofAlgAut
        (fieldActionHom N (ModularGroup.S * ModularGroup.T)) • P = P := by
  refine ⟨pointPlace N AnalyticJBasic.rho, ?_,
    pointPlace_fixed N AnalyticJBasic.rho _ AnalyticJBasic.ST_smul_rho⟩
  simpa only [AnalyticJBasic.j_rho, map_zero, sub_zero] using
    ord_point_jSub_pos N AnalyticJBasic.rho

theorem exists_place_over_1728 :
    ∃ P : AlgebraicCurve.Place ℂ (FunctionField N), 0 < P.ord (jField N - 1728) ∧
      AlgebraicCurve.SemilinearAut.ofAlgAut (fieldActionHom N ModularGroup.S) • P = P := by
  refine ⟨pointPlace N UpperHalfPlane.I, ?_,
    pointPlace_fixed N UpperHalfPlane.I _ AnalyticJBasic.S_smul_I⟩
  simpa only [AnalyticJBasic.j_I, map_ofNat] using ord_point_jSub_pos N UpperHalfPlane.I

theorem exists_place_over_infty :
    ∃ P : AlgebraicCurve.Place ℂ (FunctionField N), P.ord (jField N) < 0 ∧
      AlgebraicCurve.SemilinearAut.ofAlgAut (fieldActionHom N ModularGroup.T) • P = P :=
  ⟨cuspPlace N 1, ord_cusp_j_neg N 1, cuspPlace_T_fixed N⟩

end IntervalsTuran.OriginalProof.Section2.FunctionFieldPlaces
