/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeSeparation
public import IntervalsTuran.OriginalProof.Section2.LevelNFixedField
public import IntervalsTuran.OriginalProof.Section2.FixedFieldLift
public import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# The exact degree and Galois action of the actual Fricke field

Analytic Fricke separation identifies the genuine modular action kernel with
the existing signed principal congruence subgroup. Hence the actual finite
Galois extension of C(j) has degree equal to that subgroup's index.

The same action is lifted to automorphisms over the actual C(j). It is
surjective, and its kernel and power relations are explicitly identified.
No function-field degree, genus or cusp-form dimension hypothesis is used.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LevelNExactDegree

open UpperHalfPlane
open scoped MatrixGroups IntermediateField
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField
open LevelNFunctionRing LevelNFunctionField LevelNFunctionAction LevelNFixedField
open FrickeIndexAction

theorem levelFixer_eq_Gpm (N : ℕ) [NeZero N] :
    levelFixer N = PrincipalCuspWidth.Gpm N := by
  apply le_antisymm
  · intro γ hγ
    apply (mem_Gpm_iff_vecMulSL N γ).mpr
    intro a ha
    apply FrickeSeparation.fricke_eq_imp ha (vecMulSL_ne_zero ha γ)
    funext τ
    rw [← FrickeModularity.fricke_slash]
    exact ((mem_levelFixer_iff_fricke γ).mp hγ ⟨a, ha⟩ τ).symm
  · exact Gpm_le_levelFixer N

theorem ker_fieldActionHom_eq_Gpm (N : ℕ) [NeZero N] :
    (fieldActionHom N).ker = PrincipalCuspWidth.Gpm N := by
  rw [ker_fieldActionHom, levelFixer_eq_Gpm]

theorem fieldActionHom_eq_one_iff {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) :
    fieldActionHom N γ = 1 ↔ γ ∈ PrincipalCuspWidth.Gpm N := by
  rw [← ker_fieldActionHom_eq_Gpm, MonoidHom.mem_ker]

theorem card_LevelGrp_eq_Gpm_index (N : ℕ) [NeZero N] :
    Fintype.card (LevelGrp N) = (PrincipalCuspWidth.Gpm N).index := by
  rw [card_LevelGrp, levelFixer_eq_Gpm]

theorem finrank_adjoin_jField_eq_Gpm_index (N : ℕ) [NeZero N] :
    Module.finrank (IntermediateField.adjoin ℂ {jField N}) (FunctionField N) =
      (PrincipalCuspWidth.Gpm N).index := by
  rw [finrank_adjoin_jField, levelFixer_eq_Gpm]

theorem finrank_adjoin_jField_eq_cusp_count (N : ℕ) [NeZero N] :
    Module.finrank (IntermediateField.adjoin ℂ {jField N}) (FunctionField N) =
      N * Nat.card (CuspWidth.Cusp (PrincipalCuspWidth.Gpm N)) := by
  rw [finrank_adjoin_jField_eq_Gpm_index, PrincipalCuspWidth.index_Gpm_eq]

def galoisActionHom (N : ℕ) [NeZero N] :
    SL(2, ℤ) →* (FunctionField N ≃ₐ[IntermediateField.adjoin ℂ {jField N}] FunctionField N) :=
  FixedFieldLift.liftHom (IntermediateField.adjoin ℂ {jField N}) (fieldActionHom N)
    (fun γ x hx ↦ (mem_adjoin_jField_iff N x).mp hx γ)

theorem galoisActionHom_apply (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) (x : FunctionField N) :
    galoisActionHom N γ x = fieldActionHom N γ x := rfl

theorem restrictScalars_galoisActionHom (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    (galoisActionHom N γ).restrictScalars ℂ = fieldActionHom N γ :=
  FixedFieldLift.restrictScalars_liftHom _ _ _ γ

theorem galoisActionHom_pow_eq_one_iff (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) (n : ℕ) :
    galoisActionHom N γ ^ n = 1 ↔ γ ^ n ∈ PrincipalCuspWidth.Gpm N := by
  rw [galoisActionHom, FixedFieldLift.liftHom_pow_eq_one_iff, ker_fieldActionHom_eq_Gpm]

theorem ker_galoisActionHom (N : ℕ) [NeZero N] :
    (galoisActionHom N).ker = PrincipalCuspWidth.Gpm N := by
  ext γ
  simpa only [MonoidHom.mem_ker, pow_one] using galoisActionHom_pow_eq_one_iff N γ 1

theorem galoisActionHom_surjective (N : ℕ) [NeZero N] :
    Function.Surjective (galoisActionHom N) := by
  apply MonoidHom.range_eq_top.mp
  apply Subgroup.eq_top_of_card_eq
  rw [← Subgroup.index_ker, ker_galoisActionHom,
    IsGalois.card_aut_eq_finrank, finrank_adjoin_jField_eq_Gpm_index]

def galoisGroupEquiv (N : ℕ) [NeZero N] :
    LevelGrp N ≃* (FunctionField N ≃ₐ[IntermediateField.adjoin ℂ {jField N}] FunctionField N) :=
  (QuotientGroup.quotientMulEquivOfEq
    (show levelFixer N = (galoisActionHom N).ker by
      rw [levelFixer_eq_Gpm, ker_galoisActionHom])).trans
    (QuotientGroup.quotientKerEquivOfSurjective (galoisActionHom N)
      (galoisActionHom_surjective N))

theorem galoisGroupEquiv_mk (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    galoisGroupEquiv N (QuotientGroup.mk γ) = galoisActionHom N γ := rfl

theorem galoisActionHom_T_pow_eq_one_iff (N : ℕ) [NeZero N] (n : ℕ) :
    galoisActionHom N ModularGroup.T ^ n = 1 ↔ N ∣ n := by
  rw [galoisActionHom_pow_eq_one_iff]
  simpa only [zpow_natCast, Int.natCast_dvd_natCast] using
    PrincipalCuspWidth.T_zpow_mem_Gpm_iff N (n : ℤ)

theorem orderOf_galoisActionHom_T (N : ℕ) [NeZero N] :
    orderOf (galoisActionHom N ModularGroup.T) = N := by
  apply Nat.dvd_antisymm
  · exact orderOf_dvd_of_pow_eq_one ((galoisActionHom_T_pow_eq_one_iff N N).mpr (dvd_refl _))
  · exact (galoisActionHom_T_pow_eq_one_iff N _).mp (pow_orderOf_eq_one _)

end IntervalsTuran.OriginalProof.Section2.LevelNExactDegree
