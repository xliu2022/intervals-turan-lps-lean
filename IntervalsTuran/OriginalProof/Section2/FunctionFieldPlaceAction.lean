/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRamification
public import IntervalsTuran.OriginalProof.Section2.PlaceRestrictionAction
public import IntervalsTuran.OriginalProof.Section2.LevelNExactDegree

/-!
# Actual level-N place restrictions under the modular action

Every automorphism over the literal subfield C(j) preserves the restriction
and ramification index of every actual place of the canonical Fricke field.
The already constructed Galois action agrees, after restriction of scalars,
with the original inverse-precomposition action of SL(2,Z). These results
provide the same two invariances for that original action, without a finite
fiber, residue-degree, or stabilizer-cardinality assumption.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldPlaceAction

open AlgebraicCurve LevelNFunctionField LevelNFunctionAction FunctionFieldRamification
open scoped MatrixGroups LevelNFunctionField LevelNFunctionAction FunctionFieldRamification

variable (N : ℕ) [NeZero N]

theorem restrict_galoisAut (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (P : Place ℂ (FunctionField N)) :
    (SemilinearAut.ofAlgAut (σ.restrictScalars ℂ) • P).restrict (BaseField N) =
      P.restrict (BaseField N) :=
  Place.restrict_ofAlgAut_smul σ P

theorem ramificationIndex_galoisAut (σ : FunctionField N ≃ₐ[BaseField N] FunctionField N)
    (P : Place ℂ (FunctionField N)) :
    (SemilinearAut.ofAlgAut (σ.restrictScalars ℂ) • P).ramificationIndex (F := BaseField N) =
      P.ramificationIndex (F := BaseField N) :=
  Place.ramificationIndex_ofAlgAut_smul σ P

theorem restrict_fieldActionHom (γ : SL(2, ℤ)) (P : Place ℂ (FunctionField N)) :
    (SemilinearAut.ofAlgAut (fieldActionHom N γ) • P).restrict (BaseField N) =
      P.restrict (BaseField N) := by
  simpa only [LevelNExactDegree.restrictScalars_galoisActionHom] using
    restrict_galoisAut N (LevelNExactDegree.galoisActionHom N γ) P

theorem ramificationIndex_fieldActionHom (γ : SL(2, ℤ)) (P : Place ℂ (FunctionField N)) :
    (SemilinearAut.ofAlgAut (fieldActionHom N γ) • P).ramificationIndex (F := BaseField N) =
      P.ramificationIndex (F := BaseField N) := by
  simpa only [LevelNExactDegree.restrictScalars_galoisActionHom] using
    ramificationIndex_galoisAut N (LevelNExactDegree.galoisActionHom N γ) P

end IntervalsTuran.OriginalProof.Section2.FunctionFieldPlaceAction
