/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPlaceFiniteResidue
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldResidue

/-! # Global residue finiteness for the actual level-N function field

Every place of the literal C(j) field has finite residue field. The finite
extension to the actual Fricke function field preserves this property.
Algebraic closedness is then applied to obtain degree one everywhere.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldGlobalResidue

open AlgebraicCurve LevelNFunctionField FunctionFieldRamification
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldRamification

variable (N : ℕ) [NeZero N]

theorem base_finiteResidue (Q : Place ℂ (BaseField N)) : Module.Finite ℂ Q.ResidueField :=
  SimpleFieldPlace.finite_residueField (jField N) (transcendental_jField N) Q

scoped instance forallBasePlaceFiniteResidue (Q : Place ℂ (BaseField N)) : Q.FiniteResidue :=
  ⟨base_finiteResidue N Q⟩

theorem base_deg (Q : Place ℂ (BaseField N)) : Q.deg = 1 :=
  SimpleFieldPlace.deg_eq_one (jField N) (transcendental_jField N) Q

theorem finiteResidue (P : Place ℂ (FunctionField N)) : Module.Finite ℂ P.ResidueField := by
  let : Module.Finite ℂ (P.restrict (BaseField N)).ResidueField :=
    base_finiteResidue N (P.restrict (BaseField N))
  exact Place.finite_residueField_over_constants (F := BaseField N) P

scoped instance forallActualPlaceFiniteResidue (P : Place ℂ (FunctionField N)) : P.FiniteResidue :=
  ⟨finiteResidue N P⟩

theorem deg_eq_one (P : Place ℂ (FunctionField N)) : P.deg = 1 := by
  let := finiteResidue N P
  exact P.deg_eq_one_of_isAlgClosed (ne_of_gt (show 0 < P.deg from Module.finrank_pos))

theorem inertiaDeg_eq_one (P : Place ℂ (FunctionField N)) : P.inertiaDeg (BaseField N) = 1 := by
  have h := P.deg_restrict_mul_inertiaDeg (F := BaseField N)
  rw [base_deg N, one_mul, deg_eq_one N] at h
  exact h

end IntervalsTuran.OriginalProof.Section2.FunctionFieldGlobalResidue
