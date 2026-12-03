/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/jacobian-work/source/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.JacobianConstantExtension
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFiniteExtension

/-! # Curve structures on the original Jacobian function fields

Finite generation has already been proved for the actual q-expansion fields.
This module supplies their native principal divisors, finite residue fields,
and rank-one Kähler differentials, over both algebraic and complex constants.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ModularCurve.JacobianBaseChange
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

local notation "Qb" => AlgebraicClosure ℚ
local notation "FQ" F₀:max => laurentBaseChange Qb F₀
local notation "FC" F₀:max => laurentBaseChange ℂ F₀

variable (F₀ : IntermediateField ℚ (LaurentSeries ℚ))

theorem isCurveOverQ [Fact (HFG Qb F₀)] : IsCurveOver Qb (FQ F₀) :=
  isCurveOver_of_isAlgClosed_of_exists_transcendental (hfgQ F₀)

theorem isCurveOverC [Fact (HFG ℂ F₀)] : IsCurveOver ℂ (FC F₀) :=
  isCurveOver_of_isAlgClosed_of_exists_transcendental (hfgC F₀)

/-- No finite-generation or curve-structure input remains for the original
arithmetic Jacobian field at a nonzero level. -/
theorem xHFunctionFieldBar_isCurveOver (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    IsCurveOver Qb (xHFunctionFieldBar M H) :=
  isCurveOverQ (xHFunctionField M H)

/-- The genuine complex constant extension of the same rational field. -/
theorem complex_xHFunctionField_isCurveOver (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) :
    IsCurveOver ℂ (FC (xHFunctionField M H)) :=
  isCurveOverC (xHFunctionField M H)

theorem xHTopFunctionFieldBar_isCurveOver (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] :
    IsCurveOver Qb (FQ (xHTopFunctionFieldC ℚ M H (M * ℓ))) :=
  isCurveOverQ (xHTopFunctionFieldC ℚ M H (M * ℓ))

theorem complex_xHTopFunctionField_isCurveOver (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ] :
    IsCurveOver ℂ (FC (xHTopFunctionFieldC ℚ M H (M * ℓ))) :=
  isCurveOverC (xHTopFunctionFieldC ℚ M H (M * ℓ))

end ModularCurve.JacobianBaseChange
