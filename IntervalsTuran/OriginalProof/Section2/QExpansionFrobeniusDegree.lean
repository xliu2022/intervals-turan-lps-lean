/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionPerfectFrobenius
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFrobeniusDegree
public import IntervalsTuran.OriginalProof.Section2.PerfectConstantCurve

/-! # Curve and degree inputs for the actual q-expansion Frobenius

These theorems use the original q-expansion field and its actual q-to-q^p
endomorphism. Finite transcendental generation supplies the curve structure,
finite relative Frobenius, and its exact degree p over all perfect constants.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

namespace ModularCurve.QExpWeilTorsion

open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable (K : Type*) [Field K] [PerfectField K] (Γ : Subgroup SL(2, ℤ))

theorem qExpFunctionField_isCurveOver
    (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
        (qExpFunctionFieldC K Γ)) :
    IsCurveOver K (qExpFunctionFieldC K Γ) :=
  isCurveOver_of_perfectField_of_exists_transcendental hfg

variable (p : ℕ) [Fact p.Prime] [CharP K p]

theorem finrankAlong_qExpFrobeniusModL
    (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
        (qExpFunctionFieldC K Γ)) :
    finrankAlong K (qExpFrobeniusModL K Γ p) = p := by
  obtain ⟨x, hx, hfin⟩ := hfg
  have := hfin
  have : CharP (qExpFunctionFieldC K Γ) p :=
    charP_of_injective_algebraMap (algebraMap K (qExpFunctionFieldC K Γ)).injective p
  exact (isFrobeniusEndo_qExpFrobeniusModL K Γ p).finrankAlong_eq_prime hx

theorem finiteAlong_qExpFrobeniusModL
    (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
        (qExpFunctionFieldC K Γ)) :
    FiniteAlong K (qExpFrobeniusModL K Γ p) := by
  apply finiteAlong_of_finrankAlong_pos
  rw [finrankAlong_qExpFrobeniusModL K Γ p hfg]
  exact (Fact.out : p.Prime).pos

end ModularCurve.QExpWeilTorsion
