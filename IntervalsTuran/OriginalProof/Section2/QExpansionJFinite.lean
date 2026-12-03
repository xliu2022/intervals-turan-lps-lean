/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionReductionDimension

/-! # The actual j parameter of the original q-expansion field -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open IntervalsTuran.OriginalProof.Section2.QExpDeuring

/-- Every element representing the actual j series is a transcendental
parameter with finite field extension, for every characteristic-zero
coefficient field. -/
theorem ModularCurve.transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
    (L : Type*) [Field L] [Algebra ℚ L]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex]
    (hT : ModularGroup.T ∈ Γ)
    (x : ModularCurve.laurentBaseChange L (ModularCurve.qExpFunctionFieldC ℚ Γ))
    (hx : (x : LaurentSeries L) = ModularCurve.jqModC L) :
    Transcendental L x ∧
      FiniteDimensional (IntermediateField.adjoin L {x})
        (ModularCurve.laurentBaseChange L (ModularCurve.qExpFunctionFieldC ℚ Γ)) := by
  have he : x = jF Γ := Subtype.ext hx
  rw [he]
  exact ⟨transcendental_jF Γ, finite_adjoin_jF L Γ hT⟩

end
