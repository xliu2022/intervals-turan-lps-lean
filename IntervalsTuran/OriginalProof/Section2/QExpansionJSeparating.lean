/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionCuspPlace
public import IntervalsTuran.OriginalProof.Section2.QExpansionResidualCurve
public import IntervalsTuran.OriginalProof.Section2.PlaceSeparatingParameter
public import IntervalsTuran.OriginalProof.Section2.SimpleFieldLinearDivisor

/-! # The actual residual j-series is a separating parameter

The original q-expansion place has j-pole of order one. Its inverse is therefore
a genuine local parameter and cannot be a p-th power in positive characteristic.
The perfect-field separation theorem proves the required separable extension.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped IntermediateField MatrixGroups
namespace ModularCurve.QExpansionCuspPlace
variable (K : Type*) [Field K] (Γ : Subgroup SL(2, ℤ))

theorem ord_jElement : (cuspPlace K Γ).ord (jElement K Γ) = -1 := by
  have h := orderMap_eq_ord K Γ (jElement K Γ) (jElement_ne_zero K Γ)
  rw [orderMap_jElement] at h
  exact (WithTop.coe_injective h).symm

theorem transcendental_jElement : Transcendental K (jElement K Γ) :=
  (cuspPlace K Γ).transcendental_of_ord_ne_zero (by rw [ord_jElement]; norm_num)

theorem finiteDimensional_and_isSeparable_jElement [PerfectField K]
    (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional K⟮x⟯ (qExpFunctionFieldC K Γ)) :
    FiniteDimensional K⟮jElement K Γ⟯ (qExpFunctionFieldC K Γ) ∧
      Algebra.IsSeparable K⟮jElement K Γ⟯ (qExpFunctionFieldC K Γ) := by
  obtain ⟨x, hx, hfin⟩ := hfg
  haveI := hfin
  refine ⟨SeparatingTranscendentalOfPerfectField.finiteDimensional_adjoin_of_transcendental
    hx hfin (transcendental_jElement K Γ), ?_⟩
  have hsep := (cuspPlace K Γ).isSeparable_adjoin_of_ord_eq_one_of_finiteDimensional hx
    (t := (jElement K Γ)⁻¹) (by rw [Place.ord_inv, ord_jElement]; norm_num)
  rwa [SimpleFieldPlace.adjoin_inv_eq] at hsep

end ModularCurve.QExpansionCuspPlace

namespace ModularCurve.ResidualCurve
variable {L : Type*} [Field L] [Algebra ℚ L] [IsAlgClosed L]
  (A : ValuationSubring L) (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

theorem finiteDimensional_and_isSeparable_j (hT : ModularGroup.T ∈ Γ)
    (j : qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)
    (hj : (j : LaurentSeries (IsLocalRing.ResidueField A)) = jqModC (IsLocalRing.ResidueField A)) :
    FiniteDimensional (IsLocalRing.ResidueField A)⟮j⟯
        (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) ∧
      Algebra.IsSeparable (IsLocalRing.ResidueField A)⟮j⟯
        (qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) := by
  letI : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  have heq : j = QExpansionCuspPlace.jElement (IsLocalRing.ResidueField A) Γ := Subtype.ext hj
  rw [heq]
  exact QExpansionCuspPlace.finiteDimensional_and_isSeparable_jElement _ Γ
    (finite_transcendental A Γ hT)

end ModularCurve.ResidualCurve
