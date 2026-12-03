/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDifferentialCoordinates
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldLocalDifferentials
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCurve

/-! # Actual differential coordinates and regularity criteria

At every original place of the actual Fricke field, the original chosen
coordinate differential spans the native Kähler module over that field.
The original regular-differential submodule is characterized by membership of
its unique coefficients in the original valuation rings, equivalently by
nonnegative coefficient orders at every place.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialCoordinates

open AlgebraicCurve LevelNFunctionField FunctionFieldLocalDifferentials KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve

variable (N : ℕ) [NeZero N]

scoped instance dCoordGenerates (P : Place ℂ (FunctionField N)) : P.DCoordGenerates := by
  obtain ⟨π, hπ, hd⟩ := P.exists_ord_eq_one_and_dCoord_eq
  refine ⟨?_⟩
  rw [hd]
  have hspan := (localBasis N P π hπ).span_eq
  rw [Set.range_unique] at hspan
  change Submodule.span (FunctionField N) {localBasis N P π hπ ()} = ⊤ at hspan
  rwa [localBasis_apply] at hspan

theorem dCoord_ne_zero (P : Place ℂ (FunctionField N)) : P.dCoord ≠ 0 :=
  Place.dCoord_ne_zero P

theorem differentialCoeff_eq_zero_iff (P : Place ℂ (FunctionField N))
    (ω : Ω[FunctionField N⁄ℂ]) : P.differentialCoeff ω = 0 ↔ ω = 0 := by
  constructor
  · intro h
    have hrep := P.differentialCoeff_smul_dCoord ω
    rw [h, zero_smul] at hrep
    exact hrep.symm
  · rintro rfl
    exact P.differentialCoeff_zero

theorem ordDifferential_smul (P : Place ℂ (FunctionField N))
    {c : FunctionField N} (hc : c ≠ 0) {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    P.ordDifferential (c • ω) = P.ord c + P.ordDifferential ω :=
  P.ordDifferential_smul hc (mt (differentialCoeff_eq_zero_iff N P ω).mp hω)

theorem mem_regularDifferentials_iff_coeff_mem (ω : Ω[FunctionField N⁄ℂ]) :
    ω ∈ regularDifferentials ℂ (FunctionField N) ↔
      ∀ P : Place ℂ (FunctionField N), P.differentialCoeff ω ∈ P.toValuationSubring := by
  rw [mem_regularDifferentials_iff]
  constructor
  · intro h P
    obtain ⟨f, hf, hω⟩ := h P
    rw [P.differentialCoeff_unique hω]
    exact hf
  · intro h P
    exact ⟨P.differentialCoeff ω, h P, (P.differentialCoeff_smul_dCoord ω).symm⟩

theorem mem_regularDifferentials_iff_ord_nonneg (ω : Ω[FunctionField N⁄ℂ]) :
    ω ∈ regularDifferentials ℂ (FunctionField N) ↔
      ∀ P : Place ℂ (FunctionField N), 0 ≤ P.ordDifferential ω := by
  rw [mem_regularDifferentials_iff_coeff_mem]
  apply forall_congr'
  intro P
  unfold Place.ordDifferential
  by_cases h : P.differentialCoeff ω = 0
  · rw [h, P.ord_zero]
    exact iff_of_true P.toValuationSubring.zero_mem (le_refl 0)
  · exact P.mem_iff_ord_nonneg h

end IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialCoordinates
