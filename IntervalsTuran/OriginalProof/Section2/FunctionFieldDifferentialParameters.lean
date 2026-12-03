/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldIntegralDifferentials

/-! # Independence of local differential order from the uniformizer

In the actual Fricke field, the differential of every order-one parameter has a
unit coefficient relative to the original chosen differential coordinate. Thus
the original differential order equals the coefficient order in any such
parameter, including the totalized zero case.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialParameters

open AlgebraicCurve LevelNFunctionField FunctionFieldLocalDifferentials
open FunctionFieldIntegralDifferentials FunctionFieldDifferentialCoordinates KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates

variable (N : ℕ) [NeZero N]

theorem differentialCoeff_D_ne_zero_of_ord_one (P : Place ℂ (FunctionField N))
    (π : FunctionField N) (hπ : P.ord π = 1) :
    P.differentialCoeff (D ℂ (FunctionField N) π) ≠ 0 :=
  mt (differentialCoeff_eq_zero_iff N P _).mp (D_ne_zero_of_ord_one N P π hπ)

theorem ordDifferential_D_of_ord_one (P : Place ℂ (FunctionField N))
    (π : FunctionField N) (hπ : P.ord π = 1) :
    P.ordDifferential (D ℂ (FunctionField N) π) = 0 := by
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, P.ord_zero] at hπ
    omega
  have hπmem : π ∈ P.toValuationSubring := P.mem_of_ord_nonneg hπ0 (by omega)
  have ha0 := differentialCoeff_D_ne_zero_of_ord_one N P π hπ
  have ha := ord_differentialCoeff_D_nonneg N P hπmem
  have hρmem : P.uniformizer ∈ P.toValuationSubring :=
    P.mem_of_ord_nonneg P.uniformizer_ne_zero (by rw [P.ord_uniformizer]; omega)
  obtain ⟨b, hb, hDb⟩ := exists_integral_coefficient N P π hπ hρmem
  change P.dCoord = b • D ℂ (FunctionField N) π at hDb
  have hba : b * P.differentialCoeff (D ℂ (FunctionField N) π) = 1 := by
    have h := congrArg P.differentialCoeff hDb
    rw [P.differentialCoeff_dCoord, P.differentialCoeff_smul] at h
    exact h.symm
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hba
    exact zero_ne_one hba
  have hb' := P.ord_nonneg_of_mem hb
  have hs : P.ord b + P.ord (P.differentialCoeff (D ℂ (FunctionField N) π)) = 0 := by
    rw [← P.ord_mul hb0 ha0, hba, P.ord_one]
  change P.ord (P.differentialCoeff (D ℂ (FunctionField N) π)) = 0
  omega

theorem ordDifferential_eq_ord_of_eq_smul_D (P : Place ℂ (FunctionField N))
    (π : FunctionField N) (hπ : P.ord π = 1)
    (ω : Ω[FunctionField N⁄ℂ]) (c : FunctionField N)
    (hω : ω = c • D ℂ (FunctionField N) π) :
    P.ordDifferential ω = P.ord c := by
  rw [hω]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, Place.ordDifferential, P.differentialCoeff_zero]
  · rw [FunctionFieldDifferentialCoordinates.ordDifferential_smul N P hc
        (D_ne_zero_of_ord_one N P π hπ), ordDifferential_D_of_ord_one N P π hπ, add_zero]

theorem parameter_coefficient_orders_eq (P : Place ℂ (FunctionField N))
    (π ρ : FunctionField N) (hπ : P.ord π = 1) (hρ : P.ord ρ = 1)
    (ω : Ω[FunctionField N⁄ℂ]) (c d : FunctionField N)
    (hωπ : ω = c • D ℂ (FunctionField N) π)
    (hωρ : ω = d • D ℂ (FunctionField N) ρ) : P.ord c = P.ord d :=
  (ordDifferential_eq_ord_of_eq_smul_D N P π hπ ω c hωπ).symm.trans
    (ordDifferential_eq_ord_of_eq_smul_D N P ρ hρ ω d hωρ)

end IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialParameters
