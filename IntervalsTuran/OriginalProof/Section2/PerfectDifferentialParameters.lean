/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Generalizes the verified FunctionFieldDifferentialParameters proof to every
finite transcendental extension of perfect constants, in all characteristics.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PerfectLocalDifferentials

/-! # Native differential orders in any local parameter

The two integral derivative coefficients relating an arbitrary uniformizer to
the chosen native uniformizer multiply to one. Both coefficients therefore
have order zero. No characteristic-zero hypothesis is needed.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.PerfectDifferentialParameters

open IntermediateField KaehlerDifferential PerfectLocalDifferentials

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
variable {x : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]

include hx

theorem differentialCoeff_D_ne_zero_of_ord_one (P : Place K F)
    (π : F) (hπ : P.ord π = 1) : P.differentialCoeff (D K F π) ≠ 0 := by
  haveI : P.DCoordGenerates := dCoordGenerates hx P
  intro h
  have he := P.differentialCoeff_smul_dCoord (D K F π)
  rw [h, zero_smul] at he
  exact D_ne_zero_of_ord_one hx P π hπ he.symm

theorem ordDifferential_D_of_ord_one (P : Place K F)
    (π : F) (hπ : P.ord π = 1) : P.ordDifferential (D K F π) = 0 := by
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  haveI : P.DCoordGenerates := dCoordGenerates hx P
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, P.ord_zero] at hπ
    omega
  have hπmem : π ∈ P.toValuationSubring := P.mem_of_ord_nonneg hπ0 (by omega)
  have ha0 := differentialCoeff_D_ne_zero_of_ord_one hx P π hπ
  have ha := P.ord_nonneg_of_mem (differentialCoeff_D_mem hx P hπmem)
  have hρmem : P.uniformizer ∈ P.toValuationSubring :=
    P.mem_of_ord_nonneg P.uniformizer_ne_zero (by rw [P.ord_uniformizer]; omega)
  obtain ⟨b, hb, hDb⟩ := exists_integral_coefficient hx P π hπ hρmem
  change P.dCoord = b • D K F π at hDb
  have hba : b * P.differentialCoeff (D K F π) = 1 := by
    have h := congrArg P.differentialCoeff hDb
    rw [P.differentialCoeff_dCoord, P.differentialCoeff_smul] at h
    exact h.symm
  have hb0 : b ≠ 0 := by
    intro h
    rw [h, zero_mul] at hba
    exact zero_ne_one hba
  have hb' := P.ord_nonneg_of_mem hb
  have hs : P.ord b + P.ord (P.differentialCoeff (D K F π)) = 0 := by
    rw [← P.ord_mul hb0 ha0, hba, P.ord_one]
  change P.ord (P.differentialCoeff (D K F π)) = 0
  omega

theorem ordDifferential_eq_ord_of_eq_smul_D (P : Place K F)
    (π : F) (hπ : P.ord π = 1) (ω : Ω[F⁄K]) (c : F)
    (hω : ω = c • D K F π) : P.ordDifferential ω = P.ord c := by
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  haveI : P.DCoordGenerates := dCoordGenerates hx P
  rw [hω]
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, Place.ordDifferential, P.differentialCoeff_zero]
  · rw [P.ordDifferential_smul hc
        (differentialCoeff_D_ne_zero_of_ord_one hx P π hπ),
      ordDifferential_D_of_ord_one hx P π hπ, add_zero]

theorem parameter_coefficient_orders_eq (P : Place K F)
    (π ρ : F) (hπ : P.ord π = 1) (hρ : P.ord ρ = 1)
    (ω : Ω[F⁄K]) (c d : F)
    (hωπ : ω = c • D K F π) (hωρ : ω = d • D K F ρ) : P.ord c = P.ord d :=
  (ordDifferential_eq_ord_of_eq_smul_D hx P π hπ ω c hωπ).symm.trans
    (ordDifferential_eq_ord_of_eq_smul_D hx P ρ hρ ω d hωρ)

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.PerfectDifferentialParameters

#print axioms IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.PerfectDifferentialParameters.ordDifferential_D_of_ord_one
