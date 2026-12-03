/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDifferentialCoordinates
public import Mathlib.RingTheory.Derivation.Basic

/-! # Linear local coefficients and the corresponding derivation

The original coefficient with respect to the original chosen coordinate is
linear over the function field. Postcomposition of the native universal
derivation gives a derivation with values in that same field. All coordinates
and scalars are unchanged; this module makes no valuation-ring integrality claim.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open KaehlerDifferential

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (P : Place K F) [P.DCoordGenerates] [Nontrivial Ω[F⁄K]]

def differentialCoeffLinearMap : Ω[F⁄K] →ₗ[F] F where
  toFun := P.differentialCoeff
  map_add' ω η := P.differentialCoeff_unique (by
    rw [add_smul, P.differentialCoeff_smul_dCoord, P.differentialCoeff_smul_dCoord])
  map_smul' c ω := P.differentialCoeff_smul c ω

@[simp]
theorem differentialCoeffLinearMap_apply (ω : Ω[F⁄K]) :
    P.differentialCoeffLinearMap ω = P.differentialCoeff ω := rfl

theorem differentialCoeffLinearMap_injective :
    Function.Injective P.differentialCoeffLinearMap := by
  intro ω η h
  simpa only [differentialCoeffLinearMap_apply, P.differentialCoeff_smul_dCoord] using
    congrArg (fun a : F => a • P.dCoord) h

def localDerivation : Derivation K F F :=
  P.differentialCoeffLinearMap.compDer (D K F)

@[simp]
theorem localDerivation_apply (f : F) :
    P.localDerivation f = P.differentialCoeff (D K F f) := rfl

@[simp]
theorem localDerivation_uniformizer : P.localDerivation P.uniformizer = 1 := by
  change P.differentialCoeff P.dCoord = 1
  exact P.differentialCoeff_dCoord

theorem localDerivation_smul_dCoord (f : F) :
    P.localDerivation f • P.dCoord = D K F f :=
  P.differentialCoeff_smul_dCoord (D K F f)

theorem localDerivation_eq_zero_iff (f : F) :
    P.localDerivation f = 0 ↔ D K F f = 0 := by
  change P.differentialCoeffLinearMap (D K F f) = 0 ↔ D K F f = 0
  exact P.differentialCoeffLinearMap_injective.eq_iff' (map_zero P.differentialCoeffLinearMap)

theorem localDerivation_mul (f g : F) :
    P.localDerivation (f * g) = f * P.localDerivation g + g * P.localDerivation f :=
  P.localDerivation.leibniz f g

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
