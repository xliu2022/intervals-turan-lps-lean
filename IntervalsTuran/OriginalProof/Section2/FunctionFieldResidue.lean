/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRamification
public import IntervalsTuran.OriginalProof.Section2.PlaceResidueExtension
public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPlaceResidue
public import IntervalsTuran.OriginalProof.Section2.PlaceResidueTransport
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Residue degrees on the actual level-N finite and infinite fibers

The standard places on the literal C(j) field have residue field C as a
C-algebra. Finiteness of the actual function-field extension supplies finite
residue extensions; only then is algebraic closedness used to prove degree one.
The results apply to every place with the stated restriction, and in particular
to all previously constructed point and cusp places.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldResidue

open UpperHalfPlane AlgebraicCurve LevelNFunctionField FunctionFieldPlaces
open FunctionFieldRamification
open scoped MatrixGroups LevelNFunctionField LevelNFunctionAction LevelNFixedField
open scoped FunctionFieldRamification

variable (N : ℕ) [NeZero N]

def finiteBaseResidueEquiv (c : ℂ) : (finiteBasePlace N c).ResidueField ≃ₐ[ℂ] ℂ :=
  SimpleFieldPlace.baseResidueEquiv (jField N) (transcendental_jField N) c

theorem finiteBasePlace_finiteResidue (c : ℂ) :
    Module.Finite ℂ (finiteBasePlace N c).ResidueField :=
  SimpleFieldPlace.finite_baseResidue (jField N) (transcendental_jField N) c

theorem finiteBasePlace_deg (c : ℂ) : (finiteBasePlace N c).deg = 1 :=
  SimpleFieldPlace.deg_basePlace (jField N) (transcendental_jField N) c

def inftyBaseResidueEquiv : (inftyBasePlace N).ResidueField ≃ₐ[ℂ] ℂ :=
  (Place.residueFieldEquiv_transportField (FixedFieldLift.adjoin_inv_eq (jField N))
    (SimpleFieldPlace.basePlace (jField N)⁻¹ (transcendental_inv_jField N) 0)).trans
      (SimpleFieldPlace.baseResidueEquiv (jField N)⁻¹ (transcendental_inv_jField N) 0)

theorem inftyBasePlace_finiteResidue : Module.Finite ℂ (inftyBasePlace N).ResidueField :=
  (inftyBaseResidueEquiv N).symm.toLinearEquiv.finiteDimensional

theorem inftyBasePlace_deg : (inftyBasePlace N).deg = 1 := by
  simpa [Place.deg] using (inftyBaseResidueEquiv N).toLinearEquiv.finrank_eq

theorem finiteResidue_of_restrict_finite (P : Place ℂ (FunctionField N)) (c : ℂ)
    (h : P.restrict (BaseField N) = finiteBasePlace N c) :
    Module.Finite ℂ P.ResidueField :=
  P.finite_residueField_of_restrict_eq (by rw [finiteBasePlace_deg]; exact one_ne_zero) h

theorem deg_eq_one_of_restrict_finite (P : Place ℂ (FunctionField N)) (c : ℂ)
    (h : P.restrict (BaseField N) = finiteBasePlace N c) : P.deg = 1 :=
  P.deg_eq_one_of_restrict_eq (by rw [finiteBasePlace_deg]; exact one_ne_zero) h

theorem inertiaDeg_eq_one_of_restrict_finite (P : Place ℂ (FunctionField N)) (c : ℂ)
    (h : P.restrict (BaseField N) = finiteBasePlace N c) : P.inertiaDeg (BaseField N) = 1 :=
  P.inertiaDeg_eq_one_of_restrict_eq (by rw [finiteBasePlace_deg]; exact one_ne_zero) h

theorem finiteResidue_of_restrict_infty (P : Place ℂ (FunctionField N))
    (h : P.restrict (BaseField N) = inftyBasePlace N) : Module.Finite ℂ P.ResidueField :=
  P.finite_residueField_of_restrict_eq (by rw [inftyBasePlace_deg]; exact one_ne_zero) h

theorem deg_eq_one_of_restrict_infty (P : Place ℂ (FunctionField N))
    (h : P.restrict (BaseField N) = inftyBasePlace N) : P.deg = 1 :=
  P.deg_eq_one_of_restrict_eq (by rw [inftyBasePlace_deg]; exact one_ne_zero) h

theorem inertiaDeg_eq_one_of_restrict_infty (P : Place ℂ (FunctionField N))
    (h : P.restrict (BaseField N) = inftyBasePlace N) : P.inertiaDeg (BaseField N) = 1 :=
  P.inertiaDeg_eq_one_of_restrict_eq (by rw [inftyBasePlace_deg]; exact one_ne_zero) h

theorem pointPlace_finiteResidue (τ : ℍ) : Module.Finite ℂ (pointPlace N τ).ResidueField :=
  finiteResidue_of_restrict_finite N _ _ (pointPlace_restrict N τ)

scoped instance pointPlaceFiniteResidue (τ : ℍ) : (pointPlace N τ).FiniteResidue :=
  ⟨pointPlace_finiteResidue N τ⟩

theorem pointPlace_deg (τ : ℍ) : (pointPlace N τ).deg = 1 :=
  deg_eq_one_of_restrict_finite N _ _ (pointPlace_restrict N τ)

theorem pointPlace_inertiaDeg (τ : ℍ) : (pointPlace N τ).inertiaDeg (BaseField N) = 1 :=
  inertiaDeg_eq_one_of_restrict_finite N _ _ (pointPlace_restrict N τ)

theorem cuspPlace_finiteResidue (δ : SL(2, ℤ)) :
    Module.Finite ℂ (cuspPlace N δ).ResidueField :=
  finiteResidue_of_restrict_infty N _ (cuspPlace_restrict N δ)

scoped instance cuspPlaceFiniteResidue (δ : SL(2, ℤ)) : (cuspPlace N δ).FiniteResidue :=
  ⟨cuspPlace_finiteResidue N δ⟩

theorem cuspPlace_deg (δ : SL(2, ℤ)) : (cuspPlace N δ).deg = 1 :=
  deg_eq_one_of_restrict_infty N _ (cuspPlace_restrict N δ)

theorem cuspPlace_inertiaDeg (δ : SL(2, ℤ)) :
    (cuspPlace N δ).inertiaDeg (BaseField N) = 1 :=
  inertiaDeg_eq_one_of_restrict_infty N _ (cuspPlace_restrict N δ)

end IntervalsTuran.OriginalProof.Section2.FunctionFieldResidue
