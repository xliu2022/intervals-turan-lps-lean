/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/

module

public import IntervalsTuran.OriginalProof.Section2.JacobianBaseChangeCorrespondence
public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckeCorrespondence
public import IntervalsTuran.OriginalProof.Section2.QExpansionCoefficientChange
public import IntervalsTuran.OriginalProof.Section2.JacobianBaseChangeTate

@[expose] public section

/-! # Hecke compatibility of the actual constant-extension comparison

The coefficient map commutes with the two proven degeneracy embeddings:
inclusion and substitution of q^ℓ.  The place-fiber and ramification results
then identify their divisor pull-push maps after extension of constants.
Consequently the already constructed Picard injection and Tate equivalence
intertwine these actual Hecke operators.
-/

set_option autoImplicit false
noncomputable section

namespace ModularCurve.JacobianBaseChange

open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped ModularCurve.JacobianBaseChange

local notation "Qb" => AlgebraicClosure ℚ

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]

/-- Inclusion of the original level field commutes with the coefficient map. -/
theorem phi_heckeAlpha (f : laurentBaseChange Qb (xHFunctionField M H)) :
    phi (xHTopFunctionFieldC ℚ M H (M * ℓ))
        (HeckeCorrespondence.alpha Qb M H ℓ f) =
      HeckeCorrespondence.alpha ℂ M H ℓ (phi (xHFunctionField M H) f) := by
  apply Subtype.ext
  simp only [coe_phi, HeckeCorrespondence.coe_alpha]

/-- Substitution of q^ℓ commutes with the coefficient map. -/
theorem phi_heckeBeta (f : laurentBaseChange Qb (xHFunctionField M H)) :
    phi (xHTopFunctionFieldC ℚ M H (M * ℓ))
        (HeckeCorrespondence.beta Qb M H ℓ f) =
      HeckeCorrespondence.beta ℂ M H ℓ (phi (xHFunctionField M H) f) := by
  apply Subtype.ext
  simp only [coe_phi, HeckeCorrespondence.coe_beta, coeffMap_qExpand]

/-- The actual divisor Hecke operator commutes with extension of constants. -/
theorem conorm_divisorHecke
    (D : Divisor Qb (laurentBaseChange Qb (xHFunctionField M H))) :
    conorm (xHFunctionField M H) (HeckeCorrespondence.divisorHecke Qb M H ℓ D) =
      HeckeCorrespondence.divisorHecke ℂ M H ℓ (conorm (xHFunctionField M H) D) :=
  conorm_correspondence
    (HeckeCorrespondence.alpha Qb M H ℓ) (HeckeCorrespondence.beta Qb M H ℓ)
    (HeckeCorrespondence.alpha ℂ M H ℓ) (HeckeCorrespondence.beta ℂ M H ℓ)
    (HeckeCorrespondence.alpha_integral Qb M H ℓ)
    (HeckeCorrespondence.beta_integral Qb M H ℓ)
    (HeckeCorrespondence.alpha_integral ℂ M H ℓ)
    (HeckeCorrespondence.beta_integral ℂ M H ℓ)
    (phi_heckeAlpha M H ℓ) (phi_heckeBeta M H ℓ) D

/-- The original Jacobian injection is equivariant for the proven Picard
Hecke correspondence, with no compatibility premise. -/
theorem toComplexPic0_hecke (x : JH M H) :
    toComplexPic0 M H (HeckeCorrespondence.pic0Hecke Qb M H ℓ x) =
      HeckeCorrespondence.pic0Hecke ℂ M H ℓ (toComplexPic0 M H x) := by
  have h := iota_correspondence
    (HeckeCorrespondence.alpha Qb M H ℓ) (HeckeCorrespondence.beta Qb M H ℓ)
    (HeckeCorrespondence.alpha ℂ M H ℓ) (HeckeCorrespondence.beta ℂ M H ℓ)
    (HeckeCorrespondence.alpha_integral Qb M H ℓ)
    (HeckeCorrespondence.beta_integral Qb M H ℓ)
    (HeckeCorrespondence.alpha_integral ℂ M H ℓ)
    (HeckeCorrespondence.beta_integral ℂ M H ℓ)
    (phi_heckeAlpha M H ℓ) (phi_heckeBeta M H ℓ)
    (HeckeCorrespondence.beta_fundamentalIdentity Qb M H ℓ)
    (HeckeCorrespondence.beta_fundamentalIdentity ℂ M H ℓ)
    (HeckeCorrespondence.alpha_finite Qb M H ℓ)
    (HeckeCorrespondence.alpha_finite ℂ M H ℓ)
    (HeckeCorrespondence.alpha_normFormula Qb M H ℓ)
    (HeckeCorrespondence.alpha_normFormula ℂ M H ℓ) x
  simpa only [toComplexPic0, HeckeCorrespondence.pic0Hecke] using h

/-- Functorial Tate maps of the actual Hecke operators are intertwined by
the already proved arithmetic-to-complex Tate equivalence. -/
theorem toComplexPic0_tateEquiv_hecke (r : ℕ) [Fact r.Prime]
    (x : TateModule r (JH M H)) :
    toComplexPic0_tateEquiv M H r
        (TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke Qb M H ℓ) x) =
      TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke ℂ M H ℓ)
        (toComplexPic0_tateEquiv M H r x) := by
  have h := TateTorusComparison.tateMap_naturality (p := r) (toComplexPic0 M H)
    (HeckeCorrespondence.pic0Hecke Qb M H ℓ) (HeckeCorrespondence.pic0Hecke ℂ M H ℓ)
    (toComplexPic0_hecke M H ℓ) x
  simpa only [toComplexPic0_tateEquiv, TateTorusComparison.tateEquivOfInjective_apply] using h

end ModularCurve.JacobianBaseChange
