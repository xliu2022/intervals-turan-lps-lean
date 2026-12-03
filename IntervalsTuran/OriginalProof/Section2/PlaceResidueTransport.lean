/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceFieldTransport

/-! # Residue fields under equality of actual intermediate fields

The equality transport of a place preserves its original ground-field algebra
on the residue field, finite dimensionality, and degree.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {E E' : IntermediateField K F}

def residueFieldEquiv_transportField (h : E = E') (P : Place K E) :
    (P.transportField h).ResidueField ≃ₐ[K] P.ResidueField := by
  subst E'
  exact AlgEquiv.refl

theorem finite_residueField_transportField (h : E = E') (P : Place K E)
    [Module.Finite K P.ResidueField] :
    Module.Finite K (P.transportField h).ResidueField := by
  subst E'
  exact inferInstanceAs (Module.Finite K P.ResidueField)

theorem deg_transportField (h : E = E') (P : Place K E) :
    (P.transportField h).deg = P.deg := by
  subst E'
  rfl

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
