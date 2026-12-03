/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceRestriction

/-!
# Transport of places between equal intermediate fields

Equality transport keeps the actual field inclusion and its scalar tower.
It is used to identify the j and inverse-j charts on the same base field.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {E E' : IntermediateField K F}

def transportField (h : E = E') (P : Place K E) : Place K E' := by
  subst E'
  exact P

theorem ord_transportField (h : E = E') (P : Place K E) (x : E) (y : E')
    (hxy : (x : F) = (y : F)) : (P.transportField h).ord y = P.ord x := by
  subst E'
  have h : x = y := Subtype.ext hxy
  subst y
  rfl

theorem transportField_restrict (h : E = E')
    [Algebra.IsIntegral E F] [Algebra.IsIntegral E' F] (P : Place K F) :
    (P.restrict E).transportField h = P.restrict E' := by
  subst E'
  rfl

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
