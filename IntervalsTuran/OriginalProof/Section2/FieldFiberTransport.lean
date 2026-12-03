/- Exact transports of fibre cardinalities and parameter degrees along field equality. -/
module
public import IntervalsTuran.OriginalProof.Section2.PlaceFieldTransport
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveCohomology

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FieldFiberTransport
open scoped IntermediateField
variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  {E F : IntermediateField K L}

theorem natCard_poles (h : E = F) (x : E) (y : F) (hxy : (x : L) = (y : L)) :
    Nat.card {P : Place K E // P.ord x < 0} = Nat.card {P : Place K F // P.ord y < 0} := by
  subst F
  have : x = y := Subtype.ext hxy
  subst y
  rfl

theorem natCard_zeros (h : E = F) (x : E) (y : F) (hxy : (x : L) = (y : L)) :
    Nat.card {P : Place K E // 0 < P.ord x} = Nat.card {P : Place K F // 0 < P.ord y} := by
  subst F
  have : x = y := Subtype.ext hxy
  subst y
  rfl

theorem finrank_adjoin (h : E = F) (x : E) (y : F) (hxy : (x : L) = (y : L)) :
    Module.finrank K⟮x⟯ E = Module.finrank K⟮y⟯ F := by
  subst F
  have : x = y := Subtype.ext hxy
  subst y
  rfl

theorem genus_eq (h : E = F) : genusFF K E = genusFF K F := by
  subst F
  rfl

theorem ord_dvd_of_field_eq (h : E = F) (x : E) (y : F) (hxy : (x : L) = (y : L))
    (n : ℤ) (hy : ∀ P : Place K F, 0 < P.ord y → n ∣ P.ord y) :
    ∀ P : Place K E, 0 < P.ord x → n ∣ P.ord x := by
  subst F
  have : x = y := Subtype.ext hxy
  subst y
  exact hy

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FieldFiberTransport
