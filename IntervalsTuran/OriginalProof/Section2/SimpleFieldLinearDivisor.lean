/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPlaceFiniteResidue
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDivisors
public import IntervalsTuran.OriginalProof.Section2.PlaceConstantOrders

/-! # The divisor of a linear factor on the literal simple transcendental field

The inverse chart supplies the canonical infinity place on the same field.
Every linear factor has order one at its finite place, minus one at infinity,
and zero at every other place. Algebraic closedness is used only for degree zero.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  {E E' : IntermediateField K F}

theorem transportField_symm (h : E = E') (P : Place K E) :
    (P.transportField h).transportField h.symm = P := by
  subst E'
  rfl

end Place

namespace SimpleFieldPlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (t : F)

theorem adjoin_inv_eq : IntermediateField.adjoin K ({t⁻¹} : Set F) =
    IntermediateField.adjoin K ({t} : Set F) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self K t)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have hi := IntermediateField.inv_mem _
      (IntermediateField.mem_adjoin_simple_self K t⁻¹)
    rwa [inv_inv] at hi

theorem transcendental_inv (htr : Transcendental K t) : Transcendental K t⁻¹ := by
  simpa only [Transcendental, IsAlgebraic.inv_iff] using htr

variable (htr : Transcendental K t)

def inftyPlace : Place K (IntermediateField.adjoin K ({t} : Set F)) :=
  (basePlace t⁻¹ (transcendental_inv t htr) 0).transportField (adjoin_inv_eq t)

theorem ord_inftyPlace_gen_inv :
    (inftyPlace t htr).ord (IntermediateField.AdjoinSimple.gen K t)⁻¹ = 1 := by
  rw [inftyPlace,
    Place.ord_transportField (adjoin_inv_eq t) _
      (IntermediateField.AdjoinSimple.gen K t⁻¹ -
        algebraMap K (IntermediateField.adjoin K ({t⁻¹} : Set F)) 0)
      (IntermediateField.AdjoinSimple.gen K t)⁻¹ (by simp)]
  exact ord_basePlace t⁻¹ (transcendental_inv t htr) 0

theorem ord_inftyPlace_gen :
    (inftyPlace t htr).ord (IntermediateField.AdjoinSimple.gen K t) = -1 := by
  have h := ord_inftyPlace_gen_inv t htr
  rw [Place.ord_inv] at h
  omega

theorem eq_inftyPlace_of_ord_neg
    (v : Place K (IntermediateField.adjoin K ({t} : Set F)))
    (hv : v.ord (IntermediateField.AdjoinSimple.gen K t) < 0) :
    v = inftyPlace t htr := by
  let v' := v.transportField (adjoin_inv_eq t).symm
  have hpos : 0 < v'.ord (IntermediateField.AdjoinSimple.gen K t⁻¹ -
      algebraMap K (IntermediateField.adjoin K ({t⁻¹} : Set F)) 0) := by
    simp only [map_zero, sub_zero]
    rw [Place.ord_transportField (adjoin_inv_eq t).symm v
      (IntermediateField.AdjoinSimple.gen K t)⁻¹
      (IntermediateField.AdjoinSimple.gen K t⁻¹) rfl, Place.ord_inv]
    omega
  have heq := eq_basePlace_of_ord_pos t⁻¹ (transcendental_inv t htr) v' 0 hpos
  have h := congrArg (fun Q => Q.transportField (adjoin_inv_eq t)) heq
  simpa only [v', Place.transportField_symm, inftyPlace] using h

theorem ord_inftyPlace_gen_sub (c : K) :
    (inftyPlace t htr).ord (IntermediateField.AdjoinSimple.gen K t -
      algebraMap K (IntermediateField.adjoin K ({t} : Set F)) c) = -1 := by
  rw [Place.ord_sub_algebraMap_of_neg _ c (by rw [ord_inftyPlace_gen]; norm_num),
    ord_inftyPlace_gen]

theorem inftyPlace_ne_basePlace (c : K) : inftyPlace t htr ≠ basePlace t htr c := by
  intro h
  have h' := congrArg (fun Q => Q.ord (IntermediateField.AdjoinSimple.gen K t -
    algebraMap K (IntermediateField.adjoin K ({t} : Set F)) c)) h
  rw [ord_inftyPlace_gen_sub, ord_basePlace] at h'
  omega

theorem ord_gen_sub_eq_zero_of_ne (c : K)
    (v : Place K (IntermediateField.adjoin K ({t} : Set F)))
    (hfin : v ≠ basePlace t htr c) (hinf : v ≠ inftyPlace t htr) :
    v.ord (IntermediateField.AdjoinSimple.gen K t -
      algebraMap K (IntermediateField.adjoin K ({t} : Set F)) c) = 0 := by
  rcases lt_trichotomy (v.ord (IntermediateField.AdjoinSimple.gen K t -
    algebraMap K (IntermediateField.adjoin K ({t} : Set F)) c)) 0 with hneg | hz | hpos
  · exact False.elim (hinf (eq_inftyPlace_of_ord_neg t htr v
      ((v.ord_sub_algebraMap_neg_iff c _).mp hneg)))
  · exact hz
  · exact False.elim (hfin (eq_basePlace_of_ord_pos t htr v c hpos))

def linearDivisor (c : K) : Divisor K (IntermediateField.adjoin K ({t} : Set F)) :=
  Finsupp.single (basePlace t htr c) 1 - Finsupp.single (inftyPlace t htr) 1

theorem linearDivisor_apply (c : K)
    (v : Place K (IntermediateField.adjoin K ({t} : Set F))) :
    linearDivisor t htr c v = v.ord (IntermediateField.AdjoinSimple.gen K t -
      algebraMap K (IntermediateField.adjoin K ({t} : Set F)) c) := by
  classical
  by_cases hfin : v = basePlace t htr c
  · subst v
    rw [ord_basePlace]
    simp [linearDivisor, Finsupp.single_apply, inftyPlace_ne_basePlace t htr c]
  by_cases hinf : v = inftyPlace t htr
  · subst v
    rw [ord_inftyPlace_gen_sub]
    simp [linearDivisor, Finsupp.single_apply, (inftyPlace_ne_basePlace t htr c).symm]
  rw [ord_gen_sub_eq_zero_of_ne t htr c v hfin hinf]
  simp [linearDivisor, Finsupp.single_apply, hfin, hinf, Ne.symm hfin, Ne.symm hinf]

theorem degree_linearDivisor [IsAlgClosed K] (c : K) :
    Divisor.degree (linearDivisor t htr c) = 0 := by
  rw [linearDivisor, map_sub, Divisor.degree_single, Divisor.degree_single,
    deg_eq_one t htr, deg_eq_one t htr]
  norm_num

end SimpleFieldPlace
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
