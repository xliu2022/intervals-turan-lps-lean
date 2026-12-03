/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SimpleFieldLinearDivisor

/-! # Principal divisors on the literal simple function field

Over algebraically closed constants, polynomial factorization expresses every
nonzero rational function as a quotient of products of linear factors. Their
explicit divisors give finite support and degree zero on the original places.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (t : F) (htr : Transcendental K t)

include htr

theorem gen_sub_ne_zero (c : K) :
    IntermediateField.AdjoinSimple.gen K t -
      algebraMap K (IntermediateField.adjoin K ({t} : Set F)) c ≠ 0 := by
  intro h
  have h' := congrArg (fun z : IntermediateField.adjoin K ({t} : Set F) => (z : F)) h
  change t - algebraMap K F c = 0 at h'
  rw [sub_eq_zero] at h'
  exact htr (by rw [h']; exact isAlgebraic_algebraMap c)

theorem prod_linear_ne_zero (m : Multiset K) :
    (m.map (fun c => IntermediateField.AdjoinSimple.gen K t -
      algebraMap K (IntermediateField.adjoin K ({t} : Set F)) c)).prod ≠ 0 := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons c m ih =>
    simpa only [Multiset.map_cons, Multiset.prod_cons] using
      mul_ne_zero (gen_sub_ne_zero t htr c) ih

theorem algebraMap_polyEquiv (p : Polynomial K) :
    algebraMap (Algebra.adjoin K ({t} : Set F))
      (IntermediateField.adjoin K ({t} : Set F)) (polyEquiv t htr p) =
      Polynomial.aeval (IntermediateField.AdjoinSimple.gen K t) p := by
  apply Subtype.ext
  simp [polyEquiv, Subalgebra.equivOfEq_apply, AlgEquiv.ofInjective_apply]

variable [IsAlgClosed K]

theorem exists_divisor_prod_linear (m : Multiset K) :
    ∃ D : Divisor K (IntermediateField.adjoin K ({t} : Set F)),
      (∀ v, D v = v.ord ((m.map (fun c => IntermediateField.AdjoinSimple.gen K t -
        algebraMap K (IntermediateField.adjoin K ({t} : Set F)) c)).prod)) ∧
      Divisor.degree D = 0 := by
  classical
  induction m using Multiset.induction_on with
  | empty =>
    refine ⟨0, ?_, ?_⟩
    · intro v
      simp
    · simp
  | cons c m ih =>
    obtain ⟨D, hD, hdeg⟩ := ih
    refine ⟨linearDivisor t htr c + D, ?_, ?_⟩
    · intro v
      rw [Finsupp.add_apply, linearDivisor_apply, hD v, Multiset.map_cons,
        Multiset.prod_cons, v.ord_mul (gen_sub_ne_zero t htr c) (prod_linear_ne_zero t htr m)]
    · rw [map_add, degree_linearDivisor, hdeg, add_zero]

theorem exists_divisor_aeval (p : Polynomial K) :
    ∃ D : Divisor K (IntermediateField.adjoin K ({t} : Set F)),
      (∀ v, D v = v.ord (Polynomial.aeval (IntermediateField.AdjoinSimple.gen K t) p)) ∧
      Divisor.degree D = 0 := by
  classical
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, fun v => by simp, by simp⟩
  obtain ⟨D, hD, hdeg⟩ := exists_divisor_prod_linear t htr p.roots
  have heval : Polynomial.aeval (IntermediateField.AdjoinSimple.gen K t) p =
      algebraMap K (IntermediateField.adjoin K ({t} : Set F)) p.leadingCoeff *
        (p.roots.map (fun c => IntermediateField.AdjoinSimple.gen K t -
          algebraMap K (IntermediateField.adjoin K ({t} : Set F)) c)).prod := by
    conv_lhs => rw [(IsAlgClosed.splits p).eq_prod_roots]
    simp only [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map,
      Function.comp_def, map_sub, Polynomial.aeval_X]
  have hlead : algebraMap K (IntermediateField.adjoin K ({t} : Set F)) p.leadingCoeff ≠ 0 := by
    simpa using (Polynomial.leadingCoeff_ne_zero.mpr hp)
  refine ⟨D, ?_, hdeg⟩
  intro v
  rw [heval, v.ord_mul hlead (prod_linear_ne_zero t htr p.roots), v.ord_algebraMap, zero_add]
  exact hD v

theorem hasPrincipalDivisors :
    HasPrincipalDivisors K (IntermediateField.adjoin K ({t} : Set F)) := by
  constructor
  intro f hf
  obtain ⟨a, b, _, hab⟩ := IsFractionRing.div_surjective
    (A := Algebra.adjoin K ({t} : Set F)) f
  obtain ⟨p, rfl⟩ := (polyEquiv t htr).surjective a
  obtain ⟨q, rfl⟩ := (polyEquiv t htr).surjective b
  rw [algebraMap_polyEquiv, algebraMap_polyEquiv] at hab
  have hp : Polynomial.aeval (IntermediateField.AdjoinSimple.gen K t) p ≠ 0 := by
    intro h
    apply hf
    rw [← hab, h, zero_div]
  have hq : Polynomial.aeval (IntermediateField.AdjoinSimple.gen K t) q ≠ 0 := by
    intro h
    apply hf
    rw [← hab, h, div_zero]
  obtain ⟨D, hD, hdegD⟩ := exists_divisor_aeval t htr p
  obtain ⟨E, hE, hdegE⟩ := exists_divisor_aeval t htr q
  refine ⟨D - E, ?_, ?_⟩
  · intro v
    rw [Finsupp.sub_apply, hD v, hE v, ← hab, div_eq_mul_inv,
      v.ord_mul hp (inv_ne_zero hq), v.ord_inv]
    rfl
  · rw [map_sub, hdegD, hdegE, sub_self]

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace
