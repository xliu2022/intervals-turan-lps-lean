/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SimpleFieldIrreducibleDivisor

/-! # Principal divisors over arbitrary constant fields

Factorization into irreducible polynomials supplies finite support and the
residue-degree-weighted product formula on the original simple function field.
The construction does not require algebraically closed constants.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (t : F) (ht : Transcendental K t)

include ht

theorem aeval_gen_ne_zero {p : K[X]} (hp : p ≠ 0) :
    aeval (IntermediateField.AdjoinSimple.gen K t) p ≠ 0 := by
  rw [← algebraMap_polyEquiv t ht]
  simpa using hp

theorem exists_divisor_aeval_arbitraryConstants (p : K[X]) :
    ∃ D : Divisor K (IntermediateField.adjoin K ({t} : Set F)),
      (∀ v, D v = v.ord (aeval (IntermediateField.AdjoinSimple.gen K t) p)) ∧
      Divisor.degree D = 0 := by
  classical
  induction p using WfDvdMonoid.induction_on_irreducible with
  | zero => exact ⟨0, fun v => by simp, by simp⟩
  | unit u hu =>
    obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp hu
    rw [← hc]
    exact ⟨0, fun v => by simp [Place.ord_algebraMap], by simp⟩
  | mul a p ha hp ih =>
    obtain ⟨D, hD, hdeg⟩ := ih
    refine ⟨irreducibleDivisor t ht p hp + D, ?_, ?_⟩
    · intro v
      rw [Finsupp.add_apply, irreducibleDivisor_apply, hD, map_mul,
        v.ord_mul (aeval_gen_ne_zero t ht hp.ne_zero) (aeval_gen_ne_zero t ht ha)]
    · rw [map_add, degree_irreducibleDivisor, hdeg, add_zero]

theorem hasPrincipalDivisors_arbitraryConstants :
    HasPrincipalDivisors K (IntermediateField.adjoin K ({t} : Set F)) := by
  constructor
  intro f hf
  obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective
    (A := Algebra.adjoin K ({t} : Set F)) f
  obtain ⟨p, rfl⟩ := (polyEquiv t ht).surjective a
  obtain ⟨q, rfl⟩ := (polyEquiv t ht).surjective b
  rw [algebraMap_polyEquiv, algebraMap_polyEquiv] at hab
  have hp : aeval (IntermediateField.AdjoinSimple.gen K t) p ≠ 0 := by
    intro h
    apply hf
    rw [← hab, h, zero_div]
  have hq : aeval (IntermediateField.AdjoinSimple.gen K t) q ≠ 0 := by
    intro h
    apply hf
    rw [← hab, h, div_zero]
  obtain ⟨D, hD, hdegD⟩ := exists_divisor_aeval_arbitraryConstants t ht p
  obtain ⟨E, hE, hdegE⟩ := exists_divisor_aeval_arbitraryConstants t ht q
  refine ⟨D - E, ?_, ?_⟩
  · intro v
    rw [Finsupp.sub_apply, hD v, hE v, ← hab, div_eq_mul_inv,
      v.ord_mul hp (inv_ne_zero hq), v.ord_inv]
    rfl
  · rw [map_sub, hdegD, hdegE, sub_self]

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace
