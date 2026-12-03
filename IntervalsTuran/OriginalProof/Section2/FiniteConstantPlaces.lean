/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.

The bounded-polynomial and finite-fibre counting argument follows the pinned
S_AlgebraicCurve_Place_finite_setOf_deg_eq supplier, retained under
verification/resume-work/hecke/upstream/. The simple-field closed-point
classification here uses this project's actual polynomial places.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PerfectConstantCurve
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.RingTheory.Polynomial.Basic

/-! # Finitely many closed places of each degree over finite constants

All simple-field places are classified by irreducible polynomials and the
actual infinity place. Bounded-degree polynomials over a finite field form
a finite set. Restriction along a genuine finite separable extension then
proves finiteness for every one-variable function field in scope.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial IsDedekindDomain IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace SimpleFieldPlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (t : F) (ht : Transcendental K t)

theorem exists_polynomialPlace_of_ne_infty
    (v : Place K K⟮t⟯) (hinf : v ≠ inftyPlace t ht) :
    ∃ p : K[X], ∃ hp : Irreducible p, v = polynomialPlace t ht p hp := by
  have hn : 0 ≤ v.ord (IntermediateField.AdjoinSimple.gen K t) := by
    by_contra! h
    exact hinf (eq_inftyPlace_of_ord_neg t ht v h)
  have hgen : IntermediateField.AdjoinSimple.gen K t ∈ v.toValuationSubring :=
    v.mem_of_ord_nonneg (fun h => ht.ne_zero (congrArg Subtype.val h)) hn
  have hw := forall_algebraMap_mem t v hgen
  let w := Place.centerHeightOneSpectrum (Algebra.adjoin K ({t} : Set F)) v hw
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal w.asIdeal).principal
  rw [Ideal.submodule_span_eq] at ha
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact w.ne_bot (ha.trans (by simp))
  have hpr := w.isPrime
  rw [ha] at hpr
  have hairr : Irreducible a := ((Ideal.span_singleton_prime ha0).mp hpr).irreducible
  let p := (polyEquiv t ht).symm a
  have hp : Irreducible p := by
    change Irreducible ((polyEquiv t ht).symm a)
    rw [MulEquiv.irreducible_iff]
    exact hairr
  have he : polyEquiv t ht p = a := (polyEquiv t ht).apply_symm_apply a
  have hwp : w = polynomialPrime t ht p hp := by
    apply HeightOneSpectrum.ext
    change w.asIdeal = Ideal.span {polyEquiv t ht p}
    rw [he]
    exact ha
  have hvw : v = Place.ofHeightOneSpectrum (K := K) w := by
    apply Place.ext
    exact (v.toValuationSubring_eq_of_forall_mem hw).trans
      (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring (K := K⟮t⟯) w)
  exact ⟨p, hp, hvw.trans (congrArg (Place.ofHeightOneSpectrum (K := K)) hwp)⟩

theorem finite_setOf_natDegree_le (K : Type*) [Field K] [Finite K] (d : ℕ) :
    {p : K[X] | p.natDegree ≤ d}.Finite := by
  have : Finite (Polynomial.degreeLT K (d + 1)) :=
    Finite.of_equiv (Fin (d + 1) → K) (Polynomial.degreeLTEquiv K (d + 1)).symm.toEquiv
  refine Set.Finite.subset (Set.toFinite (Polynomial.degreeLT K (d + 1) : Set K[X])) ?_
  intro p hp
  rw [Set.mem_setOf_eq] at hp
  rw [SetLike.mem_coe, Polynomial.mem_degreeLT]
  exact lt_of_le_of_lt Polynomial.degree_le_natDegree (by exact_mod_cast Nat.lt_succ_of_le hp)

include ht in
theorem finite_setOf_deg_eq [Finite K] (d : ℕ) :
    {v : Place K K⟮t⟯ | v.deg = d}.Finite := by
  let P : Type _ := {p : K[X] // Irreducible p ∧ p.natDegree = d}
  have : Finite P :=
    ((finite_setOf_natDegree_le K d).subset fun p hp => hp.2.le).to_subtype
  let f : P → Place K K⟮t⟯ := fun p => polynomialPlace t ht p.1 p.2.1
  refine ((Set.finite_range f).union (Set.finite_singleton (inftyPlace t ht))).subset ?_
  intro v hv
  by_cases hinf : v = inftyPlace t ht
  · exact Or.inr hinf
  obtain ⟨p, hp, rfl⟩ := exists_polynomialPlace_of_ne_infty t ht v hinf
  have hd : p.natDegree = d := (deg_polynomialPlace t ht p hp).symm.trans hv
  exact Or.inl ⟨⟨p, hp, hd⟩, rfl⟩

end SimpleFieldPlace

namespace Place

theorem finite_setOf_deg_eq_of_exists_transcendental
    {K F : Type*} [Field K] [Finite K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) (d : ℕ) :
    {v : Place K F | v.deg = d}.Finite := by
  obtain ⟨x, hx, hfin⟩ := hfg
  obtain ⟨t, ht, htfin, htsep⟩ := exists_separating_transcendental_of_perfectField hx hfin
  have := htfin
  have := htsep
  have : IsCurveOver K F := isCurveOver_of_separating_transcendental ht htfin htsep
  have hsub : {w : Place K F | w.deg = d} ⊆
      ⋃ v ∈ (⋃ d' ∈ Finset.range (d + 1), {v : Place K K⟮t⟯ | v.deg = d'}),
        {w : Place K F | w.restrict K⟮t⟯ = v} := by
    intro w hw
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_range, exists_prop]
    refine ⟨w.restrict K⟮t⟯, ⟨(w.restrict K⟮t⟯).deg, ?_, rfl⟩, rfl⟩
    have htow := w.deg_restrict_mul_inertiaDeg (F := K⟮t⟯)
    have : Module.Finite K w.ResidueField := IsCurveOver.finite_residueField w
    have hdpos : 0 < w.deg := Module.finrank_pos
    rw [Set.mem_setOf_eq] at hw
    have hine : 0 < w.inertiaDeg K⟮t⟯ := by
      rcases Nat.eq_zero_or_pos (w.inertiaDeg K⟮t⟯) with h0 | hp
      · exfalso
        rw [h0, Nat.mul_zero] at htow
        omega
      · exact hp
    calc
      (w.restrict K⟮t⟯).deg ≤ (w.restrict K⟮t⟯).deg * w.inertiaDeg K⟮t⟯ :=
        Nat.le_mul_of_pos_right _ hine
      _ = d := htow.trans hw
      _ < d + 1 := Nat.lt_succ_self d
  refine Set.Finite.subset ?_ hsub
  refine Set.Finite.biUnion ?_ fun v _ => Place.finite_setOf_restrict_eq (F' := F) v
  exact Set.Finite.biUnion (Finset.range (d + 1)).finite_toSet
    fun d' _ => SimpleFieldPlace.finite_setOf_deg_eq t ht d'

end Place

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
