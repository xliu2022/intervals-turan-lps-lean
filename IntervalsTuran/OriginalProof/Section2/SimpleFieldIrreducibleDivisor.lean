/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPrincipalDivisors
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Valuation.IsTrivialOn

/-! # The weighted divisor of an irreducible polynomial

The finite place is the actual valuation attached to the corresponding
prime ideal in K[t]. Its residue degree is the polynomial degree. Together
with the actual infinity place, this gives a degree-zero divisor over
arbitrary constant fields, including finite fields.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Polynomial IsDedekindDomain
open scoped IntermediateField.algebraAdjoinAdjoin

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (t : F) (ht : Transcendental K t)

def polynomialPrime (p : K[X]) (hp : Irreducible p) :
    HeightOneSpectrum (Algebra.adjoin K ({t} : Set F)) :=
  ⟨Ideal.span {polyEquiv t ht p},
    (Ideal.span_singleton_prime (by simpa using hp.ne_zero)).mpr
      (by rw [MulEquiv.prime_iff]; exact hp.prime), by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    simpa using hp.ne_zero⟩

def polynomialPlace (p : K[X]) (hp : Irreducible p) :
    Place K (IntermediateField.adjoin K ({t} : Set F)) :=
  Place.ofHeightOneSpectrum (K := K) (polynomialPrime t ht p hp)

theorem ord_polynomialPlace (p : K[X]) (hp : Irreducible p) :
    (polynomialPlace t ht p hp).ord
      (aeval (IntermediateField.AdjoinSimple.gen K t) p) = 1 := by
  rw [← algebraMap_polyEquiv t ht]
  refine ord_eq_one_of_valuation_eq (polynomialPlace t ht p hp)
    (v' := (polynomialPrime t ht p hp).valuation
      (IntermediateField.adjoin K ({t} : Set F))) rfl ?_
  rw [HeightOneSpectrum.valuation_of_algebraMap]
  exact (polynomialPrime t ht p hp).intValuation_singleton
    (by simpa using hp.ne_zero) rfl

def polynomialResidueEquiv (p : K[X]) (hp : Irreducible p) :
    (polynomialPlace t ht p hp).ResidueField ≃ₐ[K] K[X] ⧸ Ideal.span {p} := by
  letI : (polynomialPrime t ht p hp).asIdeal.IsMaximal :=
    IsPrime.to_maximal_ideal (polynomialPrime t ht p hp).ne_bot
  let e := Place.residueFieldEquivQuotient (K := K)
    (F := IntermediateField.adjoin K ({t} : Set F)) (polynomialPrime t ht p hp)
  let q := Ideal.quotientEquivAlg (Ideal.span ({p} : Set K[X]))
    (polynomialPrime t ht p hp).asIdeal (polyEquiv t ht) (by
      change Ideal.span {polyEquiv t ht p} = Ideal.map (polyEquiv t ht).toRingHom
        (Ideal.span ({p} : Set K[X]))
      rw [Ideal.map_span, Set.image_singleton]
      rfl)
  exact e.trans q.symm

theorem deg_polynomialPlace (p : K[X]) (hp : Irreducible p) :
    (polynomialPlace t ht p hp).deg = p.natDegree := by
  change Module.finrank K (polynomialPlace t ht p hp).ResidueField = p.natDegree
  rw [(polynomialResidueEquiv t ht p hp).toLinearEquiv.finrank_eq,
    finrank_quotient_span_eq_natDegree]

theorem deg_inftyPlace : (inftyPlace t ht).deg = 1 := by
  change Module.finrank K
    ((basePlace t⁻¹ (transcendental_inv t ht) 0).transportField (adjoin_inv_eq t)).ResidueField = 1
  rw [(Place.residueFieldEquiv_transportField (adjoin_inv_eq t)
    (basePlace t⁻¹ (transcendental_inv t ht) 0)).toLinearEquiv.finrank_eq]
  exact deg_basePlace t⁻¹ (transcendental_inv t ht) 0

theorem ord_inftyPlace_aeval {p : K[X]} (hp : p ≠ 0) :
    (inftyPlace t ht).ord (aeval (IntermediateField.AdjoinSimple.gen K t) p) =
      -(p.natDegree : ℤ) := by
  let v := inftyPlace t ht
  let x := IntermediateField.AdjoinSimple.gen K t
  have hpos : 1 < v.adicValuation x := by
    by_contra! h
    have hn := v.ord_nonneg_of_mem (v.mem_iff_adicValuation_le_one.mpr h)
    change 0 ≤ (inftyPlace t ht).ord (IntermediateField.AdjoinSimple.gen K t) at hn
    rw [ord_inftyPlace_gen] at hn
    omega
  have heq := Polynomial.valuation_aeval_eq_valuation_X_pow_natDegree_of_one_lt_valuation_X
    (v := v.adicValuation) x hpos hp
  calc
    v.ord (aeval x p) = v.ord (x ^ p.natDegree) := by
      unfold Place.ord
      rw [heq, map_pow]
    _ = (p.natDegree : ℤ) * v.ord x := by
      simpa only [zpow_natCast] using v.ord_zpow x (p.natDegree : ℤ)
    _ = -(p.natDegree : ℤ) := by
      change (p.natDegree : ℤ) *
        (inftyPlace t ht).ord (IntermediateField.AdjoinSimple.gen K t) = _
      rw [ord_inftyPlace_gen, mul_neg_one]

theorem polynomialPlace_ne_inftyPlace (p : K[X]) (hp : Irreducible p) :
    polynomialPlace t ht p hp ≠ inftyPlace t ht := by
  intro h
  have ho := congrArg (fun v => v.ord
    (aeval (IntermediateField.AdjoinSimple.gen K t) p)) h
  rw [ord_polynomialPlace, ord_inftyPlace_aeval t ht hp.ne_zero] at ho
  have hn : (0 : ℤ) ≤ p.natDegree := Nat.cast_nonneg _
  omega

theorem eq_polynomialPlace_of_ord_pos (p : K[X]) (hp : Irreducible p)
    (v : Place K (IntermediateField.adjoin K ({t} : Set F)))
    (hgen : IntermediateField.AdjoinSimple.gen K t ∈ v.toValuationSubring)
    (hv : 0 < v.ord (aeval (IntermediateField.AdjoinSimple.gen K t) p)) :
    v = polynomialPlace t ht p hp := by
  have hw := forall_algebraMap_mem t v hgen
  have hmem : polyEquiv t ht p ∈ Place.center (Algebra.adjoin K ({t} : Set F)) v hw := by
    rw [Place.mem_center_iff_ord_pos v hw (by simpa using hp.ne_zero),
      algebraMap_polyEquiv]
    exact hv
  have hcenter : Place.center (Algebra.adjoin K ({t} : Set F)) v hw =
      Ideal.span {polyEquiv t ht p} := by
    have : (Ideal.span {polyEquiv t ht p}).IsPrime := (polynomialPrime t ht p hp).isPrime
    have hmax : (Ideal.span {polyEquiv t ht p}).IsMaximal :=
      IsPrime.to_maximal_ideal (polynomialPrime t ht p hp).ne_bot
    exact (hmax.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
      ((Ideal.span_singleton_le_iff_mem _).mpr hmem)).symm
  have hc : Place.centerHeightOneSpectrum (Algebra.adjoin K ({t} : Set F)) v hw =
      polynomialPrime t ht p hp := HeightOneSpectrum.ext hcenter
  apply Place.ext
  rw [v.toValuationSubring_eq_of_forall_mem hw, hc,
    HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  rfl

theorem ord_aeval_eq_zero_of_ne (p : K[X]) (hp : Irreducible p)
    (v : Place K (IntermediateField.adjoin K ({t} : Set F)))
    (hfin : v ≠ polynomialPlace t ht p hp) (hinf : v ≠ inftyPlace t ht) :
    v.ord (aeval (IntermediateField.AdjoinSimple.gen K t) p) = 0 := by
  have hn : 0 ≤ v.ord (IntermediateField.AdjoinSimple.gen K t) := by
    by_contra! h
    exact hinf (eq_inftyPlace_of_ord_neg t ht v h)
  have hgen : IntermediateField.AdjoinSimple.gen K t ∈ v.toValuationSubring :=
    v.mem_of_ord_nonneg (fun h => ht.ne_zero (congrArg Subtype.val h)) hn
  have hp_mem : aeval (IntermediateField.AdjoinSimple.gen K t) p ∈ v.toValuationSubring := by
    rw [← algebraMap_polyEquiv t ht]
    exact forall_algebraMap_mem t v hgen _
  have hnonneg := v.ord_nonneg_of_mem hp_mem
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · exact hzero.symm
  · exact False.elim (hfin (eq_polynomialPlace_of_ord_pos t ht p hp v hgen hpos))

def irreducibleDivisor (p : K[X]) (hp : Irreducible p) :
    Divisor K (IntermediateField.adjoin K ({t} : Set F)) :=
  Finsupp.single (polynomialPlace t ht p hp) 1 -
    Finsupp.single (inftyPlace t ht) (p.natDegree : ℤ)

theorem irreducibleDivisor_apply (p : K[X]) (hp : Irreducible p)
    (v : Place K (IntermediateField.adjoin K ({t} : Set F))) :
    irreducibleDivisor t ht p hp v =
      v.ord (aeval (IntermediateField.AdjoinSimple.gen K t) p) := by
  classical
  by_cases hfin : v = polynomialPlace t ht p hp
  · subst v
    rw [ord_polynomialPlace]
    simp [irreducibleDivisor, polynomialPlace_ne_inftyPlace t ht p hp]
  by_cases hinf : v = inftyPlace t ht
  · subst v
    rw [ord_inftyPlace_aeval t ht hp.ne_zero]
    simp [irreducibleDivisor, (polynomialPlace_ne_inftyPlace t ht p hp).symm]
  rw [ord_aeval_eq_zero_of_ne t ht p hp v hfin hinf]
  simp [irreducibleDivisor, hfin, hinf]

theorem degree_irreducibleDivisor (p : K[X]) (hp : Irreducible p) :
    Divisor.degree (irreducibleDivisor t ht p hp) = 0 := by
  rw [irreducibleDivisor, map_sub, Divisor.degree_single, Divisor.degree_single,
    deg_polynomialPlace, deg_inftyPlace]
  simp

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace
