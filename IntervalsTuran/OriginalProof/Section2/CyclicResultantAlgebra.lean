/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.Tactic

/-! # Cyclic resultants and primary kernels

Equality of all positive root power sums determines the product of one minus
each root. An even monic integral polynomial gives the corresponding cyclic
resultant. Finite primary subgroups have the exact prime-power cardinality.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.CyclicResultantAlgebra

section Primary

variable {H : Type*} [AddCommGroup H] [Finite H] (ℓ : ℕ) [hℓ : Fact ℓ.Prime]

omit [Finite H] hℓ in
theorem mem_primaryComponent_iff (x : H) :
    x ∈ AddCommGroup.primaryComponent H ℓ ↔ ∃ m : ℕ, ℓ ^ m • x = 0 :=
  AddCommMonoid.mem_primaryComponent

theorem natCard_primaryComponent_eq_pow :
    Nat.card (AddCommGroup.primaryComponent H ℓ) =
      ℓ ^ (Nat.card (AddCommGroup.primaryComponent H ℓ)).factorization ℓ := by
  classical
  set S := AddCommGroup.primaryComponent H ℓ with hS
  haveI : Fintype S := Fintype.ofFinite S
  have hS0 : Nat.card S ≠ 0 := Nat.card_pos.ne'
  apply Nat.eq_pow_of_factorization_eq_single hS0
  ext r
  rw [Finsupp.single_apply]
  by_cases hr : ℓ = r
  · subst hr; simp
  · rw [if_neg hr]
    by_cases hrp : r.Prime
    · apply Nat.factorization_eq_zero_of_not_dvd
      intro hdvd
      haveI := Fact.mk hrp
      have hdvd' : r ∣ Fintype.card S := by rwa [Fintype.card_eq_nat_card]
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card r hdvd'
      obtain ⟨m, hm⟩ := (mem_primaryComponent_iff ℓ (x : H)).mp x.2
      have h1 : addOrderOf x ∣ ℓ ^ m := by
        rw [addOrderOf_dvd_iff_nsmul_eq_zero]
        apply Subtype.ext
        simpa using hm
      rw [hx] at h1
      have := (Nat.prime_dvd_prime_iff_eq hrp hℓ.out).mp (hrp.dvd_of_dvd_pow h1)
      exact hr this.symm
    · exact Nat.factorization_eq_zero_of_not_prime _ hrp

theorem not_dvd_natCard_quotient :
    ¬ ℓ ∣ Nat.card (H ⧸ AddCommGroup.primaryComponent H ℓ) := by
  classical
  set S := AddCommGroup.primaryComponent H ℓ with hS
  haveI : Fintype (H ⧸ S) := Fintype.ofFinite _
  intro hdvd
  have hdvd' : ℓ ∣ Fintype.card (H ⧸ S) := by rwa [Fintype.card_eq_nat_card]
  obtain ⟨y, hy⟩ := exists_prime_addOrderOf_dvd_card ℓ hdvd'
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y

  have h1 : ((ℓ • x : H) : H ⧸ S) = 0 := by
    rw [QuotientAddGroup.mk_nsmul, ← hy, addOrderOf_nsmul_eq_zero]
  have h2 : ℓ • x ∈ S := (QuotientAddGroup.eq_zero_iff _).mp h1
  obtain ⟨m, hm⟩ := (mem_primaryComponent_iff ℓ (ℓ • x)).mp h2
  have h3 : x ∈ S := by
    rw [hS, mem_primaryComponent_iff]
    exact ⟨m + 1, by rw [pow_succ, mul_nsmul']; exact hm⟩
  have h4 : ((x : H) : H ⧸ S) = 0 := (QuotientAddGroup.eq_zero_iff _).mpr h3
  have h5 : addOrderOf ((x : H) : H ⧸ S) = 1 := by rw [h4, addOrderOf_zero]
  rw [hy] at h5
  exact hℓ.out.one_lt.ne' h5

theorem natCard_primaryComponent :
    Nat.card (AddCommGroup.primaryComponent H ℓ) = ℓ ^ (Nat.card H).factorization ℓ := by
  set S := AddCommGroup.primaryComponent H ℓ with hS
  have hcard := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
  have hq0 : Nat.card (H ⧸ S) ≠ 0 := Nat.card_pos.ne'
  have hs0 : Nat.card S ≠ 0 := Nat.card_pos.ne'
  have hfac : (Nat.card H).factorization ℓ = (Nat.card S).factorization ℓ := by
    rw [hcard, Nat.factorization_mul hq0 hs0, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (not_dvd_natCard_quotient ℓ), zero_add]
  rw [hfac]
  exact natCard_primaryComponent_eq_pow ℓ

end Primary

section Series

open PowerSeries

def E (f : ℂ⟦X⟧) : ℂ⟦X⟧ := X * PowerSeries.derivative f

theorem coeff_E (f : ℂ⟦X⟧) (n : ℕ) : coeff n (E f) = (n : ℂ) * coeff n f := by
  cases n with
  | zero => simp [E, coeff_zero_X_mul]
  | succ m =>
    rw [E, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem E_one : E 1 = 0 := by
  ext n; simp [coeff_E]

theorem E_mul (f g : ℂ⟦X⟧) : E (f * g) = E f * g + f * E g := by
  simp only [E, Derivation.leibniz, smul_eq_mul]
  ring

theorem E_multiset_prod (s : Multiset ℂ) (f M : ℂ → ℂ⟦X⟧) (h : ∀ z, E (f z) = f z * M z) :
    E (s.map f).prod = (s.map f).prod * (s.map M).sum := by
  induction s using Multiset.induction with
  | empty => simp [E_one]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, E_mul, ih, h a]
    ring

def geomTail (a : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun r => if r = 0 then 0 else a ^ r

theorem coeff_geomTail (a : ℂ) (r : ℕ) :
    coeff r (geomTail a) = if r = 0 then 0 else a ^ r := by
  rw [geomTail, coeff_mk]

theorem E_linear (a : ℂ) : E (1 - C a * X) = (1 - C a * X) * (-geomTail a) := by
  ext n
  rw [coeff_E, mul_neg, map_neg, map_sub, coeff_one, coeff_C_mul, coeff_X, sub_mul, one_mul,
    map_sub, mul_assoc, coeff_C_mul, coeff_geomTail]
  rcases n with _ | m
  · simp
  · rw [coeff_succ_X_mul, coeff_geomTail]
    rcases m with _ | m
    · simp
    · have e1 : (m + 1 + 1 = 0) = False := eq_false (by omega)
      have e2 : (m + 1 + 1 = 1) = False := eq_false (by omega)
      have e3 : (m + 1 = 0) = False := eq_false (by omega)
      simp only [e1, e2, e3, if_false]
      ring

theorem coeff_mul_range (f M : ℂ⟦X⟧) (n : ℕ) :
    coeff n (f * M) = ∑ r ∈ Finset.range (n + 1), coeff r f * coeff (n - r) M := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem eq_of_E_eq (f g M : ℂ⟦X⟧) (hf : E f = f * M) (hg : E g = g * M)
    (h0 : coeff 0 f = coeff 0 g) (hf0 : coeff 0 f ≠ 0) : f = g := by
  have hM0 : coeff 0 M = 0 := by
    have := congrArg (coeff 0) hf
    rw [coeff_E, Nat.cast_zero, zero_mul, coeff_mul_range, Finset.sum_range_one,
      Nat.sub_zero] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hf0
  have hrec : ∀ (u : ℂ⟦X⟧), E u = u * M → ∀ n : ℕ,
      (n : ℂ) * coeff n u = ∑ r ∈ Finset.range n, coeff r u * coeff (n - r) M := by
    intro u hu n
    have := congrArg (coeff n) hu
    rw [coeff_E, coeff_mul_range, Finset.sum_range_succ, Nat.sub_self, hM0, mul_zero,
      add_zero] at this
    exact this
  ext n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact h0
    · have h1 := hrec f hf n
      have h2 := hrec g hg n
      have h3 : ∑ r ∈ Finset.range n, coeff r f * coeff (n - r) M =
          ∑ r ∈ Finset.range n, coeff r g * coeff (n - r) M :=
        Finset.sum_congr rfl fun r hr => by rw [ih r (Finset.mem_range.mp hr)]
      have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      apply mul_left_cancel₀ hn0
      rw [h1, h3, ← h2]

theorem prod_one_sub_eq_of_powerSum_eq (s t : Multiset ℂ)
    (h : ∀ r : ℕ, 0 < r → (s.map (· ^ r)).sum = (t.map (· ^ r)).sum) :
    (s.map (fun z => 1 - z)).prod = (t.map (fun z => 1 - z)).prod := by

  set fs : ℂ⟦X⟧ := (s.map (fun z => 1 - C z * X)).prod with hfs
  set ft : ℂ⟦X⟧ := (t.map (fun z => 1 - C z * X)).prod with hft
  have hEs : E fs = fs * (s.map (fun z => -geomTail z)).sum :=
    E_multiset_prod s _ _ E_linear
  have hEt : E ft = ft * (t.map (fun z => -geomTail z)).sum :=
    E_multiset_prod t _ _ E_linear

  have hM : (s.map (fun z => -geomTail z)).sum = (t.map (fun z => -geomTail z)).sum := by
    ext r
    rw [map_multiset_sum, map_multiset_sum, Multiset.map_map, Multiset.map_map]
    simp only [Function.comp_def, map_neg, coeff_geomTail]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · simp
    · simp only [hr.ne', if_false, Multiset.sum_map_neg]
      rw [h r hr]

  have h0s : coeff 0 fs = 1 := by
    rw [hfs, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_multiset_prod, Multiset.map_map]
    simp
  have h0t : coeff 0 ft = 1 := by
    rw [hft, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_multiset_prod, Multiset.map_map]
    simp
  have heq : fs = ft := eq_of_E_eq fs ft _ hEs (by rw [hM]; exact hEt) (by rw [h0s, h0t])
    (by rw [h0s]; exact one_ne_zero)

  have hcoe : ∀ u : Multiset ℂ, ((u.map (fun z => (1 - Polynomial.C z * Polynomial.X :
      Polynomial ℂ))).prod : ℂ⟦X⟧) = (u.map (fun z => 1 - C z * X)).prod := by
    intro u
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_multiset_prod, Multiset.map_map]
    simp only [Function.comp_def, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have hpoly : (s.map (fun z => (1 - Polynomial.C z * Polynomial.X : Polynomial ℂ))).prod =
      (t.map (fun z => (1 - Polynomial.C z * Polynomial.X : Polynomial ℂ))).prod := by
    apply Polynomial.coe_inj.mp
    rw [hcoe, hcoe, ← hfs, ← hft, heq]
  have hev := congrArg (Polynomial.eval 1) hpoly
  rw [Polynomial.eval_multiset_prod, Polynomial.eval_multiset_prod, Multiset.map_map,
    Multiset.map_map] at hev
  simpa [Function.comp_def] using hev

end Series

section Resultant

open Polynomial

theorem resultant_X_pow_sub_one_eq_prod (P : ℤ[X]) (hP : P.Monic) (heven : Even P.natDegree)
    (n : ℕ) :
    (((X ^ n - 1 : ℤ[X]).resultant P : ℤ) : ℂ) =
      ((P.map (Int.castRingHom ℂ)).roots.map (fun z => 1 - z ^ n)).prod := by
  set G : ℤ[X] := X ^ n - 1 with hG
  set Pc : ℂ[X] := P.map (Int.castRingHom ℂ) with hPc
  have hGdeg : G.natDegree = n := by
    rw [hG, ← C_1, natDegree_X_pow_sub_C]
  have hGc : G.map (Int.castRingHom ℂ) = X ^ n - 1 := by
    rw [hG, Polynomial.map_sub, Polynomial.map_pow, map_X, Polynomial.map_one]
  have hGcdeg : (X ^ n - 1 : ℂ[X]).natDegree = n := by
    rw [← C_1, natDegree_X_pow_sub_C]
  have hPcm : Pc.Monic := hP.map _
  have hPcdeg : Pc.natDegree = P.natDegree := hP.natDegree_map _

  have h1 : (((G.resultant P : ℤ)) : ℂ) = (X ^ n - 1 : ℂ[X]).resultant Pc n P.natDegree := by
    show (Int.castRingHom ℂ) (G.resultant P G.natDegree P.natDegree) = _
    rw [← resultant_map_map, hGc, hGdeg]

  have h2 : (X ^ n - 1 : ℂ[X]).resultant Pc n P.natDegree =
      Pc.resultant (X ^ n - 1) Pc.natDegree n := by
    rw [resultant_comm, hPcdeg, Even.neg_one_pow (heven.mul_left n), one_mul]
  have h3 : Pc.resultant (X ^ n - 1) Pc.natDegree n = (Pc.roots.map (fun z => z ^ n - 1)).prod := by
    rw [resultant_eq_prod_eval Pc (X ^ n - 1) n hGcdeg.le (IsAlgClosed.splits Pc), hPcm.leadingCoeff,
      one_pow, one_mul]
    simp
  have h4 : (Pc.roots.map (fun z => z ^ n - 1)).prod = (Pc.roots.map (fun z => 1 - z ^ n)).prod := by
    have hcard : Multiset.card Pc.roots = P.natDegree := by
      rw [IsAlgClosed.card_roots_eq_natDegree, hPcdeg]
    have : Pc.roots.map (fun z => z ^ n - 1) = (Pc.roots.map (fun z => 1 - z ^ n)).map Neg.neg := by
      rw [Multiset.map_map]; congr 1; funext z; simp
    rw [this, Multiset.prod_map_neg, Multiset.card_map, hcard, Even.neg_one_pow heven, one_mul]
  rw [h1, h2, h3, h4]

end Resultant

section Kernel

variable {M : Type*} [AddCommGroup M] (T : M →+ M) (n : ℕ)

theorem mem_ker_aeval_X_pow_sub_one_iff (c : M) :
    c ∈ (Polynomial.aeval (R := ℤ) T.toIntLinearMap
        (Polynomial.X ^ n - 1 : Polynomial ℤ)).toAddMonoidHom.ker ↔
      c ∈ Function.fixedPoints (⇑T)^[n] := by
  rw [AddMonoidHom.mem_ker, LinearMap.toAddMonoidHom_coe, map_sub, Polynomial.aeval_X_pow,
    map_one, LinearMap.sub_apply, Module.End.one_apply, Module.End.pow_apply,
    AddMonoidHom.coe_toIntLinearMap, sub_eq_zero, Function.mem_fixedPoints, Function.IsFixedPt]

def kerEquivFixedPoints :
    (Polynomial.aeval (R := ℤ) T.toIntLinearMap
        (Polynomial.X ^ n - 1 : Polynomial ℤ)).toAddMonoidHom.ker ≃
      Function.fixedPoints (⇑T)^[n] :=
  Equiv.subtypeEquivRight (mem_ker_aeval_X_pow_sub_one_iff T n)

end Kernel

end IntervalsTuran.OriginalProof.Section2.CyclicResultantAlgebra
