/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/arithmetic/upstream/.
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.Tactic

/-! # Monic reciprocal polynomial and closed-point power sums

Formal differentiation of the proved effective-divisor zeta identity converts
the effective-divisor recurrence into power sums of roots of the reciprocal
monic integral polynomial.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.ZetaRootPowerSums

section Reflect

open Polynomial

variable {R : Type*} [CommRing R]

theorem reflect_reflect (N : ℕ) (f : R[X]) : reflect N (reflect N f) = f := by
  ext i
  rw [coeff_reflect, coeff_reflect, revAt_invol]

theorem reflect_one_X_sub_C (a : R) : reflect 1 (X - C a) = 1 - C a * X := by
  rw [reflect_sub, ← pow_one (X : R[X]), reflect_monomial, reflect_C, pow_one,
    revAt_le (le_refl 1), Nat.sub_self, pow_zero]

theorem reflect_prod_X_sub_C {ι : Type*} (s : Finset ι) (a : ι → R) :
    reflect s.card (∏ i ∈ s, (X - C (a i))) = ∏ i ∈ s, (1 - C (a i) * X) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj,
      Nat.add_comm, reflect_mul (X - C (a j)) (∏ i ∈ s, (X - C (a i))) (F := 1) (G := s.card)
        (natDegree_X_sub_C_le _) ?_, reflect_one_X_sub_C, ih]
    exact (natDegree_prod_le _ _).trans
      ((Finset.sum_le_sum fun i _ => natDegree_X_sub_C_le (a i)).trans (by simp))

theorem exists_fin_map_eq {S : Type*} {n : ℕ} (s : Multiset S) (hn : Multiset.card s = n) :
    ∃ ρ : Fin n → S, Finset.univ.val.map ρ = s := by
  have hl : (s.toList : Multiset S) = s := s.coe_toList
  have hlen : s.toList.length = n := by rw [Multiset.length_toList, hn]
  subst hlen
  exact ⟨s.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, hl]⟩

end Reflect

section Series

open PowerSeries

noncomputable def E (f : ℂ⟦X⟧) : ℂ⟦X⟧ := X * PowerSeries.derivative f

theorem coeff_E (f : ℂ⟦X⟧) (n : ℕ) : coeff n (E f) = (n : ℂ) * coeff n f := by
  cases n with
  | zero => simp [E, coeff_zero_X_mul]
  | succ m =>
    rw [E, coeff_succ_X_mul, coeff_derivative]
    push_cast
    ring

theorem E_mul (f g : ℂ⟦X⟧) : E (f * g) = E f * g + f * E g := by
  simp only [E, Derivation.leibniz, smul_eq_mul]
  ring

theorem E_prod {ι : Type*} (s : Finset ι) (f M : ι → ℂ⟦X⟧)
    (h : ∀ i ∈ s, E (f i) = f i * M i) :
    E (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, M i := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext n
    simp [coeff_E]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, E_mul,
      ih (fun i hi => h i (Finset.mem_insert_of_mem hi)), h a (Finset.mem_insert_self a s)]
    ring

noncomputable def geomTail (a : ℂ) : ℂ⟦X⟧ := PowerSeries.mk fun r => if r = 0 then 0 else a ^ r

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

theorem series_core {m : ℕ} (q : ℂ) (α : Fin m → ℂ) (A N : ℕ → ℂ)
    (hZ : (1 - X) * (1 - C q * X) * PowerSeries.mk A = ∏ i, (1 - C (α i) * X))
    (hB : ∀ n : ℕ, (n : ℂ) * A n = ∑ r ∈ Finset.range (n + 1), N r * A (n - r)) :
    ∀ r : ℕ, 1 ≤ r → N r = q ^ r + 1 - ∑ i, α i ^ r := by
  classical
  set Z : ℂ⟦X⟧ := PowerSeries.mk A with hZdef
  set Nc : ℂ⟦X⟧ := PowerSeries.mk N with hNdef
  set U : ℂ⟦X⟧ := (1 - X) * (1 - C q * X) with hUdef
  set P : ℂ⟦X⟧ := ∏ i, (1 - C (α i) * X) with hPdef

  have hEZ : E Z = Z * Nc := by
    ext n
    rw [coeff_E, mul_comm Z, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [hZdef, hNdef, coeff_mk]
    exact hB n

  have hEU : E U = U * (-geomTail 1 + -geomTail q) := by
    have h1 : E (1 - X) = (1 - X) * (-geomTail 1) := by
      simpa using E_linear 1
    rw [hUdef, E_mul, h1, E_linear q]
    ring

  have hEP : E P = P * ∑ i, (-geomTail (α i)) :=
    E_prod Finset.univ (fun i => 1 - C (α i) * X) (fun i => -geomTail (α i))
      (fun i _ => E_linear (α i))

  have hP0 : P ≠ 0 := by
    intro h
    have := congrArg (constantCoeff (R := ℂ)) h
    rw [hPdef, map_prod] at this
    simp at this

  have hkey : P * (-geomTail 1 + -geomTail q + Nc) = P * ∑ i, (-geomTail (α i)) := by
    rw [← hEP, ← hZ, E_mul, hEU, hEZ]
    ring
  have hNc : Nc = geomTail 1 + geomTail q - ∑ i, geomTail (α i) := by
    have := mul_left_cancel₀ hP0 hkey
    rw [Finset.sum_neg_distrib] at this
    linear_combination this
  intro r hr
  have hr0 : r ≠ 0 := by omega
  have := congrArg (coeff r) hNc
  rw [hNdef, coeff_mk, map_sub, map_add, map_sum, coeff_geomTail, coeff_geomTail] at this
  simp only [coeff_geomTail, hr0, if_false, one_pow] at this
  rw [this]
  ring

end Series

section Core

open Polynomial

theorem core (g q : ℕ) (A N : ℕ → ℕ) (hN0 : N 0 = 0) (L : ℤ[X])
    (hLdeg : L.natDegree ≤ 2 * g) (hL0 : L.coeff 0 = 1)
    (hLfe : ∀ i ≤ 2 * g, L.coeff (2 * g - i) * (q : ℤ) ^ i = (q : ℤ) ^ g * L.coeff i)
    (hLZ : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℤ) * PowerSeries.X) *
        PowerSeries.mk (fun n : ℕ => (A n : ℤ)) = (L : PowerSeries ℤ))
    (hB : ∀ n, n * A n = ∑ r ∈ Finset.Icc 1 n, N r * A (n - r)) :
    ∃ P : ℤ[X], P.Monic ∧ P.natDegree = 2 * g ∧ P.coeff 0 = (q : ℤ) ^ g ∧
      ∀ r : ℕ, 1 ≤ r → ((N r : ℕ) : ℂ) = (q : ℂ) ^ r + 1 -
        (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum) := by
  classical

  set P : ℤ[X] := L.reflect (2 * g) with hPdef
  have hPcoeff : ∀ i, P.coeff i = L.coeff (revAt (2 * g) i) := fun i => coeff_reflect _ _ _
  have hPtop : P.coeff (2 * g) = 1 := by
    rw [hPcoeff, revAt_le le_rfl, Nat.sub_self, hL0]
  have hPle : P.natDegree ≤ 2 * g := by
    refine (natDegree_le_iff_coeff_eq_zero).mpr fun i hi => ?_
    rw [hPcoeff, revAt_eq_self_of_lt hi]
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hLdeg hi)
  have hPnat : P.natDegree = 2 * g :=
    natDegree_eq_of_le_of_coeff_ne_zero hPle (by rw [hPtop]; exact one_ne_zero)
  have hPmonic : P.Monic := by
    rw [Monic, leadingCoeff, hPnat, hPtop]
  have hP0 : P.coeff 0 = (q : ℤ) ^ g := by
    rw [hPcoeff, revAt_le (Nat.zero_le _), Nat.sub_zero]
    have h := hLfe 0 (Nat.zero_le _)
    rw [Nat.sub_zero, pow_zero, mul_one, hL0, mul_one] at h
    exact h
  refine ⟨P, hPmonic, hPnat, hP0, ?_⟩

  set Pc : ℂ[X] := P.map (Int.castRingHom ℂ) with hPcdef
  have hPcm : Pc.Monic := hPmonic.map _
  have hPcnat : Pc.natDegree = 2 * g := by rw [hPcdef, hPmonic.natDegree_map, hPnat]
  have hcard : Multiset.card Pc.roots = 2 * g :=
    (IsAlgClosed.card_roots_eq_natDegree).trans hPcnat
  obtain ⟨ρ, hρ⟩ := exists_fin_map_eq Pc.roots hcard
  have hPcprod : Pc = ∏ i, (X - C (ρ i)) := by
    have h := prod_multiset_X_sub_C_of_monic_of_roots_card_eq hPcm (hcard.trans hPcnat.symm)
    rw [← hρ, Multiset.map_map, Function.comp_def, Finset.prod_map_val] at h
    exact h.symm

  set Lc : ℂ[X] := L.map (Int.castRingHom ℂ) with hLcdef
  have hLcfac : Lc = ∏ i, (1 - C (ρ i) * X) := by
    have h1 : L = P.reflect (2 * g) := by rw [hPdef, reflect_reflect]
    have h2 : (Finset.univ : Finset (Fin (2 * g))).card = 2 * g := by
      rw [Finset.card_univ, Fintype.card_fin]
    have h3 := reflect_prod_X_sub_C (Finset.univ : Finset (Fin (2 * g))) ρ
    rw [h2] at h3
    rw [hLcdef, h1, ← reflect_map, ← hPcdef, hPcprod, h3]

  have hcoe : ((∏ i, (1 - C (ρ i) * X) : ℂ[X]) : PowerSeries ℂ)
      = ∏ i, (1 - PowerSeries.C (ρ i) * PowerSeries.X) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod]
    simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X]
  have hmk : PowerSeries.map (Int.castRingHom ℂ) (PowerSeries.mk fun n : ℕ => (A n : ℤ))
      = PowerSeries.mk fun n : ℕ => ((A n : ℕ) : ℂ) := by
    ext n
    simp [PowerSeries.coeff_map]
  have hZ : (1 - PowerSeries.X) * (1 - PowerSeries.C (q : ℂ) * PowerSeries.X) *
      PowerSeries.mk (fun n : ℕ => ((A n : ℕ) : ℂ))
        = ∏ i, (1 - PowerSeries.C (ρ i) * PowerSeries.X) := by
    have h := congrArg (PowerSeries.map (Int.castRingHom ℂ)) hLZ
    rw [← Polynomial.polynomial_map_coe, ← hLcdef, hLcfac, hcoe, map_mul, map_mul, map_sub,
      map_sub, map_one, map_mul, PowerSeries.map_C, PowerSeries.map_X, hmk, eq_intCast,
      Int.cast_natCast] at h
    exact h

  have hBc : ∀ n : ℕ, (n : ℂ) * ((A n : ℕ) : ℂ)
      = ∑ r ∈ Finset.range (n + 1), ((N r : ℕ) : ℂ) * ((A (n - r) : ℕ) : ℂ) := by
    intro n
    have h := congrArg (Nat.cast : ℕ → ℂ) (hB n)
    push_cast at h
    rw [h, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (show 0 < n + 1 by omega), hN0]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    rw [Finset.Ico_add_one_right_eq_Icc]
  have hmain := series_core (q : ℂ) ρ (fun n => ((A n : ℕ) : ℂ)) (fun r => ((N r : ℕ) : ℂ)) hZ hBc

  intro r hr
  have hsum : ((Pc.roots.map fun z => z ^ r).sum) = ∑ i, ρ i ^ r := by
    rw [← hρ, Multiset.map_map, Function.comp_def, Finset.sum_map_val]
  rw [hsum]
  exact hmain r hr

end Core

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.ZetaRootPowerSums
