/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under the Apache License, Version 2.0; see LICENSE.

Source: TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. This is a current-pin split
port of the actual principal-group trace and index arguments.
See external-audit/adapter-v0.8/principal-trace-index/ for full source and patch.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth
public import Mathlib.Dynamics.PeriodicPts.Lemmas
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Tauto

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups
open MulAction Function
open IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth
open scoped IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth

namespace IntervalsTuran.OriginalProof.Section2.PrincipalTraceIndex

theorem S_sq : ModularGroup.S * ModularGroup.S = (-1 : SL(2, ℤ)) := by
  apply Subtype.ext
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simpa using ModularGroup.S_mul_S_eq

theorem ST_pow_three : (ModularGroup.S * ModularGroup.T) ^ 3 = (-1 : SL(2, ℤ)) := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_pow, Matrix.SpecialLinearGroup.coe_mul,
    ModularGroup.coe_S, ModularGroup.coe_T, Matrix.SpecialLinearGroup.coe_neg,
    Matrix.SpecialLinearGroup.coe_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.one_fin_two]

variable (N : ℕ)

theorem sq_dvd_two_sub_trace {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) :
    ((N : ℤ) ^ 2) ∣ 2 - (γ : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  rw [CongruenceSubgroup.Gamma_mem] at hγ
  obtain ⟨ha, hb, hc, hd⟩ := hγ
  have ha' : (N : ℤ) ∣ 1 - (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ 1 N).mp (ha.trans (Int.cast_one (R := ZMod N)).symm)
  have hd' : (N : ℤ) ∣ 1 - (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ 1 N).mp (hd.trans (Int.cast_one (R := ZMod N)).symm)
  have hb' : (N : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  have hc' : (N : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc
  have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    have := Matrix.SpecialLinearGroup.det_coe γ
    rwa [Matrix.det_fin_two] at this
  have key : 2 - (γ : Matrix (Fin 2) (Fin 2) ℤ).trace =
      (1 - (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) * (1 - (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) -
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 := by
    rw [Matrix.trace_fin_two]
    linear_combination (-1 : ℤ) * hdet
  rw [key, sq]
  exact dvd_sub (mul_dvd_mul ha' hd') (mul_dvd_mul hb' hc')

theorem trace_ne (hN : 2 ≤ N) (g : SL(2, ℤ)) (hg : g ∈ Gpm N) :
    (g : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 0 ∧ (g : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 1 ∧
      (g : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ -1 := by
  obtain ⟨γ, hγ, h⟩ := exists_of_mem_Gpm N hg
  have hd := sq_dvd_two_sub_trace N hγ
  have h4 : (4 : ℤ) ≤ (N : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ N := by exact_mod_cast hN
    nlinarith
  have htr : (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 0 ∧ (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 1 ∧
      (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ -1 := by
    refine ⟨fun ht => ?_, fun ht => ?_, fun ht => ?_⟩ <;>
    · rw [ht] at hd
      have := Int.le_of_dvd (by norm_num) hd
      linarith
  rcases h with rfl | rfl
  · exact htr
  · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]
    omega

theorem dvd_index_of_pow_eq (hN : 2 ≤ N) (u : SL(2, ℤ)) (p : ℕ) [Fact p.Prime]
    (hu : u ^ p = -1)
    (htr : (u : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨ (u : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 ∨
      (u : Matrix (Fin 2) (Fin 2) ℤ).trace = -1) :
    p ∣ (Gpm N).index := by
  haveI : NeZero N := ⟨by omega⟩
  haveI : Fintype (orbitRel.Quotient (Subgroup.zpowers u) (SL(2, ℤ) ⧸ Gpm N)) := Fintype.ofFinite _
  have hper : ∀ x : SL(2, ℤ) ⧸ Gpm N, minimalPeriod (u • ·) x = p := by
    intro x
    induction x using QuotientGroup.induction_on with
    | H g =>
      apply minimalPeriod_eq_prime
      · show (u • ·)^[p] (g : SL(2, ℤ) ⧸ Gpm N) = g
        rw [smul_iterate]
        show u ^ p • (g : SL(2, ℤ) ⧸ Gpm N) = g
        rw [hu, MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq]
        rw [show (-1 * g)⁻¹ * g = -1 by
          rw [mul_inv_rev, inv_neg, inv_one, mul_neg_one, neg_mul, inv_mul_cancel]]
        exact neg_one_mem_Gpm N
      · intro hfix
        change u • (g : SL(2, ℤ) ⧸ Gpm N) = g at hfix
        rw [MulAction.Quotient.smul_coe, smul_eq_mul, QuotientGroup.eq, mul_inv_rev,
          ← Subgroup.inv_mem_iff, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, ← mul_assoc,
          conj_mem_Gpm_iff] at hfix
        have h := trace_ne N hN u hfix
        tauto
  rw [Subgroup.index_eq_sum_minimalPeriod (Gpm N) u]
  simp only [hper, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  exact Dvd.intro_left _ rfl

theorem six_dvd_index (hN : 2 ≤ N) : 6 ∣ (Gpm N).index := by
  have h2 : 2 ∣ (Gpm N).index := by
    refine dvd_index_of_pow_eq N hN ModularGroup.S 2 ?_ (Or.inl ?_)
    · rw [sq, S_sq]
    · rw [ModularGroup.coe_S, Matrix.trace_fin_two_of]; norm_num
  have h3 : 3 ∣ (Gpm N).index := by
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    refine dvd_index_of_pow_eq N hN (ModularGroup.S * ModularGroup.T) 3 ST_pow_three (Or.inr (Or.inl ?_))
    rw [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T, Matrix.mul_fin_two,
      Matrix.trace_fin_two_of]
    norm_num
  have : Nat.Coprime 2 3 := by norm_num
  exact this.mul_dvd_of_dvd_of_dvd h2 h3

end IntervalsTuran.OriginalProof.Section2.PrincipalTraceIndex
