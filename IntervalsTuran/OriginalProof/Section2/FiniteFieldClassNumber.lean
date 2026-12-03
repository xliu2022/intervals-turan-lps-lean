/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FiniteFieldLPolynomial

/-! # The class number of the native finite-constant curve

The proved native linear-system count and Riemann–Roch determine the
geometric tail of the effective-divisor series. Evaluating its genuine
numerator at one then gives the cardinality of the original Picard group.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial
open scoped IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ClassNumberAlgebra

def geom (r : ℤ) : PowerSeries ℤ := PowerSeries.mk fun n => r ^ n

theorem one_sub_mul_geom (r : ℤ) :
    (1 - PowerSeries.C r * PowerSeries.X) * geom r = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul]
  cases n with
  | zero => simp [geom]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp [geom, pow_succ, mul_comm]

theorem mk_eq_head_add_tail (a : ℕ → ℤ) (N : ℕ) :
    PowerSeries.mk a =
      ((∑ n ∈ Finset.range N, C (a n) * X ^ n : ℤ[X]) : PowerSeries ℤ) +
        PowerSeries.X ^ N * PowerSeries.mk (fun m => a (N + m)) := by
  ext n
  rw [PowerSeries.coeff_mk, map_add, Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul',
    Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hn : n < N
  · rw [Finset.sum_eq_single n (fun b _ hb => if_neg (Ne.symm hb)) (fun h => absurd
      (Finset.mem_range.mpr hn) h), if_pos rfl, if_neg (not_le.mpr hn), add_zero]
  · push Not at hn
    rw [Finset.sum_eq_zero (fun b hb => if_neg (by
        have := Finset.mem_range.mp hb; omega)), zero_add, if_pos hn, PowerSeries.coeff_mk,
      Nat.add_sub_cancel' hn]

theorem eval_one_eq (q h : ℤ) (hq1 : q - 1 ≠ 0) (a : ℕ → ℤ) (N e : ℕ) (L : ℤ[X])
    (hL : (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.mk a =
      (L : PowerSeries ℤ))
    (ha : ∀ m : ℕ, (q - 1) * a (N + m) = h * (q ^ (e + m) - 1)) :
    L.eval 1 = h := by

  have hT : PowerSeries.C (q - 1) * PowerSeries.mk (fun m => a (N + m)) =
      PowerSeries.C h * (PowerSeries.C (q ^ e) * geom q - geom 1) := by
    ext m
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, map_sub,
      PowerSeries.coeff_C_mul]
    simp only [geom, PowerSeries.coeff_mk, one_pow, ha m, pow_add]
  have hgq := one_sub_mul_geom q
  have hg1 : (1 - PowerSeries.X) * geom 1 = 1 := by simpa using one_sub_mul_geom 1
  have hZ := mk_eq_head_add_tail a N
  set A : ℤ[X] := ∑ n ∈ Finset.range N, C (a n) * X ^ n with hA

  set R : ℤ[X] := C (q - 1) * ((1 - X) * (1 - C q * X)) * A +
    C h * X ^ N * (C (q ^ e) * (1 - X) - (1 - C q * X)) with hR
  have hRcoe : (R : PowerSeries ℤ) =
      PowerSeries.C (q - 1) * ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) *
          (A : PowerSeries ℤ) +
        PowerSeries.C h * PowerSeries.X ^ N *
          (PowerSeries.C (q ^ e) * (1 - PowerSeries.X) -
            (1 - PowerSeries.C q * PowerSeries.X)) := by
    simp only [hR, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_C, Polynomial.coe_X, Polynomial.coe_pow]
  have hPS : ((C (q - 1) * L : ℤ[X]) : PowerSeries ℤ) = (R : PowerSeries ℤ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_C, hRcoe]
    linear_combination (PowerSeries.C (q - 1)) * hL.symm +
      (PowerSeries.C (q - 1) * ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X))) *
        hZ +
      ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.X ^ N) * hT +
      (PowerSeries.C h * PowerSeries.X ^ N * PowerSeries.C (q ^ e) * (1 - PowerSeries.X)) * hgq -
      (PowerSeries.C h * PowerSeries.X ^ N * (1 - PowerSeries.C q * PowerSeries.X)) * hg1
  have hpoly : C (q - 1) * L = R := Polynomial.coe_inj.mp hPS
  have hev := congrArg (Polynomial.eval 1) hpoly
  simp only [hR, eval_mul, eval_C, eval_add, eval_sub, eval_one, eval_X, eval_pow, one_pow,
    mul_one, sub_self, mul_zero, zero_sub] at hev

  have : (q - 1) * (L.eval 1 - h) = 0 := by linear_combination hev
  rcases mul_eq_zero.mp this with h0 | h0
  · exact absurd h0 hq1
  · linear_combination h0

end ClassNumberAlgebra

/-- The value at one of the native effective-divisor zeta numerator is the
cardinality of the native Picard quotient. -/
theorem LPolynomial.eval_one_eq_natCard_pic0_of_exists_transcendental_of_degree_one
    {K F : Type*} [Field K] [Finite K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hC : ConstantsAreBase K F)
    (hD₁ : ∃ D : Divisor K F, Divisor.degree D = 1)
    (L : Polynomial ℤ)
    (hL : (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card K : ℤ) * PowerSeries.X) *
          PowerSeries.mk (fun n : ℕ =>
            (Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} : ℤ)) =
        (L : PowerSeries ℤ)) :
    L.eval 1 = Nat.card (Pic0 K F) := by
  classical
  letI : IsCurveOver K F := isCurveOver_of_perfectField_of_exists_transcendental hfg
  haveI : Nonempty (Place K F) := by
    obtain ⟨x, hx, hfin⟩ := hfg
    exact exists_place_of_perfectField_of_transcendental hx hfin
  letI : Finite (Pic0 K F) := Pic0.finite_of_exists_transcendental K F hfg
  letI : Fintype (Pic0 K F) := Fintype.ofFinite _
  obtain ⟨D₁, hD₁⟩ := hD₁
  have hq1 : (Nat.card K : ℤ) - 1 ≠ 0 := by
    have : 1 < Nat.card K := Finite.one_lt_card
    omega
  apply ClassNumberAlgebra.eval_one_eq (Nat.card K : ℤ) (Nat.card (Pic0 K F)) hq1
    (fun n => (Nat.card (LPolynomial.Eff (K := K) (F := F) n) : ℤ))
    (2 * genusFF K F) (genusFF K F + 1) L hL
  intro m
  have h := LPolynomial.H1 ⟨D₁, hD₁⟩ hC (2 * genusFF K F + m)
  rw [LPolynomial.H2 ⟨D₁, hD₁⟩ hfg hC (2 * genusFF K F + m) (by omega)] at h
  rw [show 2 * genusFF K F + m + 1 - genusFF K F = genusFF K F + 1 + m by omega] at h
  linear_combination h

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
