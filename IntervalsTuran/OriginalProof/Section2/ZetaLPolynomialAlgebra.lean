/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Tactic

/-! # The L-polynomial identity from the actual counting relations

A formal-power-series argument constructs an integral polynomial of degree at
most 2g and proves its coefficient functional equation from the Riemann–Roch
counting relations. Geometry is supplied separately by the native divisor
spaces and finite Picard group.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.LPolynomial

open Polynomial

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

theorem reflect_comp_eq (q : ℤ) (g' : ℕ) (P : ℤ[X]) (hP : P.natDegree ≤ 2 * g')
    (H3 : ∀ n, n ≤ 2 * g' → q ^ g' * P.coeff n = q ^ n * P.coeff (2 * g' - n)) :
    (reflect (2 * g') P).comp (C q * X) = C (q ^ g') * P := by
  ext n
  rw [comp_C_mul_X_coeff, coeff_reflect, coeff_C_mul]
  by_cases hn : n ≤ 2 * g'
  · rw [revAt_le hn, mul_comm, ← H3 n hn]
  · push Not at hn
    have h1 : (revAt (2 * g')) n = n := by
      change (if n ≤ 2 * g' then 2 * g' - n else n) = n
      exact if_neg (Nat.not_le.mpr hn)
    rw [h1, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hn), zero_mul, mul_zero]

theorem lpoly_of_counts (q h : ℤ) (hq1 : q - 1 ≠ 0) (g : ℕ) (A T : ℕ → ℤ)
    (H1 : ∀ n, (q - 1) * A n + h = T n)
    (H2 : ∀ n, 2 * g ≤ n + 1 → T n = h * q ^ (n + 1 - g))
    (H3 : ∀ n, n + 2 ≤ 2 * g → q ^ (g - 1) * T n = q ^ n * T (2 * g - 2 - n))
    (H4 : A 0 = 1) :
    ∃ L : Polynomial ℤ, L.natDegree ≤ 2 * g ∧ L.coeff 0 = 1 ∧
      (∀ i ≤ 2 * g, L.coeff (2 * g - i) * q ^ i = q ^ g * L.coeff i) ∧
      (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.mk A =
        (L : PowerSeries ℤ) := by

  set W : PowerSeries ℤ :=
    (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) * PowerSeries.mk A with hW
  have hZ : PowerSeries.C (q - 1) * PowerSeries.mk A =
      PowerSeries.mk T - PowerSeries.C h * geom 1 := by
    ext n
    rw [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_C_mul]
    simp [geom, ← H1 n]
  have hg1 : (1 - PowerSeries.X) * geom 1 = 1 := by simpa using one_sub_mul_geom 1
  have hgq := one_sub_mul_geom q
  have hW0 : PowerSeries.coeff 0 W = 1 := by
    simp [hW, PowerSeries.coeff_zero_eq_constantCoeff_apply, H4]
  rcases Nat.eq_zero_or_pos g with hg0 | hgpos
  ·
    subst hg0
    have hT : PowerSeries.mk T = PowerSeries.C h * PowerSeries.C q * geom q := by
      ext n
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul]
      simp [geom, H2 n (by omega), pow_succ, mul_comm, mul_left_comm]
    have hW1 : PowerSeries.C (q - 1) * W = PowerSeries.C (q - 1) * PowerSeries.C h := by
      rw [hW]
      linear_combination (norm := skip)
        ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) * hZ +
        ((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X)) * hT +
        (PowerSeries.C h * PowerSeries.C q * (1 - PowerSeries.X)) * hgq -
        (PowerSeries.C h * (1 - PowerSeries.C q * PowerSeries.X)) * hg1
      simp only [map_sub, map_one]
      ring
    have hW2 : W = PowerSeries.C h := by
      ext n
      have h1 := congrArg (PowerSeries.coeff n) hW1
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h1
      exact mul_left_cancel₀ hq1 h1
    have hh : h = 1 := by
      have := hW0
      rwa [hW2, PowerSeries.coeff_zero_C] at this
    refine ⟨1, by simp, by simp, fun i hi => ?_, ?_⟩
    · obtain rfl : i = 0 := by omega
      simp
    · rw [hW2, hh]; simp
  ·
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩

    set P : ℤ[X] := PowerSeries.trunc (2 * g' + 1) (PowerSeries.mk T) with hPdef
    have hPcoeff : ∀ n, P.coeff n = if n < 2 * g' + 1 then T n else 0 := fun n => by
      rw [hPdef, PowerSeries.coeff_trunc, PowerSeries.coeff_mk]
    have hPdeg : P.natDegree ≤ 2 * g' :=
      Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)
    set a : ℤ := h * q ^ (g' + 1) with ha
    have hT : PowerSeries.mk T =
        (P : PowerSeries ℤ) + PowerSeries.X ^ (2 * g' + 1) * (PowerSeries.C a * geom q) := by
      ext n
      rw [map_add, Polynomial.coeff_coe, hPcoeff, PowerSeries.coeff_X_pow_mul',
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
      by_cases hn : n < 2 * g' + 1
      · rw [if_pos hn, if_neg (by omega), add_zero]
      · rw [if_neg hn, if_pos (by omega), zero_add, H2 n (by omega), ha, geom,
          PowerSeries.coeff_mk, mul_assoc, ← pow_add]
        congr 2
        omega

    set Up : ℤ[X] := C 1 * X ^ 0 + C (-(q + 1)) * X ^ 1 + C q * X ^ 2 with hUp
    set R : ℤ[X] := C a * X ^ (2 * g' + 1) + C (-a) * X ^ (2 * g' + 2) + C (-h) * X ^ 0 +
      C (h * q) * X ^ 1 with hR
    set M : ℤ[X] := Up * P + R with hM
    have hUpc :
        (Up : PowerSeries ℤ) = (1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X) := by
      simp only [hUp, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X]
      simp only [map_neg, map_add, map_one]
      ring
    have hRc : (R : PowerSeries ℤ) = PowerSeries.C a * PowerSeries.X ^ (2 * g' + 1) -
        PowerSeries.C a * PowerSeries.X ^ (2 * g' + 2) - PowerSeries.C h +
        PowerSeries.C h * PowerSeries.C q * PowerSeries.X := by
      simp only [hR, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
        Polynomial.coe_X]
      simp only [map_neg, map_mul]
      ring
    have hMW : (M : PowerSeries ℤ) = PowerSeries.C (q - 1) * W := by
      rw [hM, Polynomial.coe_add, Polynomial.coe_mul, hUpc, hRc, hW]
      linear_combination (norm := skip)
        (-((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X))) * hZ +
        (-((1 - PowerSeries.X) * (1 - PowerSeries.C q * PowerSeries.X))) * hT +
        (-(PowerSeries.C a * (1 - PowerSeries.X) * PowerSeries.X ^ (2 * g' + 1))) * hgq +
        (PowerSeries.C h * (1 - PowerSeries.C q * PowerSeries.X)) * hg1
      simp only [map_sub, map_one]
      ring

    have hUpdeg : Up.natDegree ≤ 2 := by
      rw [hUp]
      refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · exact natDegree_C_mul_X_pow_le _ _
    have hRdeg : R.natDegree ≤ 2 * g' + 2 := by
      rw [hR]
      refine natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le ?_ ?_) ?_) ?_
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · exact natDegree_C_mul_X_pow_le _ _
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
      · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    have hMdeg : M.natDegree ≤ 2 * g' + 2 := by
      rw [hM]
      refine natDegree_add_le_of_degree_le (natDegree_mul_le.trans ?_) hRdeg
      omega
    have hWcoeff : ∀ n, 2 * g' + 2 < n → PowerSeries.coeff n W = 0 := by
      intro n hn
      have h1 : PowerSeries.coeff n (M : PowerSeries ℤ) = 0 := by
        rw [Polynomial.coeff_coe]
        exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hMdeg hn)
      rw [hMW, PowerSeries.coeff_C_mul] at h1
      exact (mul_eq_zero.mp h1).resolve_left hq1
    set L : ℤ[X] := PowerSeries.trunc (2 * g' + 2 + 1) W with hL
    have hLW : (L : PowerSeries ℤ) = W := by
      ext n
      rw [Polynomial.coeff_coe, hL, PowerSeries.coeff_trunc]
      split_ifs with hn
      · rfl
      · exact (hWcoeff n (by omega)).symm
    have hML : M = C (q - 1) * L := by
      rw [← Polynomial.coe_inj, hMW, Polynomial.coe_mul, Polynomial.coe_C, hLW]
    have hMLc : ∀ n, M.coeff n = (q - 1) * L.coeff n := fun n => by
      rw [hML, coeff_C_mul]

    have hP3 : (reflect (2 * g') P).comp (C q * X) = C (q ^ g') * P := by
      refine reflect_comp_eq q g' P hPdeg fun n hn => ?_
      rw [hPcoeff, hPcoeff, if_pos (by omega), if_pos (by omega)]
      have := H3 n (by omega)
      rwa [show g' + 1 - 1 = g' by omega, show 2 * (g' + 1) - 2 - n = 2 * g' - n by omega]
        at this
    have hρ : (reflect (2 * g' + 2) M).comp (C q * X) = C (q ^ (g' + 1)) * M := by
      have hrefl : reflect (2 * g' + 2) M =
          reflect 2 Up * reflect (2 * g') P + reflect (2 * g' + 2) R := by
        rw [hM, reflect_add, show 2 * g' + 2 = 2 + 2 * g' by ring, reflect_mul Up P hUpdeg hPdeg]
      have hUr : reflect 2 Up = C 1 * X ^ 2 + C (-(q + 1)) * X ^ 1 + C q * X ^ 0 := by
        rw [hUp, reflect_add, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
          reflect_C_mul_X_pow, revAt_le (by omega), revAt_le (by omega), revAt_le (by omega)]
      have hRr : reflect (2 * g' + 2) R = C a * X ^ 1 + C (-a) * X ^ 0 +
          C (-h) * X ^ (2 * g' + 2) + C (h * q) * X ^ (2 * g' + 1) := by
        rw [hR, reflect_add, reflect_add, reflect_add, reflect_C_mul_X_pow, reflect_C_mul_X_pow,
          reflect_C_mul_X_pow, reflect_C_mul_X_pow, revAt_le (by omega), revAt_le (by omega),
          revAt_le (by omega), revAt_le (by omega)]
        congr 3 <;> [congr 2; skip] <;> [omega; congr 2] ; omega
      rw [hrefl, add_comp, mul_comp, hP3, hUr, hRr]
      simp only [add_comp, mul_comp, C_comp, pow_comp, X_comp]
      rw [hM, hUp, hR, ha]
      simp only [map_neg, map_add, map_one, map_mul, map_pow]
      ring
    have hFEM : ∀ i ≤ 2 * g' + 2,
        M.coeff (2 * g' + 2 - i) * q ^ i = q ^ (g' + 1) * M.coeff i := by
      intro i hi
      have := congrArg (fun f : ℤ[X] => f.coeff i) hρ
      simp only [comp_C_mul_X_coeff, coeff_reflect, coeff_C_mul, revAt_le hi] at this
      exact this
    refine ⟨L, ?_, ?_, ?_, ?_⟩
    · rw [show 2 * (g' + 1) = 2 * g' + 2 by ring]
      exact Nat.lt_succ_iff.mp (PowerSeries.natDegree_trunc_lt _ _)
    · rw [hL, PowerSeries.coeff_trunc, if_pos (by omega), hW0]
    · intro i hi
      have h1 := hFEM i (by omega)
      rw [hMLc, hMLc, show 2 * g' + 2 - i = 2 * (g' + 1) - i by omega] at h1
      refine mul_left_cancel₀ hq1 ?_
      linear_combination h1
    · exact hLW.symm


end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.LPolynomial
