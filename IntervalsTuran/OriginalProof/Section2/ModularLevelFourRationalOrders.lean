/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularLevelFourRationalModel
public import IntervalsTuran.OriginalProof.Section2.RationalParameterOrders
public import IntervalsTuran.OriginalProof.Section2.PlaceConstantOrders

/-!
# The two elliptic fibers of the actual level-four rational model

The three poles are at 0, 1 and infinity, with orders -1, -4 and -1.
At every other place the denominator is a unit. The displayed numerator of
`jZero` is a cube, and that of `jZero - 1728` is a product of two squares.
This proves the required divisibility for the native normalized place orders.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 30000
noncomputable section

open Polynomial
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RationalFunctionField

namespace ModularCurve.LevelFour

variable (K : Type*) [Field K]

private theorem ord_poly_eq_zero (a : K) {q : K[X]} (h : q.eval a ≠ 0) :
    (placeOfPoint K a).ord (algebraMap K[X] (RatFunc K) q) = 0 := by
  apply ord_ofHeightOneSpectrum_eq_zero_of_notMem
    (heightOneSpectrumOfIrreducible K (irreducible_X_sub_C a))
  · intro hq
    simpa [hq] using h
  · change q ∉ Ideal.span {X - C a}
    rw [Ideal.mem_span_singleton, dvd_iff_isRoot]
    exact h

private theorem ord_X_of_ne_zero (a : K) (ha : a ≠ 0) :
    (placeOfPoint K a).ord (RatFunc.X : RatFunc K) = 0 := by
  simpa using ord_poly_eq_zero K a (q := X) (by simpa using ha)

private theorem ord_X_sub_one_of_ne_one (a : K) (ha : a ≠ 1) :
    (placeOfPoint K a).ord ((RatFunc.X : RatFunc K) - 1) = 0 := by
  have h := ord_poly_eq_zero K a (q := X - 1) (by simpa using sub_ne_zero.mpr ha)
  rw [map_sub, map_one, RatFunc.algebraMap_X] at h
  exact h

private theorem ord_natPow (P : Place K (RatFunc K)) (f : RatFunc K) (n : ℕ) :
    P.ord (f ^ n) = n * P.ord f := by
  rw [← zpow_natCast, P.ord_zpow]

private theorem ord_division (P : Place K (RatFunc K)) {f g : RatFunc K}
    (hf : f ≠ 0) (hg : g ≠ 0) : P.ord (f / g) = P.ord f - P.ord g := by
  rw [div_eq_mul_inv, P.ord_mul hf (inv_ne_zero hg), P.ord_inv, sub_eq_add_neg]

private theorem ord_denominator (P : Place K (RatFunc K)) :
    P.ord (algebraMap K[X] (RatFunc K) (denominator K)) =
      P.ord RatFunc.X + 4 * P.ord (RatFunc.X - 1) := by
  simp only [denominator, map_mul, map_pow, map_sub, map_one, RatFunc.algebraMap_X]
  rw [P.ord_mul RatFunc.X_ne_zero (pow_ne_zero 4 (X_sub_one_ne_zero K)), ord_natPow]
  norm_num

theorem ord_jZero_at_zero (h2 : (2 : K) ≠ 0) :
    (placeOfPoint K 0).ord (jZero (RatFunc.X : RatFunc K)) = -1 := by
  have hn : (placeOfPoint K 0).ord
      (algebraMap K[X] (RatFunc K) (numerator K)) = 0 :=
    ord_poly_eq_zero K 0 (by simpa [numerator] using sixteen_ne_zero K h2)
  have hx : (placeOfPoint K 0).ord (RatFunc.X : RatFunc K) = 1 := by
    simpa using ord_placeOfPoint_X_sub (0 : K)
  rw [jZero_X_eq, ord_division K _ (RatFunc.algebraMap_ne_zero (numerator_ne_zero K h2))
    (RatFunc.algebraMap_ne_zero (denominator_monic K).ne_zero), hn, ord_denominator,
    hx, ord_X_sub_one_of_ne_one K 0 zero_ne_one]
  norm_num

theorem ord_jZero_at_one (h2 : (2 : K) ≠ 0) :
    (placeOfPoint K 1).ord (jZero (RatFunc.X : RatFunc K)) = -4 := by
  have h16 : (16 : K) ≠ 0 := sixteen_ne_zero K h2
  have hn : (placeOfPoint K 1).ord
      (algebraMap K[X] (RatFunc K) (numerator K)) = 0 := by
    apply ord_poly_eq_zero
    have heval : (numerator K).eval 1 = 16 * (16 : K) ^ 3 := by
      simp only [numerator, eval_mul, eval_pow, eval_add, eval_ofNat, eval_X, eval_one]
      ring
    rw [heval]
    exact mul_ne_zero h16 (pow_ne_zero 3 h16)
  have hx : (placeOfPoint K 1).ord ((RatFunc.X : RatFunc K) - 1) = 1 := by
    simpa using ord_placeOfPoint_X_sub (1 : K)
  rw [jZero_X_eq, ord_division K _ (RatFunc.algebraMap_ne_zero (numerator_ne_zero K h2))
    (RatFunc.algebraMap_ne_zero (denominator_monic K).ne_zero), hn, ord_denominator,
    ord_X_of_ne_zero K 1 one_ne_zero, hx]
  norm_num

theorem ord_jZero_at_infty [DecidableEq (RatFunc K)] (h2 : (2 : K) ≠ 0) :
    (placeInfty K).ord (jZero (RatFunc.X : RatFunc K)) = -1 := by
  rw [jZero_X_eq, ord_division K _ (RatFunc.algebraMap_ne_zero (numerator_ne_zero K h2))
    (RatFunc.algebraMap_ne_zero (denominator_monic K).ne_zero),
    ord_placeInfty_algebraMap (numerator_ne_zero K h2),
    ord_placeInfty_algebraMap (denominator_monic K).ne_zero,
    numerator_natDegree K h2, denominator_natDegree]
  norm_num

private theorem quadratic_X_ne_zero (b : K) :
    (RatFunc.X : RatFunc K) ^ 2 + algebraMap K (RatFunc K) b * RatFunc.X + 1 ≠ 0 := by
  have hm : (X ^ 2 + C b * X + 1 : K[X]).Monic := by monicity!
  simpa using RatFunc.algebraMap_ne_zero (K := K) hm.ne_zero

private theorem sixteen_ratFunc_ne_zero (h2 : (2 : K) ≠ 0) : (16 : RatFunc K) ≠ 0 := by
  simpa only [map_ofNat] using (map_ne_zero_iff (algebraMap K (RatFunc K))
    (algebraMap K (RatFunc K)).injective).mpr (sixteen_ne_zero K h2)

private theorem ord_jZero_at_other (h2 : (2 : K) ≠ 0) (a : K)
    (ha : a ≠ 0) (ha1 : a ≠ 1) :
    (placeOfPoint K a).ord (jZero (RatFunc.X : RatFunc K)) =
      3 * (placeOfPoint K a).ord (RatFunc.X ^ 2 + 14 * RatFunc.X + 1) := by
  let P := placeOfPoint K a
  have hA : (RatFunc.X : RatFunc K) ^ 2 + 14 * RatFunc.X + 1 ≠ 0 := by
    simpa only [map_ofNat] using quadratic_X_ne_zero K 14
  have h16 : (16 : RatFunc K) ≠ 0 := sixteen_ratFunc_ne_zero K h2
  have hc : P.ord (16 : RatFunc K) = 0 := by simpa only [map_ofNat] using P.ord_algebraMap (16 : K)
  rw [jZero, ord_division K P (mul_ne_zero h16 (pow_ne_zero 3 hA))
    (mul_ne_zero RatFunc.X_ne_zero (pow_ne_zero 4 (X_sub_one_ne_zero K))),
    P.ord_mul h16 (pow_ne_zero 3 hA),
    P.ord_mul RatFunc.X_ne_zero (pow_ne_zero 4 (X_sub_one_ne_zero K)),
    ord_natPow, ord_natPow, hc, ord_X_of_ne_zero K a ha,
    ord_X_sub_one_of_ne_one K a ha1]
  ring

private theorem ord_jZero_sub_at_other (h2 : (2 : K) ≠ 0) (a : K)
    (ha : a ≠ 0) (ha1 : a ≠ 1) :
    (placeOfPoint K a).ord (jZero (RatFunc.X : RatFunc K) - 1728) =
      2 * ((placeOfPoint K a).ord (RatFunc.X + 1) +
        (placeOfPoint K a).ord (RatFunc.X ^ 2 - 34 * RatFunc.X + 1)) := by
  let P := placeOfPoint K a
  have hA : (RatFunc.X : RatFunc K) + 1 ≠ 0 := by
    simpa using RatFunc.algebraMap_ne_zero (K := K) (monic_X_add_C (1 : K)).ne_zero
  have hB : (RatFunc.X : RatFunc K) ^ 2 - 34 * RatFunc.X + 1 ≠ 0 := by
    simpa only [map_neg, map_ofNat, neg_mul, sub_eq_add_neg] using quadratic_X_ne_zero K (-34)
  have h16 : (16 : RatFunc K) ≠ 0 := sixteen_ratFunc_ne_zero K h2
  have hc : P.ord (16 : RatFunc K) = 0 := by simpa only [map_ofNat] using P.ord_algebraMap (16 : K)
  rw [jZero_sub_1728 _ RatFunc.X_ne_zero (X_sub_one_ne_zero K),
    ord_division K P (mul_ne_zero (mul_ne_zero h16 (pow_ne_zero 2 hA)) (pow_ne_zero 2 hB))
      (mul_ne_zero RatFunc.X_ne_zero (pow_ne_zero 4 (X_sub_one_ne_zero K))),
    P.ord_mul (mul_ne_zero h16 (pow_ne_zero 2 hA)) (pow_ne_zero 2 hB),
    P.ord_mul h16 (pow_ne_zero 2 hA),
    P.ord_mul RatFunc.X_ne_zero (pow_ne_zero 4 (X_sub_one_ne_zero K)),
    ord_natPow, ord_natPow, ord_natPow, hc, ord_X_of_ne_zero K a ha,
    ord_X_sub_one_of_ne_one K a ha1]
  ring

/-- Every positive native order over the elliptic value zero is divisible by three. -/
theorem three_dvd_ord_jZero_of_pos [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (P : Place K (RatFunc K)) (hpos : 0 < P.ord (jZero (RatFunc.X : RatFunc K))) :
    (3 : ℤ) ∣ P.ord (jZero (RatFunc.X : RatFunc K)) := by
  classical
  rcases eq_placeOfPoint_or_eq_placeInfty K P with ⟨a, rfl⟩ | rfl
  · by_cases ha : a = 0
    · subst a
      rw [ord_jZero_at_zero K h2] at hpos
      omega
    by_cases ha1 : a = 1
    · subst a
      rw [ord_jZero_at_one K h2] at hpos
      omega
    rw [ord_jZero_at_other K h2 a ha ha1]
    exact dvd_mul_right _ _
  · rw [ord_jZero_at_infty K h2] at hpos
    omega

/-- Every positive native order over the elliptic value 1728 is even. -/
theorem two_dvd_ord_jZero_sub_1728_of_pos [IsAlgClosed K] (h2 : (2 : K) ≠ 0)
    (P : Place K (RatFunc K)) (hpos : 0 < P.ord (jZero (RatFunc.X : RatFunc K) - 1728)) :
    (2 : ℤ) ∣ P.ord (jZero (RatFunc.X : RatFunc K) - 1728) := by
  classical
  have hpole (Q : Place K (RatFunc K)) (hneg : Q.ord (jZero (RatFunc.X : RatFunc K)) < 0) :
      Q.ord (jZero (RatFunc.X : RatFunc K) - 1728) < 0 := by
    have heq := Q.ord_sub_algebraMap_of_neg (1728 : K) hneg
    simp only [map_ofNat] at heq
    rw [heq]
    exact hneg
  rcases eq_placeOfPoint_or_eq_placeInfty K P with ⟨a, rfl⟩ | rfl
  · by_cases ha : a = 0
    · subst a
      have := hpole (placeOfPoint K 0) (by rw [ord_jZero_at_zero K h2]; norm_num)
      omega
    by_cases ha1 : a = 1
    · subst a
      have := hpole (placeOfPoint K 1) (by rw [ord_jZero_at_one K h2]; norm_num)
      omega
    rw [ord_jZero_sub_at_other K h2 a ha ha1]
    exact dvd_mul_right _ _
  · have := hpole (placeInfty K) (by rw [ord_jZero_at_infty K h2]; norm_num)
    omega

end ModularCurve.LevelFour

#print axioms ModularCurve.LevelFour.three_dvd_ord_jZero_of_pos
#print axioms ModularCurve.LevelFour.two_dvd_ord_jZero_sub_1728_of_pos
