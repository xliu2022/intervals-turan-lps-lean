/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The exact-division and norm-one arguments are adapted from QudeLeap/Lean-QECert,
commit c0ff74952c65b48e2ba5430fc4dfa4459d120440 (Apache-2.0),
LPSQuaternionExactDivision.lean and LPSQuaternionPrimeFactor.lean.
The adaptation uses mathlib's Quaternion ℤ and fixes the degree prime at 137.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSGenerators

/-! # Exact division and parity of the fixed-prime LPS quaternions -/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- Divisibility of all four integer coordinates. -/
def CoordinatesDvd (s : ℤ) (a : Quaternion ℤ) : Prop :=
  s ∣ a.re ∧ s ∣ a.imI ∧ s ∣ a.imJ ∧ s ∣ a.imK

def divideCoordinates (s : ℤ) (a : Quaternion ℤ) : Quaternion ℤ :=
  ⟨a.re / s, a.imI / s, a.imJ / s, a.imK / s⟩

theorem scale_divideCoordinates {s : ℤ} {a : Quaternion ℤ}
    (ha : CoordinatesDvd s a) : s • divideCoordinates s a = a := by
  apply Quaternion.ext
  · simpa only [divideCoordinates, Quaternion.re_smul, smul_eq_mul, mul_comm] using
      Int.ediv_mul_cancel ha.1
  · simpa only [divideCoordinates, Quaternion.imI_smul, smul_eq_mul, mul_comm] using
      Int.ediv_mul_cancel ha.2.1
  · simpa only [divideCoordinates, Quaternion.imJ_smul, smul_eq_mul, mul_comm] using
      Int.ediv_mul_cancel ha.2.2.1
  · simpa only [divideCoordinates, Quaternion.imK_smul, smul_eq_mul, mul_comm] using
      Int.ediv_mul_cancel ha.2.2.2

theorem quaternion_smul_injective {s : ℤ} (hs : s ≠ 0) :
    Function.Injective (fun a : Quaternion ℤ => s • a) := by
  intro a b h
  apply Quaternion.ext
  · exact mul_left_cancel₀ hs (congrArg QuaternionAlgebra.re h)
  · exact mul_left_cancel₀ hs (congrArg QuaternionAlgebra.imI h)
  · exact mul_left_cancel₀ hs (congrArg QuaternionAlgebra.imJ h)
  · exact mul_left_cancel₀ hs (congrArg QuaternionAlgebra.imK h)

theorem divide_mul_star_factor {a b : Quaternion ℤ}
    (hb : Quaternion.normSq b = 137) (hdiv : CoordinatesDvd 137 (a * star b)) :
    divideCoordinates 137 (a * star b) * b = a := by
  apply quaternion_smul_injective (s := 137) (by norm_num)
  change (137 : ℤ) • (divideCoordinates 137 (a * star b) * b) = (137 : ℤ) • a
  rw [← smul_mul_assoc, scale_divideCoordinates hdiv, mul_assoc,
    Quaternion.star_mul_self, hb, Quaternion.mul_coe_eq_smul]

theorem normSq_divide_mul_star {a b : Quaternion ℤ} {n : ℕ}
    (ha : Quaternion.normSq a = (137 : ℤ)^(n + 1))
    (hb : Quaternion.normSq b = 137) (hdiv : CoordinatesDvd 137 (a * star b)) :
    Quaternion.normSq (divideCoordinates 137 (a * star b)) = (137 : ℤ)^n := by
  have hnorm := congrArg (fun z : Quaternion ℤ => Quaternion.normSq z)
    (divide_mul_star_factor hb hdiv)
  rw [normSq_mul, ha, hb, pow_succ] at hnorm
  exact mul_right_cancel₀ (by norm_num : (137 : ℤ) ≠ 0) hnorm

theorem normSq_divideCoordinates {a : Quaternion ℤ} {n : ℕ}
    (hdiv : CoordinatesDvd 137 a)
    (ha : Quaternion.normSq a = (137 : ℤ)^(n + 2)) :
    Quaternion.normSq (divideCoordinates 137 a) = (137 : ℤ)^n := by
  have hnorm := congrArg (fun z : Quaternion ℤ => Quaternion.normSq z)
    (scale_divideCoordinates hdiv)
  rw [Quaternion.normSq_smul, ha] at hnorm
  apply mul_left_cancel₀ (by norm_num : (137 : ℤ)^2 ≠ 0)
  calc
    _ = (137 : ℤ)^(n + 2) := hnorm
    _ = _ := by ring

theorem norm137_not_coordinatesDvd {a : Quaternion ℤ}
    (ha : Quaternion.normSq a = 137) : ¬ CoordinatesDvd 137 a := by
  intro hdiv
  have hnorm := congrArg (fun z : Quaternion ℤ => Quaternion.normSq z)
    (scale_divideCoordinates hdiv)
  rw [Quaternion.normSq_smul, ha] at hnorm
  omega

/-- The parity class of every word in the normalized LPS generators. -/
def LPSParity (a : Quaternion ℤ) : Prop :=
  Odd a.re ∧ Even a.imI ∧ Even a.imJ ∧ Even a.imK

theorem lpsParity_iff_reduction_two (a : Quaternion ℤ) :
    LPSParity a ↔ reduceQuaternion (R := ZMod 2) a = 1 := by
  constructor
  · rintro ⟨hr, hi, hj, hk⟩
    apply Quaternion.ext
    · exact hr.intCast_zmod_two
    · exact hi.intCast_zmod_two
    · exact hj.intCast_zmod_two
    · exact hk.intCast_zmod_two
  · intro h
    exact ⟨ZMod.intCast_eq_one_iff_odd.mp (congrArg QuaternionAlgebra.re h),
      ZMod.intCast_eq_zero_iff_even.mp (congrArg QuaternionAlgebra.imI h),
      ZMod.intCast_eq_zero_iff_even.mp (congrArg QuaternionAlgebra.imJ h),
      ZMod.intCast_eq_zero_iff_even.mp (congrArg QuaternionAlgebra.imK h)⟩

theorem LPSParity.mul {a b : Quaternion ℤ} (ha : LPSParity a) (hb : LPSParity b) :
    LPSParity (a * b) := by
  rw [lpsParity_iff_reduction_two, reduceQuaternion_mul,
    (lpsParity_iff_reduction_two a).mp ha, (lpsParity_iff_reduction_two b).mp hb, one_mul]

theorem LPSParity.star {a : Quaternion ℤ} (ha : LPSParity a) : LPSParity (star a) := by
  simpa only [LPSParity, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star] using
    And.intro ha.1 ⟨ha.2.1.neg, ha.2.2.1.neg, ha.2.2.2.neg⟩

theorem LPSParity.neg {a : Quaternion ℤ} (ha : LPSParity a) : LPSParity (-a) :=
  ⟨ha.1.neg, ha.2.1.neg, ha.2.2.1.neg, ha.2.2.2.neg⟩

theorem lpsParity_of_generator {a : Quaternion ℤ} (ha : a ∈ integerGenerators) :
    LPSParity a :=
  ⟨((mem_integerGenerators_iff a).mp ha).2.2,
    imaginary_even ((mem_integerGenerators_iff a).mp ha)⟩

theorem LPSParity.divide137 {a : Quaternion ℤ}
    (hdiv : CoordinatesDvd 137 a) (ha : LPSParity a) :
    LPSParity (divideCoordinates 137 a) := by
  have hscale := scale_divideCoordinates hdiv
  have hr := congrArg QuaternionAlgebra.re hscale
  have hi := congrArg QuaternionAlgebra.imI hscale
  have hj := congrArg QuaternionAlgebra.imJ hscale
  have hk := congrArg QuaternionAlgebra.imK hscale
  simp only [Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
    Quaternion.imK_smul, smul_eq_mul] at hr hi hj hk
  have ho : Odd (137 : ℤ) := by decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (Int.odd_mul.mp (by rw [hr]; exact ha.1 : Odd (137 * (divideCoordinates 137 a).re))).2
  · exact (Int.even_mul.mp (by rw [hi]; exact ha.2.1 : Even (137 * (divideCoordinates 137 a).imI))).resolve_left
      (Int.not_even_iff_odd.mpr ho)
  · exact (Int.even_mul.mp (by rw [hj]; exact ha.2.2.1 : Even (137 * (divideCoordinates 137 a).imJ))).resolve_left
      (Int.not_even_iff_odd.mpr ho)
  · exact (Int.even_mul.mp (by rw [hk]; exact ha.2.2.2 : Even (137 * (divideCoordinates 137 a).imK))).resolve_left
      (Int.not_even_iff_odd.mpr ho)

/-- Only the two central units have norm one and the LPS parity. -/
theorem eq_one_or_neg_one_of_normSq_eq_one {a : Quaternion ℤ}
    (hn : Quaternion.normSq a = 1) (hp : LPSParity a) : a = 1 ∨ a = -1 := by
  rw [Quaternion.normSq_def'] at hn
  have zero_of_even_sq_le_one (x : ℤ) (he : Even x) (h : x^2 ≤ 1) : x = 0 := by
    have hlo : -1 ≤ x := by nlinarith [sq_nonneg (x + 1)]
    have hhi : x ≤ 1 := by nlinarith [sq_nonneg (x - 1)]
    have he' := Int.even_iff.mp he
    omega
  have hi : a.imI = 0 := zero_of_even_sq_le_one _ hp.2.1
    (by nlinarith [sq_nonneg a.re, sq_nonneg a.imJ, sq_nonneg a.imK])
  have hj : a.imJ = 0 := zero_of_even_sq_le_one _ hp.2.2.1
    (by nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imK])
  have hk : a.imK = 0 := zero_of_even_sq_le_one _ hp.2.2.2
    (by nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ])
  have hr : a.re = 1 ∨ a.re = -1 := sq_eq_one_iff.mp (by nlinarith)
  rcases hr with hr | hr
  · left; apply Quaternion.ext <;> simp [hr, hi, hj, hk]
  · right; apply Quaternion.ext <;> simp [hr, hi, hj, hk]

end IntervalsTuran.OriginalProof.Section2.LPS
