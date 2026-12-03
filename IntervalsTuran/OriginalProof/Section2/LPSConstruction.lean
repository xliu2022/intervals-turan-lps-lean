/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Quaternion
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic

/-!
# The fixed-prime algebraic part of the original LPS construction

For `p = 137`, the integer generators are precisely the Hamilton quaternions
of norm squared `137` with positive odd real part. Their three imaginary
coordinates are automatically even. The finite count below is checked by
the Lean kernel, independently of Jacobi's general four-square formula.

Reference: Lubotzky--Phillips--Sarnak, *Ramanujan graphs*, Combinatorica 8
(1988), 261--277, the construction in Sections 1 and 2. This file makes no
assertion of the Ramanujan spectral estimate.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped Quaternion MatrixGroups

/-- The original positive-odd normalization at the fixed prime `137`. -/
def IsIntegerGenerator (a : Quaternion ℤ) : Prop :=
  Quaternion.normSq a = 137 ∧ 0 < a.re ∧ Odd a.re

theorem imaginary_even {a : Quaternion ℤ} (ha : IsIntegerGenerator a) :
    Even a.imI ∧ Even a.imJ ∧ Even a.imK := by
  have hn := ha.1
  rw [Quaternion.normSq_def'] at hn
  have hr4 := Int.sq_emod_four a.re
  have hi4 := Int.sq_emod_four a.imI
  have hj4 := Int.sq_emod_four a.imJ
  have hk4 := Int.sq_emod_four a.imK
  have hre : a.re % 2 = 1 := Int.odd_iff.mp ha.2.2
  simp only [Int.even_iff]
  omega

theorem coordinate_bounds {a : Quaternion ℤ} (ha : IsIntegerGenerator a) :
    (1 ≤ a.re ∧ a.re ≤ 11) ∧
    (-11 ≤ a.imI ∧ a.imI ≤ 11) ∧
    (-11 ≤ a.imJ ∧ a.imJ ≤ 11) ∧
    (-11 ≤ a.imK ∧ a.imK ≤ 11) := by
  have hn := ha.1
  rw [Quaternion.normSq_def'] at hn
  have bound (x : ℤ) (hx : x^2 ≤ 137) : -11 ≤ x ∧ x ≤ 11 := by
    constructor <;> nlinarith
  have hr := bound a.re (by nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK])
  have hi := bound a.imI (by nlinarith [sq_nonneg a.re, sq_nonneg a.imJ, sq_nonneg a.imK])
  have hj := bound a.imJ (by nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imK])
  have hk := bound a.imK (by nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ])
  have hpos := ha.2.1
  exact ⟨⟨by omega, hr.2⟩, hi, hj, hk⟩

/-- A small finite search box: six positive odd real coordinates and
eleven possible even values for each imaginary coordinate. -/
abbrev SearchIndex := Fin 6 × Fin 11 × Fin 11 × Fin 11

def decode (t : SearchIndex) : Quaternion ℤ :=
  ⟨2 * (t.1 : ℤ) + 1, 2 * ((t.2.1 : ℤ) - 5),
    2 * ((t.2.2.1 : ℤ) - 5), 2 * ((t.2.2.2 : ℤ) - 5)⟩

def searchNorm (t : SearchIndex) : ℤ :=
  (2 * (t.1 : ℤ) + 1)^2 + (2 * ((t.2.1 : ℤ) - 5))^2 +
    (2 * ((t.2.2.1 : ℤ) - 5))^2 + (2 * ((t.2.2.2 : ℤ) - 5))^2

theorem normSq_decode (t : SearchIndex) : Quaternion.normSq (decode t) = searchNorm t :=
  Quaternion.normSq_def' _

def validIndices : Finset SearchIndex := Finset.univ.filter (fun t => searchNorm t = 137)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem validIndices_card : validIndices.card = 138 := by decide

theorem decode_injective : Function.Injective decode := by
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  have ha := congrArg QuaternionAlgebra.re h
  have hb := congrArg QuaternionAlgebra.imI h
  have hc := congrArg QuaternionAlgebra.imJ h
  have hd := congrArg QuaternionAlgebra.imK h
  simp only [decode] at ha hb hc hd
  have haa : a = a' := Fin.ext (by omega)
  have hbb : b = b' := Fin.ext (by omega)
  have hcc : c = c' := Fin.ext (by omega)
  have hdd : d = d' := Fin.ext (by omega)
  simp only [haa, hbb, hcc, hdd]

theorem exists_decode_of_generator {a : Quaternion ℤ} (ha : IsIntegerGenerator a) :
    ∃ t : SearchIndex, decode t = a := by
  have hb := coordinate_bounds ha
  have he := imaginary_even ha
  have oddIndex (x : ℤ) (hx : 1 ≤ x ∧ x ≤ 11) (ho : Odd x) :
      ∃ i : Fin 6, 2 * (i : ℤ) + 1 = x := by
    have hm := Int.odd_iff.mp ho
    let i : Fin 6 := ⟨(x / 2).toNat, by omega⟩
    refine ⟨i, ?_⟩
    dsimp [i]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have evenIndex (x : ℤ) (hx : -11 ≤ x ∧ x ≤ 11) (he : Even x) :
      ∃ i : Fin 11, 2 * ((i : ℤ) - 5) = x := by
    have hm := Int.even_iff.mp he
    let i : Fin 11 := ⟨(x / 2 + 5).toNat, by omega⟩
    refine ⟨i, ?_⟩
    dsimp [i]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  obtain ⟨i, hi⟩ := oddIndex a.re hb.1 ha.2.2
  obtain ⟨j, hj⟩ := evenIndex a.imI hb.2.1 he.1
  obtain ⟨k, hk⟩ := evenIndex a.imJ hb.2.2.1 he.2.1
  obtain ⟨l, hl⟩ := evenIndex a.imK hb.2.2.2 he.2.2
  exact ⟨(i,j,k,l), Quaternion.ext _ _ hi hj hk hl⟩

/-- The actual finite set of integer quaternion generators. -/
noncomputable def integerGenerators : Finset (Quaternion ℤ) := by
  classical
  exact validIndices.image decode

theorem mem_integerGenerators_iff (a : Quaternion ℤ) :
    a ∈ integerGenerators ↔ IsIntegerGenerator a := by
  classical
  constructor
  · intro h
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp h
    refine ⟨?_, ?_, ?_⟩
    · rw [normSq_decode]
      exact (Finset.mem_filter.mp ht).2
    · dsimp [decode]
      positivity
    · exact ⟨(t.1 : ℤ), rfl⟩
  · intro ha
    obtain ⟨t, rfl⟩ := exists_decode_of_generator ha
    apply Finset.mem_image.mpr
    refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [← normSq_decode]
    exact ha.1

theorem integerGenerators_card : integerGenerators.card = 138 := by
  classical
  rw [integerGenerators, Finset.card_image_of_injective _ decode_injective]
  exact validIndices_card

theorem normSq_eq_of_mem {a : Quaternion ℤ} (ha : a ∈ integerGenerators) :
    Quaternion.normSq a = 137 := (mem_integerGenerators_iff a).mp ha |>.1

theorem star_mem_integerGenerators {a : Quaternion ℤ} (ha : a ∈ integerGenerators) :
    star a ∈ integerGenerators := by
  rw [mem_integerGenerators_iff] at ha ⊢
  simpa only [IsIntegerGenerator, Quaternion.normSq_star, Quaternion.re_star] using ha

theorem mul_star_of_mem {a : Quaternion ℤ} (ha : a ∈ integerGenerators) :
    a * star a = (137 : Quaternion ℤ) := by
  rw [Quaternion.self_mul_star, normSq_eq_of_mem ha]
  rfl

theorem normSq_mul (a b : Quaternion ℤ) :
    Quaternion.normSq (a * b) = Quaternion.normSq a * Quaternion.normSq b :=
  map_mul Quaternion.normSq a b

end IntervalsTuran.OriginalProof.Section2.LPS
