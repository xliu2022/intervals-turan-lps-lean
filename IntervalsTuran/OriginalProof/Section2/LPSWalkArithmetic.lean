/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSRootIndependence

/-!
# Quaternion arithmetic of actual LPS walks

A word in the `138` integer generators determines both an integer
quaternion and an actual walk in `PSL₂(ZMod q)`. The statements here
identify its norm, parity, normalized matrix and exact return condition.
In particular a return is equivalent to divisibility of the three
imaginary coordinates by `q`. No assertion about the number of such
words, primitive factorization or a Ramanujan estimate is assumed.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped Quaternion MatrixGroups

def wordQuaternion (w : List IntegerGenerator) : Quaternion ℤ :=
  (w.map Subtype.val).prod

@[simp] theorem wordQuaternion_nil : wordQuaternion [] = 1 := rfl

@[simp] theorem wordQuaternion_cons (a : IntegerGenerator) (w : List IntegerGenerator) :
    wordQuaternion (a :: w) = a.val * wordQuaternion w := rfl

theorem normSq_wordQuaternion (w : List IntegerGenerator) :
    Quaternion.normSq (wordQuaternion w) = (137 : ℤ)^w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordQuaternion_cons, normSq_mul, normSq_eq_of_mem a.property, ih]
    simp only [List.length_cons, pow_succ']

theorem reduction_two_generator (a : IntegerGenerator) :
    reduceQuaternion (R := ZMod 2) a.val = 1 := by
  have ha := (mem_integerGenerators_iff a.val).mp a.property
  have he := imaginary_even ha
  apply Quaternion.ext
  · exact ha.2.2.intCast_zmod_two
  · exact he.1.intCast_zmod_two
  · exact he.2.1.intCast_zmod_two
  · exact he.2.2.intCast_zmod_two

theorem reduction_two_wordQuaternion (w : List IntegerGenerator) :
    reduceQuaternion (R := ZMod 2) (wordQuaternion w) = 1 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [wordQuaternion_cons, reduceQuaternion_mul, reduction_two_generator, ih, one_mul]

theorem wordQuaternion_parity (w : List IntegerGenerator) :
    Odd (wordQuaternion w).re ∧ Even (wordQuaternion w).imI ∧
      Even (wordQuaternion w).imJ ∧ Even (wordQuaternion w).imK := by
  have h := reduction_two_wordQuaternion w
  exact ⟨ZMod.intCast_eq_one_iff_odd.mp (congrArg QuaternionAlgebra.re h),
    ZMod.intCast_eq_zero_iff_even.mp (congrArg QuaternionAlgebra.imI h),
    ZMod.intCast_eq_zero_iff_even.mp (congrArg QuaternionAlgebra.imJ h),
    ZMod.intCast_eq_zero_iff_even.mp (congrArg QuaternionAlgebra.imK h)⟩

def wordSL (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    (w : List IntegerGenerator) : SL2 q := (w.map (generatorSL q hq D)).prod

def wordPSL (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    (w : List IntegerGenerator) : PSL2 q := (w.map (generatorPSL q hq D)).prod

@[simp] theorem wordSL_nil (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    wordSL q hq D [] = 1 := rfl

@[simp] theorem wordSL_cons (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    (a : IntegerGenerator) (w : List IntegerGenerator) :
    wordSL q hq D (a :: w) = generatorSL q hq D a * wordSL q hq D w := rfl

@[simp] theorem wordPSL_nil (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    wordPSL q hq D [] = 1 := rfl

@[simp] theorem wordPSL_cons (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    (a : IntegerGenerator) (w : List IntegerGenerator) :
    wordPSL q hq D (a :: w) = generatorPSL q hq D a * wordPSL q hq D w := rfl

theorem wordPSL_eq_project (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    (w : List IntegerGenerator) : wordPSL q hq D w = project q (wordSL q hq D w) := by
  simp only [wordPSL, wordSL, map_list_prod, List.map_map]
  rfl

theorem wordSL_matrix (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    (w : List IntegerGenerator) :
    (wordSL q hq D w : Matrix (Fin 2) (Fin 2) (ZMod q)) =
      (D.scale⁻¹)^w.length • integerMatrixHom D.imag D.imag_sq (wordQuaternion w) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    rw [wordSL_cons, Matrix.SpecialLinearGroup.coe_mul, ih]
    change (D.scale⁻¹ • integerMatrixHom D.imag D.imag_sq a.val) *
      ((D.scale⁻¹)^w.length • integerMatrixHom D.imag D.imag_sq (wordQuaternion w)) = _
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← map_mul]
    simp only [List.length_cons, pow_succ', wordQuaternion_cons]

theorem project_eq_one_iff_scalar {q : ℕ} [Fact q.Prime] (A : SL2 q) :
    project q A = 1 ↔ ∃ r : ZMod q,
      (A : Matrix (Fin 2) (Fin 2) (ZMod q)) = r • 1 := by
  constructor
  · intro h
    have hp : project q A = project q 1 := by simpa only [map_one] using h
    rcases (project_eq_iff_matrix_eq_or_neg A 1).mp hp with h | h
    · exact ⟨1, by simpa only [one_smul, Matrix.SpecialLinearGroup.coe_one] using h⟩
    · exact ⟨-1, by simpa only [neg_one_smul, Matrix.SpecialLinearGroup.coe_one] using h⟩
  · rintro ⟨r, hr⟩
    have hd : r^2 = 1 := by
      have hdet := A.det_coe
      rw [hr, Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one] at hdet
      exact hdet
    have hc : A ∈ Subgroup.center (SL2 q) := by
      apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
      refine ⟨r, by simpa only [Fintype.card_fin] using hd, ?_⟩
      simpa only [Matrix.smul_one_eq_diagonal, Matrix.scalar_apply] using hr.symm
    exact (QuotientGroup.eq_one_iff A).mpr hc

theorem matrixRep_scalar_iff (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (a : Quaternion (ZMod q)) :
    (∃ r : ZMod q, matrixRep D.imag a = r • 1) ↔
      a.imI = 0 ∧ a.imJ = 0 ∧ a.imK = 0 := by
  constructor
  · rintro ⟨r, hr⟩
    have hq := matrixRep_injective D.imag D.imag_sq (cast_two_ne_zero hq)
      (hr.trans (matrixRep_coe D.imag r).symm)
    exact ⟨congrArg QuaternionAlgebra.imI hq,
      congrArg QuaternionAlgebra.imJ hq, congrArg QuaternionAlgebra.imK hq⟩
  · rintro ⟨hi, hj, hk⟩
    have ha : a = (a.re : Quaternion (ZMod q)) := by
      apply Quaternion.ext <;> simp [hi, hj, hk]
    exact ⟨a.re, (congrArg (matrixRep D.imag) ha).trans (matrixRep_coe D.imag a.re)⟩

/-- Exact return condition for a word in the concrete projective generators. -/
theorem wordPSL_eq_one_iff (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (w : List IntegerGenerator) :
    wordPSL q hq D w = 1 ↔
      (q : ℤ) ∣ (wordQuaternion w).imI ∧
      (q : ℤ) ∣ (wordQuaternion w).imJ ∧
      (q : ℤ) ∣ (wordQuaternion w).imK := by
  rw [wordPSL_eq_project, project_eq_one_iff_scalar, wordSL_matrix]
  have hc : (D.scale⁻¹)^w.length ≠ 0 := pow_ne_zero _ (inv_ne_zero (D.scale_ne_zero hq))
  have hscale : (∃ r : ZMod q, (D.scale⁻¹)^w.length •
      integerMatrixHom D.imag D.imag_sq (wordQuaternion w) = r • 1) ↔
      ∃ r : ZMod q, integerMatrixHom D.imag D.imag_sq (wordQuaternion w) = r • 1 := by
    constructor
    · rintro ⟨r, hr⟩
      refine ⟨((D.scale⁻¹)^w.length)⁻¹ * r, ?_⟩
      have h := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) =>
        ((D.scale⁻¹)^w.length)⁻¹ • M) hr
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using h
    · rintro ⟨r, hr⟩
      exact ⟨(D.scale⁻¹)^w.length * r, by rw [hr, smul_smul]⟩
  rw [hscale]
  change (∃ r : ZMod q, matrixRep D.imag (reduceQuaternion (wordQuaternion w)) = r • 1) ↔ _
  rw [matrixRep_scalar_iff q hq D]
  simp only [reduceQuaternion, ZMod.intCast_zmod_eq_zero_iff_dvd]

/-- The quaternary form occurring in the original LPS theta-series argument. -/
def returnQuadraticForm (q : ℕ) (a b c d : ℤ) : ℤ :=
  a^2 + 4 * (q : ℤ)^2 * (b^2 + c^2 + d^2)

theorem exists_two_mul_multiple_of_even {q x : ℤ} (hq : Odd q)
    (hx : Even x) (hd : q ∣ x) : ∃ b : ℤ, x = 2 * q * b := by
  obtain ⟨b, rfl⟩ := hd
  have hb : Even b := (Int.even_mul.mp hx).resolve_left (Int.not_even_iff_odd.mpr hq)
  obtain ⟨c, hc⟩ := hb
  exact ⟨c, by rw [hc]; ring⟩

/-- A closed word yields an actual representation of `137^length` by the
original quadratic form. This is not a bijection: word multiplicities are
deliberately retained until a separate factorization/trace argument. -/
theorem closed_word_representation (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (w : List IntegerGenerator) (hw : wordPSL q hq D w = 1) :
    ∃ b c d : ℤ,
      (wordQuaternion w).imI = 2 * (q : ℤ) * b ∧
      (wordQuaternion w).imJ = 2 * (q : ℤ) * c ∧
      (wordQuaternion w).imK = 2 * (q : ℤ) * d ∧
      returnQuadraticForm q (wordQuaternion w).re b c d = (137 : ℤ)^w.length := by
  have hdiv := (wordPSL_eq_one_iff q hq D w).mp hw
  have hpar := wordQuaternion_parity w
  have hodd : Odd (q : ℤ) :=
    ((Fact.out : q.Prime).odd_of_ne_two (by omega)).natCast
  obtain ⟨b, hb⟩ := exists_two_mul_multiple_of_even hodd hpar.2.1 hdiv.1
  obtain ⟨c, hc⟩ := exists_two_mul_multiple_of_even hodd hpar.2.2.1 hdiv.2.1
  obtain ⟨d, hd⟩ := exists_two_mul_multiple_of_even hodd hpar.2.2.2 hdiv.2.2
  refine ⟨b, c, d, hb, hc, hd, ?_⟩
  have hn := normSq_wordQuaternion w
  rw [Quaternion.normSq_def', hb, hc, hd] at hn
  dsimp [returnQuadraticForm]
  nlinarith [hn]

/-- Conversely, coordinate divisibility of this form suffices for a
return, without any primitive-word or spectral assumption. -/
theorem wordPSL_eq_one_iff_coordinates (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (w : List IntegerGenerator) :
    wordPSL q hq D w = 1 ↔ ∃ b c d : ℤ,
      (wordQuaternion w).imI = 2 * (q : ℤ) * b ∧
      (wordQuaternion w).imJ = 2 * (q : ℤ) * c ∧
      (wordQuaternion w).imK = 2 * (q : ℤ) * d := by
  constructor
  · intro h
    obtain ⟨b, c, d, hb, hc, hd, _⟩ := closed_word_representation q hq D w h
    exact ⟨b, c, d, hb, hc, hd⟩
  · rintro ⟨b, c, d, hb, hc, hd⟩
    apply (wordPSL_eq_one_iff q hq D w).mpr
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨2 * b, by rw [hb]; ring⟩
    · exact ⟨2 * c, by rw [hc]; ring⟩
    · exact ⟨2 * d, by rw [hd]; ring⟩

end IntervalsTuran.OriginalProof.Section2.LPS
