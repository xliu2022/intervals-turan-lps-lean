/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSWalkArithmetic
public import IntervalsTuran.OriginalProof.Section2.LPSQuaternionFactor
public import Mathlib.Data.List.Chain
public import Mathlib.Data.Fintype.Vector

/-!
# Reduced words and primitive integer quaternions at degree prime 137

The original quaternion generators have a free reduced-word normal form,
up to the central integer sign. The proof uses the actual primitive
right-factor theorem, not a group presentation or a spectral assumption.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped Quaternion

def WordIsReduced (w : List IntegerGenerator) : Prop :=
  w.IsChain (fun a b => b ≠ conjugateGenerator a)

abbrev ReducedWord (n : ℕ) :=
  {w : List.Vector IntegerGenerator n // WordIsReduced w.val}

noncomputable instance reducedWordFintype (n : ℕ) : Fintype (ReducedWord n) := by
  classical
  exact Subtype.fintype _

@[simp] theorem wordQuaternion_append (w v : List IntegerGenerator) :
    wordQuaternion (w ++ v) = wordQuaternion w * wordQuaternion v := by
  simp only [wordQuaternion, List.map_append, List.prod_append]

@[simp] theorem wordQuaternion_singleton (a : IntegerGenerator) :
    wordQuaternion [a] = a.val := by simp

theorem wordQuaternion_lpsParity (w : List IntegerGenerator) :
    LPSParity (wordQuaternion w) := wordQuaternion_parity w

@[simp] theorem coordinatesDvd_neg_iff (s : ℤ) (a : Quaternion ℤ) :
    CoordinatesDvd s (-a) ↔ CoordinatesDvd s a := by
  simp [CoordinatesDvd]

theorem coordinatesDvd_self_smul (s : ℤ) (a : Quaternion ℤ) :
    CoordinatesDvd s (s • a) := by
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩

theorem wordQuaternion_backtrack (w v : List IntegerGenerator) (a : IntegerGenerator) :
    wordQuaternion (w ++ a :: conjugateGenerator a :: v) =
      (137 : ℤ) • (wordQuaternion w * wordQuaternion v) := by
  rw [wordQuaternion_append, wordQuaternion_cons, wordQuaternion_cons]
  change wordQuaternion w * (a.val * (star a.val * wordQuaternion v)) = _
  rw [← mul_assoc a.val, mul_star_of_mem a.property]
  change wordQuaternion w * (((137 : ℤ) : Quaternion ℤ) * wordQuaternion v) = _
  ext <;> simp [QuaternionAlgebra.re_ofNat, QuaternionAlgebra.imI_ofNat,
    QuaternionAlgebra.imJ_ofNat, QuaternionAlgebra.imK_ofNat] <;> ring

/-- An adjacent inverse pair makes every coordinate divisible by `137`. -/
theorem wordIsReduced_of_primitive (w : List IntegerGenerator)
    (hp : ¬ CoordinatesDvd 137 (wordQuaternion w)) : WordIsReduced w := by
  apply List.isChain_iff_forall_rel_of_append_cons_cons.mpr
  intro a b u v hw hb
  subst b
  apply hp
  rw [hw, wordQuaternion_backtrack]
  exact coordinatesDvd_self_smul _ _

/-- Conversely, uniqueness of the primitive right factor prevents a
reduced word from acquiring a common coordinate factor `137`. -/
theorem primitive_wordQuaternion (w : List IntegerGenerator)
    (hr : WordIsReduced w) : ¬ CoordinatesDvd 137 (wordQuaternion w) := by
  induction w using List.reverseRecOn with
  | nil =>
    simp [wordQuaternion_nil, CoordinatesDvd]
  | append_singleton w a ih =>
    have hrw : WordIsReduced w := List.IsChain.left_of_append hr
    have hpw := ih hrw
    rcases w.eq_nil_or_concat' with rfl | ⟨v, b, rfl⟩
    · simpa using norm137_not_coordinatesDvd (normSq_eq_of_mem a.property)
    · intro hdiv
      have hn : (137 : ℤ) ∣ Quaternion.normSq (wordQuaternion (v ++ [b])) := by
        rw [normSq_wordQuaternion]
        simp only [List.length_append, List.length_singleton, pow_succ']
        exact dvd_mul_right _ _
      have hb := coordinatesDvd_of_right_factor b
        (show wordQuaternion v * b.val = wordQuaternion (v ++ [b]) by simp)
      have ha : CoordinatesDvd 137
          (wordQuaternion (v ++ [b]) * star (conjugateGenerator a).val) := by
        simpa only [wordQuaternion_append, wordQuaternion_singleton,
          conjugateGenerator, star_star] using hdiv
      have he := rightFactor_divisibility_unique (wordQuaternion (v ++ [b])) hn hpw hb ha
      have hab : a = conjugateGenerator b := by
        simpa only [conjugateGenerator_involutive] using (congrArg conjugateGenerator he).symm
      have hrel : a ≠ conjugateGenerator b := by
        have hchain : WordIsReduced (v ++ b :: a :: []) := by
          simpa only [List.append_assoc, List.singleton_append] using hr
        exact (List.isChain_append_cons_cons.mp hchain).2.1
      exact hrel hab

theorem primitive_wordQuaternion_iff (w : List IntegerGenerator) :
    (¬ CoordinatesDvd 137 (wordQuaternion w)) ↔ WordIsReduced w :=
  ⟨wordIsReduced_of_primitive w, primitive_wordQuaternion w⟩

/-- Every integer LPS-parity quaternion of norm `137^n` factors into
exactly `n` of the original generators, up to its central sign. -/
theorem exists_wordQuaternion_eq_or_neg (n : ℕ) (a : Quaternion ℤ)
    (hn : Quaternion.normSq a = (137 : ℤ)^n) (hp : LPSParity a) :
    ∃ w : List IntegerGenerator, w.length = n ∧
      (a = wordQuaternion w ∨ a = -wordQuaternion w) := by
  induction n generalizing a with
  | zero =>
    refine ⟨[], rfl, ?_⟩
    exact eq_one_or_neg_one_of_normSq_eq_one (by simpa using hn) hp
  | succ n ih =>
    obtain ⟨b, u, hu, hun, hup⟩ := exists_right_factor_with_parity a n hn hp
    obtain ⟨w, hw, hwu⟩ := ih u hun hup
    refine ⟨w ++ [b], by simp [hw], ?_⟩
    rcases hwu with hwu | hwu
    · left
      rw [← hu, hwu, wordQuaternion_append, wordQuaternion_singleton]
    · right
      rw [← hu, hwu, wordQuaternion_append, wordQuaternion_singleton, neg_mul]

/-- For a primitive quaternion the factorization is a reduced word. -/
theorem exists_reduced_wordQuaternion_eq_or_neg (n : ℕ) (a : Quaternion ℤ)
    (hn : Quaternion.normSq a = (137 : ℤ)^n) (hp : LPSParity a)
    (hprimitive : ¬ CoordinatesDvd 137 a) :
    ∃ w : List IntegerGenerator, w.length = n ∧ WordIsReduced w ∧
      (a = wordQuaternion w ∨ a = -wordQuaternion w) := by
  obtain ⟨w, hw, heq⟩ := exists_wordQuaternion_eq_or_neg n a hn hp
  refine ⟨w, hw, wordIsReduced_of_primitive w ?_, heq⟩
  intro hdiv
  apply hprimitive
  rcases heq with heq | heq
  · simpa only [heq] using hdiv
  · simpa only [heq, coordinatesDvd_neg_iff] using hdiv

/-- Equal reduced products up to the central sign have exactly the same
word. This is uniqueness in the integer quaternion ring. -/
theorem eq_of_wordQuaternion_eq_or_neg (n : ℕ) (w v : List IntegerGenerator)
    (hw : w.length = n) (hv : v.length = n)
    (hrw : WordIsReduced w) (hrv : WordIsReduced v)
    (he : wordQuaternion w = wordQuaternion v ∨
      wordQuaternion w = -wordQuaternion v) : w = v := by
  induction n generalizing w v with
  | zero =>
    have hw0 := List.eq_nil_of_length_eq_zero hw
    have hv0 := List.eq_nil_of_length_eq_zero hv
    exact hw0.trans hv0.symm
  | succ n ih =>
    rcases w.eq_nil_or_concat' with rfl | ⟨w, a, rfl⟩
    · simp at hw
    rcases v.eq_nil_or_concat' with rfl | ⟨v, b, rfl⟩
    · simp at hv
    have hw' : w.length = n := by simpa only [List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] using hw
    have hv' : v.length = n := by simpa only [List.length_append, List.length_singleton,
      Nat.add_right_cancel_iff] using hv
    have hn : (137 : ℤ) ∣ Quaternion.normSq (wordQuaternion (w ++ [a])) := by
      rw [normSq_wordQuaternion, hw, pow_succ']
      exact dvd_mul_right _ _
    have ha := coordinatesDvd_of_right_factor a
      (show wordQuaternion w * a.val = wordQuaternion (w ++ [a]) by simp)
    have hb : CoordinatesDvd 137 (wordQuaternion (w ++ [a]) * star b.val) := by
      have hvb := coordinatesDvd_of_right_factor b
        (show wordQuaternion v * b.val = wordQuaternion (v ++ [b]) by simp)
      rcases he with he | he
      · simpa only [he] using hvb
      · rw [he, neg_mul, coordinatesDvd_neg_iff]
        exact hvb
    have hab := rightFactor_divisibility_unique (wordQuaternion (w ++ [a])) hn
      (primitive_wordQuaternion _ hrw) ha hb
    subst b
    have hane : a.val ≠ 0 := by
      intro h
      have hh := normSq_eq_of_mem a.property
      rw [h, map_zero] at hh
      norm_num at hh
    have he' : wordQuaternion w = wordQuaternion v ∨
        wordQuaternion w = -wordQuaternion v := by
      simp only [wordQuaternion_append, wordQuaternion_singleton] at he
      rcases he with he | he
      · exact Or.inl (mul_right_cancel₀ hane he)
      · rw [← neg_mul] at he
        exact Or.inr (mul_right_cancel₀ hane he)
    have hvw := ih w v hw' hv' (List.IsChain.left_of_append hrw)
      (List.IsChain.left_of_append hrv) he'
    rw [hvw]

/-- Normalize the central sign using the nonzero odd real coordinate. -/
def positiveWordQuaternion (w : List IntegerGenerator) : Quaternion ℤ :=
  if 0 < (wordQuaternion w).re then wordQuaternion w else -wordQuaternion w

theorem positiveWordQuaternion_eq_or_neg (w : List IntegerGenerator) :
    positiveWordQuaternion w = wordQuaternion w ∨
      positiveWordQuaternion w = -wordQuaternion w := by
  unfold positiveWordQuaternion
  split_ifs <;> simp

theorem positiveWordQuaternion_normSq (w : List IntegerGenerator) :
    Quaternion.normSq (positiveWordQuaternion w) = (137 : ℤ)^w.length := by
  rcases positiveWordQuaternion_eq_or_neg w with h | h <;>
    simp only [h, Quaternion.normSq_neg, normSq_wordQuaternion]

theorem positiveWordQuaternion_parity (w : List IntegerGenerator) :
    LPSParity (positiveWordQuaternion w) := by
  rcases positiveWordQuaternion_eq_or_neg w with h | h
  · rw [h]; exact wordQuaternion_lpsParity w
  · rw [h]; exact (wordQuaternion_lpsParity w).neg

theorem positiveWordQuaternion_re_pos (w : List IntegerGenerator) :
    0 < (positiveWordQuaternion w).re := by
  have hodd := Int.odd_iff.mp (wordQuaternion_lpsParity w).1
  unfold positiveWordQuaternion
  split_ifs with h
  · exact h
  · simp only [Quaternion.re_neg]
    omega

theorem positiveWordQuaternion_primitive (w : List IntegerGenerator)
    (hr : WordIsReduced w) : ¬ CoordinatesDvd 137 (positiveWordQuaternion w) := by
  rcases positiveWordQuaternion_eq_or_neg w with h | h <;>
    simpa only [h, coordinatesDvd_neg_iff] using primitive_wordQuaternion w hr

theorem positiveWordQuaternion_eq_of_positive (a : Quaternion ℤ)
    (ha : 0 < a.re) (w : List IntegerGenerator)
    (he : a = wordQuaternion w ∨ a = -wordQuaternion w) :
    positiveWordQuaternion w = a := by
  rcases he with he | he
  · have h : 0 < (wordQuaternion w).re := by simpa only [he] using ha
    simp only [positiveWordQuaternion, ite_eq_left h, he]
  · have h : ¬ 0 < (wordQuaternion w).re := by
      rw [he, Quaternion.re_neg] at ha
      omega
    simp only [positiveWordQuaternion, ite_eq_right h, he]

theorem positiveWordQuaternion_injective (n : ℕ) :
    Function.Injective (fun w : ReducedWord n => positiveWordQuaternion w.val.val) := by
  intro w v h
  apply Subtype.ext
  apply Subtype.ext
  apply eq_of_wordQuaternion_eq_or_neg n _ _ w.val.property v.val.property w.property v.property
  rcases positiveWordQuaternion_eq_or_neg w.val.val with hw | hw <;>
    rcases positiveWordQuaternion_eq_or_neg v.val.val with hv | hv
  · exact Or.inl (hw.symm.trans (h.trans hv))
  · exact Or.inr (hw.symm.trans (h.trans hv))
  · right
    have hh := congrArg Neg.neg (hw.symm.trans (h.trans hv))
    simpa only [neg_neg] using hh
  · left
    exact neg_injective (hw.symm.trans (h.trans hv))

end IntervalsTuran.OriginalProof.Section2.LPS
