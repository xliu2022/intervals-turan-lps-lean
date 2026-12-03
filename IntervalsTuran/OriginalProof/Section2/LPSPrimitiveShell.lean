/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSReducedWords
public import IntervalsTuran.OriginalProof.Section2.LPSQuaternionShell

/-!
# The exact finite equivalence between reduced words and primitive shells

Normalizing the central sign is necessary: the raw product of positive-real
generators can have negative real coordinate. After this normalization,
reduced words of length `n` are in bijection with the actual primitive
positive-odd integer quaternions of norm `137^n`. The bijection also
preserves the concrete congruence condition for a closed LPS walk.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace IntervalsTuran.OriginalProof.Section2.LPS

noncomputable section

local instance (w : List IntegerGenerator) : Decidable (WordIsReduced w) :=
  Classical.propDecidable _

def reducedWordToPrimitiveShell (n : ℕ) (w : ReducedWord n) : PrimitiveShell n :=
  ⟨⟨positiveWordQuaternion w.val.val,
    ⟨by simpa only [w.val.property] using positiveWordQuaternion_normSq w.val.val,
      positiveWordQuaternion_re_pos w.val.val,
      (positiveWordQuaternion_parity w.val.val).1⟩⟩,
    positiveWordQuaternion_primitive w.val.val w.property⟩

theorem reducedWordToPrimitiveShell_injective (n : ℕ) :
    Function.Injective (reducedWordToPrimitiveShell n) := by
  intro w v h
  apply positiveWordQuaternion_injective n
  exact congrArg (fun a : PrimitiveShell n => a.val.val) h

theorem reducedWordToPrimitiveShell_surjective (n : ℕ) :
    Function.Surjective (reducedWordToPrimitiveShell n) := by
  intro a
  obtain ⟨w, hw, hr, he⟩ := exists_reduced_wordQuaternion_eq_or_neg n a.val.val
    a.val.property.1 (normalizedShell_parity a.val) a.property
  let v : ReducedWord n := ⟨⟨w, hw⟩, hr⟩
  refine ⟨v, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  exact positiveWordQuaternion_eq_of_positive a.val.val a.val.property.2.1 w he

def reducedWordPrimitiveShellEquiv (n : ℕ) : ReducedWord n ≃ PrimitiveShell n :=
  Equiv.ofBijective (reducedWordToPrimitiveShell n)
    ⟨reducedWordToPrimitiveShell_injective n, reducedWordToPrimitiveShell_surjective n⟩

theorem primitiveShellCount_eq_reducedWords (n : ℕ) :
    primitiveShellCount n = Fintype.card (ReducedWord n) :=
  (Fintype.card_congr (reducedWordPrimitiveShellEquiv n)).symm

theorem positiveWordQuaternion_return_iff (q : ℕ) (w : List IntegerGenerator) :
    ((q : ℤ) ∣ (positiveWordQuaternion w).imI ∧
      (q : ℤ) ∣ (positiveWordQuaternion w).imJ ∧
      (q : ℤ) ∣ (positiveWordQuaternion w).imK) ↔
    ((q : ℤ) ∣ (wordQuaternion w).imI ∧
      (q : ℤ) ∣ (wordQuaternion w).imJ ∧
      (q : ℤ) ∣ (wordQuaternion w).imK) := by
  rcases positiveWordQuaternion_eq_or_neg w with h | h <;> simp [h]

theorem wordPSL_eq_one_iff_positive_return (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (w : List IntegerGenerator) :
    wordPSL q hq D w = 1 ↔
      (q : ℤ) ∣ (positiveWordQuaternion w).imI ∧
      (q : ℤ) ∣ (positiveWordQuaternion w).imJ ∧
      (q : ℤ) ∣ (positiveWordQuaternion w).imK := by
  rw [positiveWordQuaternion_return_iff, wordPSL_eq_one_iff]

abbrev ClosedReducedWord (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) :=
  {w : ReducedWord n // wordPSL q hq D w.val.val = 1}

noncomputable instance closedReducedWordFintype (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) : Fintype (ClosedReducedWord q hq D n) := by
  classical
  exact Subtype.fintype _

def closedReducedWordToPrimitiveClosedShell (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) (w : ClosedReducedWord q hq D n) :
    PrimitiveClosedShell q n :=
  ⟨⟨(reducedWordToPrimitiveShell n w.val).val,
    (wordPSL_eq_one_iff_positive_return q hq D w.val.val.val).mp w.property⟩,
    (reducedWordToPrimitiveShell n w.val).property⟩

theorem closedReducedWordToPrimitiveClosedShell_injective (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (n : ℕ) :
    Function.Injective (closedReducedWordToPrimitiveClosedShell q hq D n) := by
  intro w v h
  apply Subtype.ext
  apply positiveWordQuaternion_injective n
  exact congrArg (fun a : PrimitiveClosedShell q n => a.val.val.val) h

theorem closedReducedWordToPrimitiveClosedShell_surjective (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (n : ℕ) :
    Function.Surjective (closedReducedWordToPrimitiveClosedShell q hq D n) := by
  intro a
  obtain ⟨w, hw⟩ := reducedWordToPrimitiveShell_surjective n ⟨a.val.val, a.property⟩
  have he : positiveWordQuaternion w.val.val = a.val.val.val :=
    congrArg (fun b : PrimitiveShell n => b.val.val) hw
  have hclosed : wordPSL q hq D w.val.val = 1 := by
    apply (wordPSL_eq_one_iff_positive_return q hq D w.val.val).mpr
    rw [he]
    exact a.val.property
  refine ⟨⟨w, hclosed⟩, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  exact he

def closedReducedWordPrimitiveClosedShellEquiv (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (n : ℕ) :
    ClosedReducedWord q hq D n ≃ PrimitiveClosedShell q n :=
  Equiv.ofBijective (closedReducedWordToPrimitiveClosedShell q hq D n)
    ⟨closedReducedWordToPrimitiveClosedShell_injective q hq D n,
      closedReducedWordToPrimitiveClosedShell_surjective q hq D n⟩

theorem primitiveClosedShellCount_eq_closedReducedWords (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (n : ℕ) :
    primitiveClosedShellCount q n = Fintype.card (ClosedReducedWord q hq D n) :=
  (Fintype.card_congr (closedReducedWordPrimitiveClosedShellEquiv q hq D n)).symm

theorem closedReducedWord_card_eq_arithmetic_filter (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (n : ℕ) :
    Fintype.card (ClosedReducedWord q hq D n) =
      (Finset.univ.filter (fun w : List.Vector IntegerGenerator n => WordIsReduced w.val ∧
        (q : ℤ) ∣ (wordQuaternion w.val).imI ∧
        (q : ℤ) ∣ (wordQuaternion w.val).imJ ∧
        (q : ℤ) ∣ (wordQuaternion w.val).imK)).card := by
  classical
  let e : ClosedReducedWord q hq D n ≃
      {w : List.Vector IntegerGenerator n // WordIsReduced w.val ∧
        (q : ℤ) ∣ (wordQuaternion w.val).imI ∧
        (q : ℤ) ∣ (wordQuaternion w.val).imJ ∧
        (q : ℤ) ∣ (wordQuaternion w.val).imK} :=
    { toFun := fun w => ⟨w.val.val, w.val.property,
        (wordPSL_eq_one_iff q hq D w.val.val.val).mp w.property⟩
      invFun := fun w => ⟨⟨w.val, w.property.1⟩,
        (wordPSL_eq_one_iff q hq D w.val.val).mpr w.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_subtype _)

end

end IntervalsTuran.OriginalProof.Section2.LPS
