/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSWalkArithmetic
public import IntervalsTuran.OriginalProof.Section2.LPSFamily
public import Mathlib.Algebra.BigOperators.Group.Finset.Pi
public import Mathlib.Data.List.OfFn

/-!
# Actual adjacency powers as quaternion-word counts

These are identities for the concrete original LPS Cayley graph. They
connect its adjacency operator with finite words in the original integer
quaternions and the exact modular return condition proved in
`LPSWalkArithmetic`. Ordinary adjacency powers count all words, including
backtracking; a Hecke trace formula requires a separate reduced-word step.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2000

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped BigOperators

theorem cayley_adjacency_eq_of_rootData (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D E : RootData q) (f : PSL2 q → ℝ) :
    (cayley q hq D).adjacency f = (cayley q hq E).adjacency f := by
  funext u
  change PSL2 q at u
  change (∑ s ∈ generators q hq D, f (u * s)) =
    ∑ s ∈ generators q hq E, f (u * s)
  rw [generators_eq_of_rootData q hq D E]

theorem cayley_zeroSumBound_iff_of_rootData (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D E : RootData q) (θ : ℝ) :
    (cayley q hq D).HasZeroSumBound θ ↔ (cayley q hq E).HasZeroSumBound θ := by
  simp only [Spectral.FiniteCayley.HasZeroSumBound, Spectral.FiniteCayley.l2Norm,
    Spectral.FiniteCayley.adjacency, cayley, generators_eq_of_rootData q hq D E]

theorem cayley_adjacency_eq_generator_sum (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (f : PSL2 q → ℝ) (u : PSL2 q) :
    (cayley q hq D).adjacency f u =
      ∑ a : IntegerGenerator, f (u * generatorPSL q hq D a) := by
  exact sum_generators q hq D (fun s => f (u * s))

theorem sum_words_succ {M : Type*} [AddCommMonoid M] (n : ℕ)
    (f : (Fin (n + 1) → IntegerGenerator) → M) :
    (∑ w, f w) = ∑ a : IntegerGenerator, ∑ w : Fin n → IntegerGenerator, f (Fin.cons a w) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => IntegerGenerator)).sum_comp f]
  exact Fintype.sum_prod_type _

/-- Expansion of an actual adjacency iterate as a sum over all words. -/
theorem cayley_adjacency_iterate (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) (f : PSL2 q → ℝ) (u : PSL2 q) :
    ((cayley q hq D).adjacency^[n]) f u =
      ∑ w : Fin n → IntegerGenerator, f (u * wordPSL q hq D (List.ofFn w)) := by
  classical
  induction n generalizing u with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', cayley_adjacency_eq_generator_sum, sum_words_succ]
    apply Finset.sum_congr rfl
    intro a _
    rw [ih]
    apply Finset.sum_congr rfl
    intro w _
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, wordPSL_cons, mul_assoc]

/-- The literal all-word return count, with no quotient by word equivalence. -/
noncomputable def closedWordCount (q : ℕ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w : Fin n → IntegerGenerator =>
    (q : ℤ) ∣ (wordQuaternion (List.ofFn w)).imI ∧
    (q : ℤ) ∣ (wordQuaternion (List.ofFn w)).imJ ∧
    (q : ℤ) ∣ (wordQuaternion (List.ofFn w)).imK)).card

theorem cayley_return_iterate_eq_count (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) :
    ((cayley q hq D).adjacency^[n]) (fun v => if v = 1 then (1 : ℝ) else 0) 1 =
      (closedWordCount q n : ℝ) := by
  classical
  rw [cayley_adjacency_iterate]
  simp only [one_mul, wordPSL_eq_one_iff q hq D, closedWordCount]
  rw [← Finset.sum_boole]

/-- Every diagonal entry of an adjacency power is the same concrete
arithmetic return count, as follows from the Cayley translation action. -/
theorem cayley_diagonal_iterate_eq_count (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) (u : PSL2 q) :
    ((cayley q hq D).adjacency^[n]) (fun v => if v = u then (1 : ℝ) else 0) u =
      (closedWordCount q n : ℝ) := by
  classical
  rw [cayley_adjacency_iterate]
  simp only [mul_eq_left, wordPSL_eq_one_iff q hq D, closedWordCount]
  rw [← Finset.sum_boole]

end IntervalsTuran.OriginalProof.Section2.LPS
