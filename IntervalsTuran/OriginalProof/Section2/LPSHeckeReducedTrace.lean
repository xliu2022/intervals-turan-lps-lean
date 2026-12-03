/-
Copyright (c) 2026 Xizhi Liu.
The group-algebra recurrence argument adapts QudeLeap2026's
LPSHeckeReducedWords.lean at commit
c0ff74952c65b48e2ba5430fc4dfa4459d120440 of QudeLeap/Lean-QECert.
Released under Apache 2.0; see LICENSE and OriginalProof/Vendor/QECert/LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSReducedWordRecurrence
public import IntervalsTuran.OriginalProof.Section2.CayleyTraceSplit
public import IntervalsTuran.OriginalProof.Section2.LPSPowerTrace

/-!
# Actual Hecke traces count alternating reduced LPS spheres

The operator throughout is the full, uncentered adjacency on the actual
finite LPS group. The Hecke trace identity is obtained from the finite
nonbacktracking recurrence and the right regular representation.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
set_option maxHeartbeats 1600000

open scoped BigOperators

namespace IntervalsTuran.OriginalProof.Section2.LPS.Nonbacktracking

variable {G : Type*} [Group G]

noncomputable local instance : DecidableEq G := Classical.decEq _

/-- The finite Hecke element, evaluated at the actual group-algebra generator sum. -/
noncomputable def heckeElement (a : Labeling G) (n : ℕ) : MonoidAlgebra ℝ G :=
  Polynomial.aeval (cayleyGeneratorSum a.label) (Hecke.polynomial 137 n)

@[simp] theorem heckeElement_zero (a : Labeling G) : heckeElement a 0 = 1 := by
  simp [heckeElement, Hecke.polynomial]

@[simp] theorem heckeElement_one (a : Labeling G) :
    heckeElement a 1 = cayleyGeneratorSum a.label := by
  simp [heckeElement, Hecke.polynomial]

theorem heckeElement_add_two (a : Labeling G) (n : ℕ) :
    heckeElement a (n + 2) =
      cayleyGeneratorSum a.label * heckeElement a (n + 1) -
        branching • heckeElement a n := by
  simp only [heckeElement, Hecke.polynomial,
    QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_add_two,
    map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C]
  congr 1
  rw [← Algebra.smul_def]
  exact Nat.cast_smul_eq_nsmul ℝ 137 _

/-- The alternating reduced spheres are exactly the evaluated Hecke polynomial. -/
theorem heckeElement_eq_alternating (a : Labeling G) (n : ℕ) :
    heckeElement a n = lpsAlternatingReducedWordElement a n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n hn hnOne =>
    rw [heckeElement_add_two, hn, hnOne]
    exact (eq_sub_iff_add_eq.mpr
      (cayleyGeneratorSum_mul_lpsAlternatingReducedWordElement_add_one a n).symm).symm

section Finite

/-- Right translation on the actual Euclidean function space. -/
def rightTranslation (g : G) : Module.End ℝ (EuclideanSpace ℝ G) where
  toFun f := WithLp.toLp 2 (fun u => f (u * g))
  map_add' f h := by ext u; rfl
  map_smul' c f := by ext u; rfl

@[simp] theorem rightTranslation_apply (g : G) (f : EuclideanSpace ℝ G) (u : G) :
    rightTranslation g f u = f (u * g) := rfl

/-- The multiplication convention agrees with composition of right translations. -/
def rightTranslationHom : G →* Module.End ℝ (EuclideanSpace ℝ G) where
  toFun := rightTranslation
  map_one' := by ext f u; simp
  map_mul' s t := by ext f u; simp [mul_assoc]

/-- The real group algebra acting on the full Euclidean function space. -/
noncomputable def rightAction : MonoidAlgebra ℝ G →ₐ[ℝ]
    Module.End ℝ (EuclideanSpace ℝ G) :=
  MonoidAlgebra.lift ℝ _ G rightTranslationHom

@[simp] theorem rightAction_single_apply (g : G) (c : ℝ)
    (f : EuclideanSpace ℝ G) (u : G) :
    rightAction (MonoidAlgebra.single g c) f u = c * f (u * g) := by
  simp [rightAction, rightTranslationHom, rightTranslation]

theorem rightAction_generatorSum_apply (a : Labeling G)
    (f : EuclideanSpace ℝ G) (u : G) :
    rightAction (cayleyGeneratorSum a.label) f u =
      ∑ t : IntegerGenerator, f (u * a.label t) := by
  simp [cayleyGeneratorSum]

/-- Every diagonal coefficient of the regular action is the identity coefficient. -/
theorem rightAction_diagonal (a : MonoidAlgebra ℝ G) (u : G) :
    rightAction a (WithLp.toLp 2 (fun v => if v = u then (1 : ℝ) else 0)) u =
      a.coeff 1 := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    change rightAction (MonoidAlgebra.single g 1)
      (WithLp.toLp 2 (fun v => if v = u then (1 : ℝ) else 0)) u = _
    simp [Finsupp.single_apply, eq_comm]
  | add a b ha hb => simp [ha, hb]
  | smul c a ha => simp [ha]

variable [Fintype G]

/-- The actual full-space trace is the group order times the identity coefficient. -/
theorem trace_rightAction (a : MonoidAlgebra ℝ G) :
    LinearMap.trace ℝ (EuclideanSpace ℝ G) (rightAction a) =
      (Fintype.card G : ℝ) * a.coeff 1 := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun G ℝ)]
  simp only [EuclideanSpace.basisFun_inner]
  have hb (u : G) : EuclideanSpace.basisFun G ℝ u =
      WithLp.toLp 2 (fun v => if v = u then (1 : ℝ) else 0) := by
    ext v
    simp [EuclideanSpace.basisFun_apply, eq_comm]
  simp_rw [hb, rightAction_diagonal]
  simp

end Finite

end IntervalsTuran.OriginalProof.Section2.LPS.Nonbacktracking

namespace IntervalsTuran.OriginalProof.Section2.LPS

open Nonbacktracking

/-- Actual finite-group labeling of the original integral quaternion directions. -/
def concreteLabeling (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    Labeling (PSL2 q) where
  label := generatorPSL q hq D
  conjugate := generatorPSL_conjugate q hq D

/-- Literal arithmetic count of reduced length-`n` words returning in the quotient. -/
noncomputable def closedReducedWordCount (q n : ℕ) : ℕ := by
  classical
  exact ((lpsReducedWords n).filter fun w =>
    (q : ℤ) ∣ (wordQuaternion w.val).imI ∧
    (q : ℤ) ∣ (wordQuaternion w.val).imJ ∧
    (q : ℤ) ∣ (wordQuaternion w.val).imK).card

/-- The exact same-parity closed-word count in the Hecke operator. -/
noncomputable def alternatingClosedReducedWordCount (q : ℕ) : ℕ → ℕ
  | 0 => closedReducedWordCount q 0
  | 1 => closedReducedWordCount q 1
  | n + 2 => closedReducedWordCount q (n + 2) + alternatingClosedReducedWordCount q n

@[simp] theorem alternatingClosedReducedWordCount_zero (q : ℕ) :
    alternatingClosedReducedWordCount q 0 = closedReducedWordCount q 0 := rfl

@[simp] theorem alternatingClosedReducedWordCount_one (q : ℕ) :
    alternatingClosedReducedWordCount q 1 = closedReducedWordCount q 1 := rfl

@[simp] theorem alternatingClosedReducedWordCount_add_two (q n : ℕ) :
    alternatingClosedReducedWordCount q (n + 2) =
      closedReducedWordCount q (n + 2) + alternatingClosedReducedWordCount q n := rfl

theorem alternatingClosedReducedWordCount_even (q n : ℕ) :
    alternatingClosedReducedWordCount q (2 * n) =
      ∑ k ∈ Finset.range (n + 1), closedReducedWordCount q (2 * k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega,
      alternatingClosedReducedWordCount_add_two, ih,
      Finset.sum_range_succ (n := n + 1)]
    simp [Nat.mul_add, add_comm]

theorem alternatingClosedReducedWordCount_odd (q n : ℕ) :
    alternatingClosedReducedWordCount q (2 * n + 1) =
      ∑ k ∈ Finset.range (n + 1), closedReducedWordCount q (2 * k + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega,
      alternatingClosedReducedWordCount_add_two, ih,
      Finset.sum_range_succ (n := n + 1)]
    simp [Nat.mul_add, add_comm, add_left_comm]

/-- The modular group return criterion is exactly the integral divisibility count. -/
theorem concrete_closedReducedWords_card (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) :
    (lpsClosedReducedWords (concreteLabeling q hq D) n).card =
      closedReducedWordCount q n := by
  classical
  unfold lpsClosedReducedWords closedReducedWordCount
  congr 1
  apply Finset.filter_congr
  intro w _
  change wordPSL q hq D w.val = 1 ↔ _
  exact wordPSL_eq_one_iff q hq D w.val

theorem concrete_alternatingClosedReducedWordCount (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (n : ℕ) :
    lpsAlternatingClosedReducedWordCount (concreteLabeling q hq D) n =
      alternatingClosedReducedWordCount q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [lpsAlternatingClosedReducedWordCount, concrete_closedReducedWords_card]
  | one => simp [lpsAlternatingClosedReducedWordCount, concrete_closedReducedWords_card]
  | more n hn _ =>
    simp [lpsAlternatingClosedReducedWordCount, concrete_closedReducedWords_card, hn]

/-- The regular action of the concrete generator sum is the actual full adjacency. -/
theorem rightAction_concrete_generatorSum (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) :
    rightAction (cayleyGeneratorSum (concreteLabeling q hq D).label) =
      (cayley q hq D).adjacencyLinear := by
  apply LinearMap.ext
  intro f
  apply WithLp.ofLp_injective 2
  funext u
  change rightAction (cayleyGeneratorSum (concreteLabeling q hq D).label) f u =
    (cayley q hq D).adjacency f u
  rw [rightAction_generatorSum_apply]
  exact (cayley_adjacency_eq_generator_sum q hq D f u).symm

/-- Polynomial evaluation commutes with the actual regular representation. -/
theorem rightAction_concrete_heckeElement (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) :
    rightAction (heckeElement (concreteLabeling q hq D) n) =
      Polynomial.aeval (cayley q hq D).adjacencyLinear (Hecke.polynomial 137 n) := by
  rw [heckeElement, ← Polynomial.aeval_algHom_apply, rightAction_concrete_generatorSum]
  rfl

/-- Every diagonal entry of the actual Hecke operator is the same concrete count. -/
theorem cayley_hecke_diagonal_eq_count (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) (u : PSL2 q) :
    (Polynomial.aeval (cayley q hq D).adjacencyLinear (Hecke.polynomial 137 n))
      (WithLp.toLp 2 (fun v => if v = u then (1 : ℝ) else 0)) u =
      (alternatingClosedReducedWordCount q n : ℝ) := by
  classical
  rw [← rightAction_concrete_heckeElement]
  change rightAction (heckeElement (concreteLabeling q hq D) n)
    (WithLp.toLp 2 (fun v : PSL2 q => if v = u then (1 : ℝ) else 0)) u = _
  rw [rightAction_diagonal, heckeElement_eq_alternating,
    coeff_lpsAlternatingReducedWordElement_one, concrete_alternatingClosedReducedWordCount]

/-- Exact full-space LPS Hecke trace in terms of actual closed reduced words. -/
theorem cayley_hecke_trace_eq_count (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (cayley q hq D).Vertex)
      (Polynomial.aeval (cayley q hq D).adjacencyLinear (Hecke.polynomial 137 n)) =
      ((cayley q hq D).order : ℝ) * (alternatingClosedReducedWordCount q n : ℝ) := by
  rw [← rightAction_concrete_heckeElement]
  change LinearMap.trace ℝ (EuclideanSpace ℝ (PSL2 q))
    (rightAction (heckeElement (concreteLabeling q hq D) n)) = _
  rw [trace_rightAction, heckeElement_eq_alternating,
    coeff_lpsAlternatingReducedWordElement_one, concrete_alternatingClosedReducedWordCount]
  rfl

/-- Even Hecke trace as the finite sum of closed reduced-word spheres. -/
theorem cayley_hecke_even_trace_eq_count (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (cayley q hq D).Vertex)
      (Polynomial.aeval (cayley q hq D).adjacencyLinear (Hecke.polynomial 137 (2 * n))) =
      ((cayley q hq D).order : ℝ) *
        ∑ k ∈ Finset.range (n + 1), (closedReducedWordCount q (2 * k) : ℝ) := by
  rw [cayley_hecke_trace_eq_count, alternatingClosedReducedWordCount_even, Nat.cast_sum]

/-- Sequence specialization of the genuine full adjacency Hecke trace. -/
theorem sequence_hecke_trace_eq_count (j n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (sequenceGraph j).Vertex)
      (Polynomial.aeval (sequenceGraph j).adjacencyLinear (Hecke.polynomial 137 n)) =
      ((sequenceGraph j).order : ℝ) *
        (alternatingClosedReducedWordCount (primeSequence j) n : ℝ) := by
  let : Fact (primeSequence j).Prime := ⟨(primeSequence_spec j).1⟩
  exact cayley_hecke_trace_eq_count (primeSequence j) (primeSequence_spec j).2.1
    (chosenRoots (primeSequence j) (primeSequence_spec j).2.1 (primeSequence_spec j).2.2) n

/-- The true zero-sum trace removes one constant eigenmode and no extra zero mode. -/
theorem sequence_zeroSumHeckeTrace_eq_reduced_count (j n : ℕ) :
    (sequenceGraph j).zeroSumHeckeTrace 137 n =
      ((sequenceGraph j).order : ℝ) *
        (alternatingClosedReducedWordCount (primeSequence j) n : ℝ) -
      ∑ k ∈ Finset.range (n + 1), (137 : ℝ)^k := by
  rw [sequence_zeroSumHeckeTrace_eq_full_sub_geomSum, sequence_hecke_trace_eq_count]

end IntervalsTuran.OriginalProof.Section2.LPS
