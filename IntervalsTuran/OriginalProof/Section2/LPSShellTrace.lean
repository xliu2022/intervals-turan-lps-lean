/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSPrimitiveShell
public import IntervalsTuran.OriginalProof.Section2.LPSQuadraticCount
public import IntervalsTuran.OriginalProof.Section2.LPSHeckeReducedTrace

/-!
# The exact LPS arithmetic trace identity for the original graph sequence

Primitive quaternion shells are reduced-word spheres. Removing a common
coordinate factor `137` lowers the norm exponent by two, which gives the
same recurrence as the alternating reduced spheres in the Hecke operator.
The sign symmetry then identifies the actual quadratic representation
count with twice the diagonal Hecke coefficient.

Consequently the only estimate in the last section is an explicit
arithmetic coefficient-growth hypothesis. No connectivity, factorization,
trace-identity or finite-dimensional spectral premise is left implicit.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

open Filter Asymptotics
open scoped BigOperators

namespace IntervalsTuran.OriginalProof.Section2.LPS

theorem primitiveClosedShellCount_eq_closedReducedWordCount (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (n : ℕ) :
    primitiveClosedShellCount q n = closedReducedWordCount q n := by
  classical
  rw [primitiveClosedShellCount_eq_closedReducedWords q hq D,
    closedReducedWord_card_eq_arithmetic_filter q hq D]
  unfold closedReducedWordCount Nonbacktracking.lpsReducedWords
  rw [Finset.filter_filter]

/-- Exact arithmetic orbit count after the Hecke backtracking correction. -/
theorem alternatingClosedReducedWordCount_eq_closedShellCount
    (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) (n : ℕ) :
    alternatingClosedReducedWordCount q n = closedShellCount q n := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [alternatingClosedReducedWordCount_zero,
      ← primitiveClosedShellCount_eq_closedReducedWordCount q hq D,
      ← closedShellCount_zero_eq_primitive]
  | one =>
    rw [alternatingClosedReducedWordCount_one,
      ← primitiveClosedShellCount_eq_closedReducedWordCount q hq D,
      ← closedShellCount_one]
  | more n hn _ =>
    rw [alternatingClosedReducedWordCount_add_two, hn,
      closedShellCount_add_two q hq, primitiveClosedShellCount_eq_closedReducedWordCount q hq D]

theorem cayley_hecke_trace_eq_closedShellCount (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (cayley q hq D).Vertex)
      (Polynomial.aeval (cayley q hq D).adjacencyLinear (Hecke.polynomial 137 n)) =
      ((cayley q hq D).order : ℝ) * (closedShellCount q n : ℝ) := by
  rw [cayley_hecke_trace_eq_count, alternatingClosedReducedWordCount_eq_closedShellCount q hq D]

/-- The original LPS trace formula, with literal integer representation
counts and mathlib's actual full-space trace. -/
theorem twice_cayley_hecke_trace_eq_representationCount
    (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) (n : ℕ) :
    2 * LinearMap.trace ℝ (EuclideanSpace ℝ (cayley q hq D).Vertex)
      (Polynomial.aeval (cayley q hq D).adjacencyLinear (Hecke.polynomial 137 n)) =
      ((cayley q hq D).order : ℝ) * (quadraticRepresentationCount q n : ℝ) := by
  rw [cayley_hecke_trace_eq_closedShellCount,
    quadraticRepresentationCount_eq_twice_closedShellCount q n hq]
  push_cast
  ring

theorem cayley_hecke_trace_eq_representationCount
    (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) (n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (cayley q hq D).Vertex)
      (Polynomial.aeval (cayley q hq D).adjacencyLinear (Hecke.polynomial 137 n)) =
      ((cayley q hq D).order : ℝ) / 2 * (quadraticRepresentationCount q n : ℝ) := by
  have h := twice_cayley_hecke_trace_eq_representationCount q hq D n
  linarith

theorem sequence_hecke_trace_eq_representationCount (j n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (sequenceGraph j).Vertex)
      (Polynomial.aeval (sequenceGraph j).adjacencyLinear (Hecke.polynomial 137 n)) =
      ((sequenceGraph j).order : ℝ) / 2 *
        (quadraticRepresentationCount (primeSequence j) n : ℝ) := by
  let : Fact (primeSequence j).Prime := ⟨(primeSequence_spec j).1⟩
  exact cayley_hecke_trace_eq_representationCount (primeSequence j) (primeSequence_spec j).2.1
    (chosenRoots (primeSequence j) (primeSequence_spec j).2.1 (primeSequence_spec j).2.2) n

/-- The exact residual after removing precisely one constant eigenmode. -/
theorem sequence_zeroSumHeckeTrace_eq_quadraticCount (j n : ℕ) :
    (sequenceGraph j).zeroSumHeckeTrace 137 n =
      ((sequenceGraph j).order : ℝ) / 2 *
        (quadraticRepresentationCount (primeSequence j) n : ℝ) -
      ∑ k ∈ Finset.range (n + 1), (137 : ℝ)^k := by
  rw [sequence_zeroSumHeckeTrace_eq_full_sub_geomSum, sequence_hecke_trace_eq_representationCount]

noncomputable def quadraticResidual (j n : ℕ) : ℝ :=
  (quadraticRepresentationCount (primeSequence j) n : ℝ) -
    2 / ((sequenceGraph j).order : ℝ) * ∑ k ∈ Finset.range (n + 1), (137 : ℝ)^k

theorem sequence_zeroSumHeckeTrace_eq_quadraticResidual (j n : ℕ) :
    (sequenceGraph j).zeroSumHeckeTrace 137 n =
      ((sequenceGraph j).order : ℝ) / 2 * quadraticResidual j n := by
  rw [sequence_zeroSumHeckeTrace_eq_quadraticCount]
  dsimp [quadraticResidual]
  field_simp [(sequenceGraph j).order_real_ne_zero]

/-- The remaining original LPS number-theoretic estimate, restricted to
the even powers needed by the spectral argument. Constants may depend on
the fixed residue prime and on the chosen exponential rate. -/
def SequenceQuadraticResidualGrowth : Prop :=
  ∀ j, ∀ t : ℝ, Real.sqrt 137 < t →
    (fun n : ℕ => quadraticResidual j (2 * n)) =O[atTop]
      fun n : ℕ => t^(2 * n)

theorem sequenceHeckeTraceGrowth_of_quadraticResidualGrowth
    (h : SequenceQuadraticResidualGrowth) : SequenceZeroSumHeckeTraceGrowth := by
  intro j t ht
  simpa only [sequence_zeroSumHeckeTrace_eq_quadraticResidual] using
    (h j t ht).const_mul_left (((sequenceGraph j).order : ℝ) / 2)

/-- The actual arithmetic residual estimate supplies the full zero-sum
bound, with every algebraic and spectral conversion already proved. -/
theorem sequenceZeroSumBound_of_quadraticResidualGrowth
    (h : SequenceQuadraticResidualGrowth) : SequenceZeroSumBound :=
  sequenceZeroSumBound_of_heckeTraceGrowth
    (sequenceHeckeTraceGrowth_of_quadraticResidualGrowth h)

end IntervalsTuran.OriginalProof.Section2.LPS
