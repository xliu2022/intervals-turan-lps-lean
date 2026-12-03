/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSWalkOperator
public import IntervalsTuran.OriginalProof.Section2.SpectralEigenvalues
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# Ordinary power traces of the concrete LPS adjacency

The trace here is mathlib's linear-algebra trace of the actual real
adjacency operator, not a newly stipulated scalar. Its diagonal entries
are the quaternion-word counts from `LPSWalkOperator`.

These are ordinary moments `Tr(A^n)`. They are distinct from the Hecke
polynomial traces in the final LPS arithmetic argument.
-/

@[expose] public section

open scoped BigOperators

namespace IntervalsTuran.Spectral.FiniteCayley

theorem adjacencyLinear_pow_apply (G : FiniteCayley) (n : ℕ)
    (f : EuclideanSpace ℝ G.Vertex) (u : G.Vertex) :
    (G.adjacencyLinear^n) f u = (G.adjacency^[n]) f u := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, Function.iterate_succ_apply']
    change (∑ s ∈ G.generators, (G.adjacencyLinear^n) f (u * s)) =
      ∑ s ∈ G.generators, (G.adjacency^[n]) f (u * s)
    exact Finset.sum_congr rfl (fun s _ => ih (u * s))

theorem trace_adjacencyLinear_pow_eq_diagonal (G : FiniteCayley) (n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ G.Vertex) (G.adjacencyLinear^n) =
      ∑ u, (G.adjacency^[n]) (fun v => if v = u then (1 : ℝ) else 0) u := by
  classical
  rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun G.Vertex ℝ)]
  apply Finset.sum_congr rfl
  intro u _
  rw [EuclideanSpace.basisFun_inner, G.adjacencyLinear_pow_apply]
  apply congrArg (fun f : G.Vertex → ℝ => (G.adjacency^[n]) f u)
  funext v
  simp [EuclideanSpace.basisFun_apply, eq_comm]

end IntervalsTuran.Spectral.FiniteCayley

namespace IntervalsTuran.OriginalProof.Section2.LPS

set_option backward.isDefEq.respectTransparency false

theorem cayley_trace_pow_eq_count (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (cayley q hq D).Vertex)
      ((cayley q hq D).adjacencyLinear^n) =
      ((cayley q hq D).order : ℝ) * (closedWordCount q n : ℝ) := by
  rw [(cayley q hq D).trace_adjacencyLinear_pow_eq_diagonal]
  change (∑ u : PSL2 q,
    ((cayley q hq D).adjacency^[n]) (fun v => if v = u then (1 : ℝ) else 0) u) = _
  simp only [cayley_diagonal_iterate_eq_count q hq D n, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rfl

theorem cayley_trace_pow_eq_arithmetic (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (n : ℕ) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (cayley q hq D).Vertex)
      ((cayley q hq D).adjacencyLinear^n) =
      ((q * (q^2 - 1) / 2 : ℕ) : ℝ) * (closedWordCount q n : ℝ) := by
  rw [cayley_trace_pow_eq_count, cayley_order]

end IntervalsTuran.OriginalProof.Section2.LPS
