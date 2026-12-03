/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckeSpectralBridge
public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.LinearAlgebra.Prod

/-!
# Removing exactly the constant mode from the full Cayley trace

The explicit center/mean linear equivalence splits real functions into the
zero-sum space and the constant line. Actual adjacency becomes the direct
sum of its zero-sum restriction and multiplication by the valency. Taking
polynomials and traces therefore removes exactly the scalar value at the
valency, without any generation or nonbipartiteness hypothesis.
-/

@[expose] public section

open Polynomial Filter Asymptotics
open scoped BigOperators

namespace IntervalsTuran.OriginalProof.Section2.Hecke

section Product

variable {E F : Type*} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup F] [Module ℝ F]

theorem prodMap_pow (T : E →ₗ[ℝ] E) (U : F →ₗ[ℝ] F) (n : ℕ) :
    (T.prodMap U)^n = (T^n).prodMap (U^n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pow_succ, ih, LinearMap.prodMap_mul]

theorem aeval_prodMap (T : E →ₗ[ℝ] E) (U : F →ₗ[ℝ] F) (P : ℝ[X]) :
    aeval (T.prodMap U) P = (aeval T P).prodMap (aeval U P) := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      rw [map_add, map_add, map_add, hP, hQ, LinearMap.prodMap_add]
  | monomial n c =>
      simp only [aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Algebra.smul_mul_assoc, one_mul, prodMap_pow, LinearMap.prodMap_smul]

end Product

end IntervalsTuran.OriginalProof.Section2.Hecke

namespace IntervalsTuran.Spectral.FiniteCayley

open IntervalsTuran.OriginalProof.Section2

noncomputable section

theorem mean_add_fun (G : FiniteCayley) (f g : G.Vertex → ℝ) :
    G.mean (fun u => f u + g u) = G.mean f + G.mean g := by
  simp only [mean, Finset.sum_add_distrib, add_div]

theorem mean_mul_fun (G : FiniteCayley) (c : ℝ) (f : G.Vertex → ℝ) :
    G.mean (fun u => c * f u) = c * G.mean f := by
  simp only [mean, ← Finset.mul_sum, mul_div_assoc]

theorem mean_const_fun (G : FiniteCayley) (c : ℝ) : G.mean (fun _ => c) = c := by
  simp only [mean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  change (G.order : ℝ) * c / (G.order : ℝ) = c
  exact mul_div_cancel_left₀ c G.order_real_ne_zero

theorem mean_adjacency_fun (G : FiniteCayley) (f : G.Vertex → ℝ) :
    G.mean (G.adjacency f) = (G.valency : ℝ) * G.mean f := by
  simp only [mean, G.sum_adjacency, mul_div_assoc]

theorem mean_zeroSum (G : FiniteCayley) (f : G.zeroSumSpace) :
    G.mean (f : EuclideanSpace ℝ G.Vertex) = 0 := by
  simp only [mean, (G.mem_zeroSumSpace f).mp f.property, zero_div]

/-- Real Euclidean functions split into their zero-sum part and their mean. -/
def constantSplitEquiv (G : FiniteCayley) :
    EuclideanSpace ℝ G.Vertex ≃ₗ[ℝ] G.zeroSumSpace × ℝ where
  toFun f := (⟨WithLp.toLp 2 (G.centered f), G.sum_centered f⟩, G.mean f)
  invFun v := WithLp.toLp 2 (fun u => (v.1 : EuclideanSpace ℝ G.Vertex) u + v.2)
  left_inv f := by
    ext u
    change f u - G.mean f + G.mean f = f u
    ring
  right_inv v := by
    have hm : G.mean (fun u => (v.1 : EuclideanSpace ℝ G.Vertex) u + v.2) = v.2 := by
      rw [G.mean_add_fun, G.mean_zeroSum, G.mean_const_fun, zero_add]
    apply Prod.ext
    · apply Subtype.ext
      ext u
      change (v.1 : EuclideanSpace ℝ G.Vertex) u + v.2 -
        G.mean (fun u => (v.1 : EuclideanSpace ℝ G.Vertex) u + v.2) =
          (v.1 : EuclideanSpace ℝ G.Vertex) u
      rw [hm]
      ring
    · exact hm
  map_add' f g := by
    apply Prod.ext
    · apply Subtype.ext
      ext u
      change (f u + g u) - G.mean (fun u => f u + g u) =
        (f u - G.mean f) + (g u - G.mean g)
      rw [G.mean_add_fun]
      ring
    · exact G.mean_add_fun f g
  map_smul' c f := by
    apply Prod.ext
    · apply Subtype.ext
      ext u
      change c * f u - G.mean (fun u => c * f u) = c * (f u - G.mean f)
      rw [G.mean_mul_fun]
      ring
    · exact G.mean_mul_fun c f

/-- Under the explicit split, adjacency is block diagonal with one scalar
block equal to its valency. No connectivity assumption is used. -/
theorem constantSplit_conj_adjacency (G : FiniteCayley) :
    G.constantSplitEquiv.conjAlgEquiv ℝ G.adjacencyLinear =
      G.adjacencyOnZeroSum.prodMap
        ((G.valency : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
  apply LinearMap.ext
  intro v
  have hm : G.mean (fun u => (v.1 : EuclideanSpace ℝ G.Vertex) u + v.2) = v.2 := by
    rw [G.mean_add_fun, G.mean_zeroSum, G.mean_const_fun, zero_add]
  have hma : G.mean (G.adjacency
      (fun u => (v.1 : EuclideanSpace ℝ G.Vertex) u + v.2)) =
      (G.valency : ℝ) * v.2 := by rw [G.mean_adjacency_fun, hm]
  apply Prod.ext
  · apply Subtype.ext
    ext u
    change G.adjacency (fun u => (v.1 : EuclideanSpace ℝ G.Vertex) u + v.2) u -
      G.mean (G.adjacency (fun u => (v.1 : EuclideanSpace ℝ G.Vertex) u + v.2)) =
        G.adjacency (v.1 : EuclideanSpace ℝ G.Vertex) u
    rw [hma]
    simp only [adjacency, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, valency]
    ring
  · exact hma

/-- Polynomial functional calculus respects the same actual block split. -/
theorem constantSplit_conj_polynomial (G : FiniteCayley) (P : ℝ[X]) :
    G.constantSplitEquiv.conj (aeval G.adjacencyLinear P) =
      (aeval G.adjacencyOnZeroSum P).prodMap
        (P.eval (G.valency : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) := by
  change G.constantSplitEquiv.conjAlgEquiv ℝ (aeval G.adjacencyLinear P) = _
  rw [← Polynomial.aeval_algHom_apply, G.constantSplit_conj_adjacency, Hecke.aeval_prodMap]
  congr 1
  change aeval (algebraMap ℝ (Module.End ℝ ℝ) (G.valency : ℝ)) P =
    algebraMap ℝ (Module.End ℝ ℝ) (P.eval (G.valency : ℝ))
  exact Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval _ _

/-- The restricted polynomial trace is exactly the full trace minus one
constant mode. Additional valency eigenvectors, if any, remain in the
zero-sum restriction rather than being silently removed. -/
theorem trace_restricted_polynomial (G : FiniteCayley) (P : ℝ[X]) :
    LinearMap.trace ℝ G.zeroSumSpace (aeval G.adjacencyOnZeroSum P) =
      LinearMap.trace ℝ (EuclideanSpace ℝ G.Vertex) (aeval G.adjacencyLinear P) -
        P.eval (G.valency : ℝ) := by
  have h := LinearMap.trace_conj' (aeval G.adjacencyLinear P) G.constantSplitEquiv
  rw [G.constantSplit_conj_polynomial, LinearMap.trace_prodMap'] at h
  have hs : LinearMap.trace ℝ ℝ
      (P.eval (G.valency : ℝ) • LinearMap.id : ℝ →ₗ[ℝ] ℝ) = P.eval (G.valency : ℝ) := by
    simp
  rw [hs] at h
  linarith

theorem zeroSumHeckeTrace_eq_full_sub (G : FiniteCayley) (p : ℝ) (n : ℕ) :
    G.zeroSumHeckeTrace p n =
      LinearMap.trace ℝ (EuclideanSpace ℝ G.Vertex)
        (aeval G.adjacencyLinear (Hecke.polynomial p n)) -
      (Hecke.polynomial p n).eval (G.valency : ℝ) :=
  G.trace_restricted_polynomial (Hecke.polynomial p n)

end

end IntervalsTuran.Spectral.FiniteCayley

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- Exact constant-mode subtraction for the actual degree-138 sequence. -/
theorem sequence_zeroSumHeckeTrace_eq_full_sub_geomSum (j n : ℕ) :
    (sequenceGraph j).zeroSumHeckeTrace 137 n =
      LinearMap.trace ℝ (EuclideanSpace ℝ (sequenceGraph j).Vertex)
        (aeval (sequenceGraph j).adjacencyLinear (Hecke.polynomial 137 n)) -
      ∑ i ∈ Finset.range (n + 1), (137 : ℝ)^i := by
  rw [(sequenceGraph j).zeroSumHeckeTrace_eq_full_sub,
    heckePolynomial_eval_sequenceGraph_valency]

/-- An all-rates bound for the full actual Hecke trace after subtracting
its explicit trivial geometric sum. This is the residual to match to the
arithmetic word/theta calculation. -/
def SequenceFullHeckeTraceGrowth : Prop :=
  ∀ j, ∀ t : ℝ, Real.sqrt 137 < t →
    (fun n : ℕ =>
      LinearMap.trace ℝ (EuclideanSpace ℝ (sequenceGraph j).Vertex)
        (aeval (sequenceGraph j).adjacencyLinear (Hecke.polynomial 137 (2 * n))) -
      ∑ i ∈ Finset.range (2 * n + 1), (137 : ℝ)^i) =O[atTop]
        fun n : ℕ => t^(2 * n)

theorem sequenceZeroSumHeckeTraceGrowth_iff_full :
    SequenceZeroSumHeckeTraceGrowth ↔ SequenceFullHeckeTraceGrowth := by
  unfold SequenceZeroSumHeckeTraceGrowth Spectral.FiniteCayley.HasZeroSumHeckeTraceGrowth
    SequenceFullHeckeTraceGrowth
  simp only [sequence_zeroSumHeckeTrace_eq_full_sub_geomSum]

/-- Closing the explicit full-trace residual estimate would close the
remaining original LPS zero-sum spectral bound, without a separate
generation or nonbipartiteness input. -/
theorem sequenceZeroSumBound_of_fullHeckeTraceGrowth (h : SequenceFullHeckeTraceGrowth) :
    SequenceZeroSumBound :=
  sequenceZeroSumBound_of_heckeTraceGrowth (sequenceZeroSumHeckeTraceGrowth_iff_full.mpr h)

end IntervalsTuran.OriginalProof.Section2.LPS
