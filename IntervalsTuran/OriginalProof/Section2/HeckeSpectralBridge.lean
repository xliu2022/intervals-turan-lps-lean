/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The finite-sum cancellation argument follows QudeLeap/Lean-QECert,
LPSRamanujanTraceBridge.lean at c0ff74952c65b48e2ba5430fc4dfa4459d120440,
licensed under Apache 2.0. The generic analytic proofs are imported from
our attributed minimal vendor subtree. This file connects them to the
actual finite Cayley operators in IntervalsTuran.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.QECert.HeckeGrowth
public import IntervalsTuran.OriginalProof.Section2.SpectralExtremalEigenvalues
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# From even Hecke growth to the actual LPS spectral input

The Hecke polynomials are `H₀=1`, `H₁=X`, `Hₙ₊₂=X Hₙ₊₁-p Hₙ`.
Growth at every exponential rate above `√p` forces the sharp eigenvalue
bound `2√p`. A cancellation estimate upgrades growth of the actual trace
on the zero-sum space to growth at each individual real eigenvalue.

This module proves the analytic and finite spectral implications. It does
not assert the arithmetic Hecke trace bound or the theta coefficient
estimate which would supply that input for the concrete LPS sequence.
-/

@[expose] public section

open Filter Asymptotics Polynomial
open scoped BigOperators

namespace IntervalsTuran.OriginalProof.Section2.Hecke

open QEC.Coding.TannerLiftedProduct

noncomputable section

abbrev polynomial (p : ℝ) (n : ℕ) : ℝ[X] := lpsHeckePolynomial ℝ p n

/-- Sharp even Hecke growth, stated directly at a real spectral value. -/
def HasEvenGrowth (p μ : ℝ) : Prop :=
  ∀ t : ℝ, Real.sqrt p < t →
    (fun n : ℕ => (polynomial p (2 * n)).eval μ) =O[atTop]
      fun n : ℕ => t ^ (2 * n)

theorem abs_le_of_evenGrowth {p μ : ℝ} (hp : 0 < p)
    (h : HasEvenGrowth p μ) : |μ| ≤ 2 * Real.sqrt p :=
  abs_le_two_mul_sqrt_of_lpsHeckePolynomial_even_isBigO hp μ h

/-- Universal cancellation control for any finite list of real spectral
values. No prior spectral bound is needed for this inequality. -/
theorem abs_eval_le_abs_sum_add_card_mul
    {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ} (hp : 0 < p)
    (μ : I → ℝ) (n : ℕ) (i : I) :
    |(polynomial p (2 * n)).eval (μ i)| ≤
      |∑ j, (polynomial p (2 * n)).eval (μ j)| +
        (Fintype.card I : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * p^n) := by
  let B : ℝ := ((2 * n + 1 : ℕ) : ℝ) * p^n
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.le _)
  have hlower (j : I) : -B ≤ (polynomial p (2 * n)).eval (μ j) := by
    simpa only [B, neg_mul] using lpsHeckePolynomial_eval_even_lower_bound hp (μ j) n
  have hupper := term_le_sum_add_card_sub_one_mul_of_lower_bound
    (fun j => (polynomial p (2 * n)).eval (μ j)) B i hlower
  have hcard : (1 : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨i⟩
  have hcard' : ((Fintype.card I - 1 : ℕ) : ℝ) ≤ Fintype.card I := by
    exact_mod_cast Nat.sub_le (Fintype.card I) 1
  have hlowB := mul_le_mul_of_nonneg_right hcard hB
  have huppB := mul_le_mul_of_nonneg_right hcard' hB
  apply abs_le.mpr
  constructor
  · have h := hlower i
    have hsum := abs_nonneg (∑ j, (polynomial p (2 * n)).eval (μ j))
    dsimp only [B] at *
    nlinarith
  · have hsum := le_abs_self (∑ j, (polynomial p (2 * n)).eval (μ j))
    dsimp only [B] at *
    linarith

/-- Every individual Hecke value inherits every sharp exponential rate
from the finite spectral sum. The linear-times-`p^n` cancellation budget
is negligible at any rate strictly above `√p`. -/
theorem evenGrowth_of_sum_growth
    {I : Type*} [Fintype I] [DecidableEq I] {p : ℝ} (hp : 0 < p)
    (μ : I → ℝ)
    (hsum : ∀ t : ℝ, Real.sqrt p < t →
      (fun n : ℕ => ∑ i, (polynomial p (2 * n)).eval (μ i)) =O[atTop]
        fun n : ℕ => t ^ (2 * n)) (i : I) : HasEvenGrowth p (μ i) := by
  intro t ht
  have hterm : (fun n : ℕ => (polynomial p (2 * n)).eval (μ i)) =O[atTop]
      fun n : ℕ => |∑ j, (polynomial p (2 * n)).eval (μ j)| +
        (Fintype.card I : ℝ) * (((2 * n + 1 : ℕ) : ℝ) * p^n) := by
    apply isBigO_of_le atTop
    intro n
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact abs_eval_le_abs_sum_add_card_mul hp μ n i
  exact hterm.trans ((hsum t ht).abs_left.add
    ((odd_mul_pow_isBigO_evenPow hp.le ht).const_mul_left (Fintype.card I : ℝ)))

section RealOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Real polynomial functional calculus followed by trace equals the sum
of scalar polynomial evaluations over the actual orthonormal spectrum. -/
theorem trace_polynomial_eq_sum (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric) (P : ℝ[X]) :
    LinearMap.trace ℝ E (aeval T P) =
      ∑ i : Fin (Module.finrank ℝ E), P.eval (hT.eigenvalues rfl i) := by
  classical
  rw [LinearMap.trace_eq_sum_inner (aeval T P) (hT.eigenvectorBasis rfl)]
  apply Finset.sum_congr rfl
  intro i _
  rw [Module.End.aeval_apply_of_hasEigenvector (hT.hasEigenvector_eigenvectorBasis rfl i)]
  rw [inner_smul_right, (hT.eigenvectorBasis rfl).inner_eq_one]
  simp

/-- Even Hecke trace growth on a real symmetric operator implies the sharp
norm bound, including the zero-dimensional case. -/
theorem norm_le_of_trace_growth (T : E →ₗ[ℝ] E) (hT : T.IsSymmetric)
    {p : ℝ} (hp : 0 < p)
    (htrace : ∀ t : ℝ, Real.sqrt p < t →
      (fun n : ℕ => LinearMap.trace ℝ E (aeval T (polynomial p (2 * n)))) =O[atTop]
        fun n : ℕ => t ^ (2 * n)) (v : E) :
    ‖T v‖ ≤ (2 * Real.sqrt p) * ‖v‖ := by
  have hsum : ∀ t : ℝ, Real.sqrt p < t →
      (fun n : ℕ => ∑ i : Fin (Module.finrank ℝ E),
        (polynomial p (2 * n)).eval (hT.eigenvalues rfl i)) =O[atTop]
        fun n : ℕ => t ^ (2 * n) := by
    intro t ht
    simpa only [trace_polynomial_eq_sum T hT] using htrace t ht
  apply symmetric_norm_le_of_eigenvector_bound T hT
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) ?_ v
  intro μ w hw he
  have hμ : Module.End.HasEigenvalue T μ :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hw⟩
  obtain ⟨i, hi⟩ := hT.exists_eigenvalues_eq rfl hμ
  change hT.eigenvalues rfl i = μ at hi
  simpa only [hi] using
    abs_le_of_evenGrowth hp (evenGrowth_of_sum_growth hp (hT.eigenvalues rfl) hsum i)

end RealOperator

end

end IntervalsTuran.OriginalProof.Section2.Hecke

namespace IntervalsTuran.Spectral.FiniteCayley

open IntervalsTuran.OriginalProof.Section2

/-- Direct arithmetic-growth input for every actual nonzero zero-sum
real eigenfunction of the concrete finite Cayley operator. -/
def HasZeroSumHeckeGrowth (G : FiniteCayley) (p : ℝ) : Prop :=
  ∀ (μ : ℝ) (f : G.Vertex → ℝ), (∑ u, f u) = 0 → f ≠ 0 →
    G.adjacency f = (fun u => μ * f u) → Hecke.HasEvenGrowth p μ

/-- The ordinary version exempts both exceptional adjacency eigenvalues. -/
def HasNontrivialHeckeGrowth (G : FiniteCayley) (p : ℝ) : Prop :=
  ∀ (μ : ℝ) (f : G.Vertex → ℝ), f ≠ 0 →
    μ ≠ (G.valency : ℝ) → μ ≠ -(G.valency : ℝ) →
    G.adjacency f = (fun u => μ * f u) → Hecke.HasEvenGrowth p μ

/-- Hecke growth for the actual operator's zero-sum spectrum implies the
full sharp LPS-sized norm bound. -/
theorem hasZeroSumBound_of_heckeGrowth (G : FiniteCayley) {p : ℝ}
    (hp : 0 < p) (h : G.HasZeroSumHeckeGrowth p) :
    G.HasZeroSumBound (2 * Real.sqrt p) := by
  apply G.hasZeroSumBound_of_eigenvalueBound (by positivity)
  intro μ f hzero hf he
  exact Hecke.abs_le_of_evenGrowth hp (h μ f hzero hf he)

theorem hasNontrivialEigenvalueBound_of_heckeGrowth (G : FiniteCayley) {p : ℝ}
    (hp : 0 < p) (h : G.HasNontrivialHeckeGrowth p) :
    G.HasNontrivialEigenvalueBound (2 * Real.sqrt p) := by
  intro μ f hf hpos hneg he
  exact Hecke.abs_le_of_evenGrowth hp (h μ f hf hpos hneg he)

/-- The actual trace of the Hecke polynomial of adjacency restricted to
the zero-sum space. No theta-series identification is built into this definition. -/
noncomputable def zeroSumHeckeTrace (G : FiniteCayley) (p : ℝ) (n : ℕ) : ℝ :=
  LinearMap.trace ℝ G.zeroSumSpace (aeval G.adjacencyOnZeroSum (Hecke.polynomial p n))

def HasZeroSumHeckeTraceGrowth (G : FiniteCayley) (p : ℝ) : Prop :=
  ∀ t : ℝ, Real.sqrt p < t →
    (fun n : ℕ => G.zeroSumHeckeTrace p (2 * n)) =O[atTop]
      fun n : ℕ => t ^ (2 * n)

/-- A trace-level sufficient input, with cancellation fully controlled by
proved real Chebyshev lower bounds. -/
theorem hasZeroSumBound_of_heckeTraceGrowth (G : FiniteCayley) {p : ℝ}
    (hp : 0 < p) (h : G.HasZeroSumHeckeTraceGrowth p) :
    G.HasZeroSumBound (2 * Real.sqrt p) := by
  intro f hf
  let v : G.zeroSumSpace := ⟨WithLp.toLp 2 f, hf⟩
  have hnorm := Hecke.norm_le_of_trace_growth G.adjacencyOnZeroSum
    G.adjacencyOnZeroSum_isSymmetric hp h v
  change ‖WithLp.toLp 2 (G.adjacency f)‖ ≤ (2 * Real.sqrt p) * ‖WithLp.toLp 2 f‖ at hnorm
  simpa only [G.norm_toLp_eq_l2Norm] using hnorm

/-- The familiar optimal coefficient-shaped bound is sufficient for the
trace growth input. This theorem proves the implication, not the bound. -/
theorem heckeTraceGrowth_of_coefficient_bound (G : FiniteCayley) {p : ℝ}
    (hp : 0 ≤ p) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, |G.zeroSumHeckeTrace p (2 * n)| ≤
      C * (((2 * n + 1 : ℕ) : ℝ) * p^n)) : G.HasZeroSumHeckeTraceGrowth p := by
  intro t ht
  have hterm : (fun n : ℕ => G.zeroSumHeckeTrace p (2 * n)) =O[atTop]
      fun n : ℕ => C * (((2 * n + 1 : ℕ) : ℝ) * p^n) := by
    apply isBigO_of_le atTop
    intro n
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)]
    exact h n
  exact hterm.trans ((QEC.Coding.TannerLiftedProduct.odd_mul_pow_isBigO_evenPow hp ht).const_mul_left C)

end IntervalsTuran.Spectral.FiniteCayley

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- The degree-prime normalization is exact on the actual `q_j` sequence:
its adjacency degree is `137+1`, at which the Hecke polynomial is the
trivial geometric sum. -/
theorem heckePolynomial_eval_sequenceGraph_valency (j n : ℕ) :
    (Hecke.polynomial 137 n).eval ((sequenceGraph j).valency : ℝ) =
      ∑ i ∈ Finset.range (n + 1), (137 : ℝ)^i := by
  rw [sequenceGraph_valency]
  simpa only [Nat.cast_ofNat, show (137 : ℝ) + 1 = 138 by norm_num] using
    QEC.Coding.TannerLiftedProduct.lpsHeckePolynomial_eval_add_one_eq_geomSum ℝ 137 n

def SequenceZeroSumHeckeGrowth : Prop :=
  ∀ j, (sequenceGraph j).HasZeroSumHeckeGrowth 137

def SequenceZeroSumHeckeTraceGrowth : Prop :=
  ∀ j, (sequenceGraph j).HasZeroSumHeckeTraceGrowth 137

theorem sequenceZeroSumBound_of_heckeGrowth (h : SequenceZeroSumHeckeGrowth) :
    SequenceZeroSumBound := by
  intro j
  exact (sequenceGraph j).hasZeroSumBound_of_heckeGrowth (by norm_num) (h j)

theorem sequenceZeroSumBound_of_heckeTraceGrowth (h : SequenceZeroSumHeckeTraceGrowth) :
    SequenceZeroSumBound := by
  intro j
  exact (sequenceGraph j).hasZeroSumBound_of_heckeTraceGrowth (by norm_num) (h j)

/-- An explicit coefficient-shaped input for the actual restricted traces
would discharge the remaining LPS full zero-sum bound. -/
theorem sequenceZeroSumBound_of_heckeTraceCoefficientBound
    (h : ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      |(sequenceGraph j).zeroSumHeckeTrace 137 (2 * n)| ≤
        C * (((2 * n + 1 : ℕ) : ℝ) * (137 : ℝ)^n)) : SequenceZeroSumBound := by
  apply sequenceZeroSumBound_of_heckeTraceGrowth
  intro j
  obtain ⟨C, hC, hbound⟩ := h j
  exact (sequenceGraph j).heckeTraceGrowth_of_coefficient_bound (by norm_num) C hC hbound

end IntervalsTuran.OriginalProof.Section2.LPS
