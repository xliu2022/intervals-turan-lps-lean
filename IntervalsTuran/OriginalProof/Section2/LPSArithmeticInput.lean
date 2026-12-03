/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSShellTrace
public import IntervalsTuran.OriginalProof.Section2.LPSCuspCoefficient
public import Mathlib.Analysis.Complex.Asymptotics

/-!
# The remaining arithmetic input, stated for an actual weight-two cusp form

The algebraic, combinatorial and analytic identifications in this module
are proved. Only the explicitly named coefficient-growth propositions
remain inputs. `sequenceCuspForm` is the genuine Mathlib cusp form obtained
by subtracting the proved Eisenstein correction from the theta series of
the actual integer quadratic form.

No spectral theorem is used to construct that cusp form or identify its
coefficients. The direction used here is coefficient growth, then actual
restricted Hecke trace growth, then the sharp LPS zero-sum norm bound.
-/

@[expose] public section

open Filter Asymptotics

namespace IntervalsTuran.OriginalProof.Section2.LPS

theorem sequenceCuspCoefficient_eq_quadraticResidual (j n : ℕ) :
    sequenceCuspCoefficient j n = Complex.ofReal (quadraticResidual j (2 * n)) :=
  sequenceCuspCoefficient_eq_ofReal j n

/-- Precisely the trace of the Hecke polynomial on the zero-sum subspace,
with no additional constant-mode correction. -/
theorem sequence_zeroSumHeckeTrace_eq_cuspCoefficient_re (j n : ℕ) :
    (sequenceGraph j).zeroSumHeckeTrace 137 (2 * n) =
      ((sequenceGraph j).order : ℝ) / 2 * (sequenceCuspCoefficient j n).re := by
  rw [sequence_zeroSumHeckeTrace_eq_quadraticResidual,
    sequenceCuspCoefficient_eq_quadraticResidual]
  rfl

/-- The exact remaining growth estimate along the even powers of 137.
The implied constant may depend on the fixed prime index and on `t`.
This is an unproved arithmetic input, not an axiom or an instance. -/
def SequenceCuspCoefficientGrowth : Prop :=
  ∀ j, ∀ t : ℝ, Real.sqrt 137 < t →
    (fun n : ℕ => sequenceCuspCoefficient j n) =O[atTop]
      fun n : ℕ => t^(2 * n)

theorem sequenceCuspCoefficientGrowth_iff_quadraticResidualGrowth :
    SequenceCuspCoefficientGrowth ↔ SequenceQuadraticResidualGrowth := by
  unfold SequenceCuspCoefficientGrowth SequenceQuadraticResidualGrowth
  simp only [sequenceCuspCoefficient_eq_quadraticResidual, Complex.isBigO_ofReal_left]

theorem sequenceHeckeTraceGrowth_of_cuspCoefficientGrowth
    (h : SequenceCuspCoefficientGrowth) : SequenceZeroSumHeckeTraceGrowth :=
  sequenceHeckeTraceGrowth_of_quadraticResidualGrowth
    (sequenceCuspCoefficientGrowth_iff_quadraticResidualGrowth.mp h)

/-- All intermediate trace, counting, factorization and spectral steps are
proved; only the actual cusp coefficient estimate is supplied as input. -/
theorem sequenceZeroSumBound_of_cuspCoefficientGrowth
    (h : SequenceCuspCoefficientGrowth) : SequenceZeroSumBound :=
  sequenceZeroSumBound_of_heckeTraceGrowth
    (sequenceHeckeTraceGrowth_of_cuspCoefficientGrowth h)

/-- A familiar stronger weight-two estimate sufficient for the input above.
This proposition is also deliberately not asserted without a proof. -/
def SequenceOptimalCuspCoefficientBound : Prop :=
  ∀ j, ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
    ‖sequenceCuspCoefficient j n‖ ≤ C * (((2 * n + 1 : ℕ) : ℝ) * (137 : ℝ)^n)

theorem sequenceCuspCoefficientGrowth_of_optimalBound
    (h : SequenceOptimalCuspCoefficientBound) : SequenceCuspCoefficientGrowth := by
  intro j t ht
  obtain ⟨C, hC, hbound⟩ := h j
  have hterm : (fun n : ℕ => sequenceCuspCoefficient j n) =O[atTop]
      fun n : ℕ => C * (((2 * n + 1 : ℕ) : ℝ) * (137 : ℝ)^n) := by
    apply isBigO_of_le atTop
    intro n
    rw [Real.norm_of_nonneg (by positivity)]
    exact hbound n
  exact hterm.trans
    ((QEC.Coding.TannerLiftedProduct.odd_mul_pow_isBigO_evenPow
      (by norm_num : (0 : ℝ) ≤ 137) ht).const_mul_left C)

theorem sequenceZeroSumBound_of_optimalCuspCoefficientBound
    (h : SequenceOptimalCuspCoefficientBound) : SequenceZeroSumBound :=
  sequenceZeroSumBound_of_cuspCoefficientGrowth
    (sequenceCuspCoefficientGrowth_of_optimalBound h)

end IntervalsTuran.OriginalProof.Section2.LPS
