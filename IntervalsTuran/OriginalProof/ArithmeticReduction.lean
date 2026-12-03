/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Main
public import IntervalsTuran.OriginalProof.Section2.LPSArithmeticInput

/-!
# The original-paper main theorem from a genuine cusp coefficient estimate

These are conditional entry points. The remaining hypothesis concerns
the Fourier coefficients of the actual weight-two cusp forms constructed
from the quadratic theta series. Everything from this arithmetic estimate
to the original LPS graph bound and through Sections 3--5 is proved.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

theorem main_theorem_of_lps_quadratic_residual_growth
    (h : Section2.LPS.SequenceQuadraticResidualGrowth) : MainTheoremStatement :=
  main_theorem_of_lps_zeroSum_bound
    (Section2.LPS.sequenceZeroSumBound_of_quadraticResidualGrowth h)

theorem main_theorem_of_lps_cusp_coefficient_growth
    (h : Section2.LPS.SequenceCuspCoefficientGrowth) : MainTheoremStatement :=
  main_theorem_of_lps_zeroSum_bound
    (Section2.LPS.sequenceZeroSumBound_of_cuspCoefficientGrowth h)

theorem main_theorem_of_lps_optimal_cusp_coefficient_bound
    (h : Section2.LPS.SequenceOptimalCuspCoefficientBound) : MainTheoremStatement :=
  main_theorem_of_lps_cusp_coefficient_growth
    (Section2.LPS.sequenceCuspCoefficientGrowth_of_optimalBound h)

theorem ordinary_density_terminal_interval_of_lps_cusp_coefficient_growth
    (h : Section2.LPS.SequenceCuspCoefficientGrowth) :
    ∀ r : ℕ, 3 ≤ r → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, 1 - δ ≤ x → x ≤ 1 →
        ∃ forbidden : Set (FiniteGraph r), SetFamily.turanDensity forbidden = x :=
  ordinary_density_terminal_interval_of_lps_zeroSum_bound
    (Section2.LPS.sequenceZeroSumBound_of_cuspCoefficientGrowth h)

end IntervalsTuran.OriginalProof
