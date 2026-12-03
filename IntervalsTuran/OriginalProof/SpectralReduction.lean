/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Main
public import IntervalsTuran.OriginalProof.Section2.LPSNonbipartite
public import IntervalsTuran.OriginalProof.Section2.HeckeSpectralBridge

/-!
# Original main theorem from the precise LPS spectral and Hecke inputs

These entry points apply proved finite-dimensional and group-theoretic
bridges to the original-paper main proof. All unproved LPS inputs remain
visible arguments. In particular, none of these declarations is an
unconditional proof of the original LPS route.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

theorem main_theorem_of_lps_zeroSum_eigenvalue_bound
    (h : Section2.LPS.SequenceZeroSumEigenvalueBound) : MainTheoremStatement :=
  main_theorem_of_lps_zeroSum_bound
    (Section2.LPS.sequenceZeroSumBound_iff_eigenvalueBound.mpr h)

/-- The ordinary Ramanujan statement exempts both `±138`; generation and
the proved perfectness argument remove those exceptions as needed. -/
theorem main_theorem_of_lps_ramanujan_generation
    (hbound : ∀ j, (Section2.LPS.sequenceGraph j).HasNontrivialEigenvalueBound
      (2 * Real.sqrt 137))
    (hgen : Section2.LPS.SequenceGenerates) : MainTheoremStatement :=
  main_theorem_of_lps_zeroSum_bound
    (Section2.LPS.sequenceZeroSumBound_of_ramanujan_generation hbound hgen)

/-- The actual zero-sum Hecke trace growth alone suffices; no separate
connectedness or nonbipartiteness assumption is needed in this entry point. -/
theorem main_theorem_of_lps_hecke_trace_growth
    (h : Section2.LPS.SequenceZeroSumHeckeTraceGrowth) : MainTheoremStatement :=
  main_theorem_of_lps_zeroSum_bound
    (Section2.LPS.sequenceZeroSumBound_of_heckeTraceGrowth h)

theorem ordinary_density_terminal_interval_of_lps_hecke_trace_growth
    (h : Section2.LPS.SequenceZeroSumHeckeTraceGrowth) :
    ∀ r : ℕ, 3 ≤ r → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, 1 - δ ≤ x → x ≤ 1 →
        ∃ forbidden : Set (FiniteGraph r), SetFamily.turanDensity forbidden = x :=
  ordinary_density_terminal_interval_of_lps_zeroSum_bound
    (Section2.LPS.sequenceZeroSumBound_of_heckeTraceGrowth h)

end IntervalsTuran.OriginalProof
