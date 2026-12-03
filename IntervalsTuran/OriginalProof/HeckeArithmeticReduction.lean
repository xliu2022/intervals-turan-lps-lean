/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.ArithmeticReduction
public import IntervalsTuran.OriginalProof.Section2.LPSCuspHeckeBound

/-!
# The original main theorem from the genuine cusp Hecke eigenvalue estimate

The eigenbasis and coefficient expansion are derived for the actual cusp
space. The remaining arithmetic eigenvalue estimate is stated explicitly;
it is not proved by the present reduction.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

theorem main_theorem_of_lps_cusp_hecke_eigenvalue_bound
    (h : Section2.LPS.SequenceCuspHeckeEigenvalueBound) : MainTheoremStatement :=
  main_theorem_of_lps_optimal_cusp_coefficient_bound
    (Section2.LPS.sequenceOptimalCuspCoefficientBound_of_heckeEigenvalues h)

theorem ordinary_density_terminal_interval_of_lps_cusp_hecke_eigenvalue_bound
    (h : Section2.LPS.SequenceCuspHeckeEigenvalueBound) :
    ∀ r : ℕ, 3 ≤ r → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, 1 - δ ≤ x → x ≤ 1 →
        ∃ forbidden : Set (FiniteGraph r), SetFamily.turanDensity forbidden = x := by
  intro r hr
  exact (terminalIntervalClaim_iff r).mp
    (main_theorem_of_lps_cusp_hecke_eigenvalue_bound h r hr)

end IntervalsTuran.OriginalProof
