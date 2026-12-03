/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Main
public import IntervalsTuran.OriginalProof.Section2.LPSWeakArithmeticInput

/-!
# The original-paper main theorem from one explicit coefficient growth rate

The actual LPS graph family only needs the rational bound `47/2` in the
downstream argument. A single growth rate `(49/4)^(2*n)` for the actual
theta-minus-Eisenstein cusp coefficients suffices, through the exact
single-rate Hecke bound `t + 137/t`.

The arithmetic coefficient hypothesis remains explicit and unproved here.
This file neither asserts the sharp Ramanujan bound from the weaker input
nor invokes the independent MGG proof.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

namespace Section2.LPS

/-- The original concrete family, using the proved single-rate conversion
directly at the downstream spectral threshold. -/
noncomputable def smoothSpectralFamilyOfWeakCuspGrowth
    (h : SequenceWeakCuspCoefficientGrowth) : Spectral.SmoothSpectralFamily where
  graph := sequenceGraph
  valency_eq := sequenceGraph_valency
  zeroSum_bound := sequenceZeroSumBound_47_div_2_of_weakCuspCoefficientGrowth h
  order_strictMono := sequenceGraph_order_strictMono
  order_tendsto := sequenceGraph_order_tendsto
  consecutive_ratio_tendsto := sequenceGraph_order_ratio_tendsto

end Section2.LPS

/-- Original Sections 2--5 from one explicit growth rate for the genuine
weight-two cusp form. The only extra premise is the displayed arithmetic
coefficient estimate. -/
theorem main_theorem_of_lps_weak_cusp_coefficient_growth
    (h : Section2.LPS.SequenceWeakCuspCoefficientGrowth) : MainTheoremStatement :=
  main_theorem_of_smooth_spectral_family
    (Section2.LPS.smoothSpectralFamilyOfWeakCuspGrowth h)

/-- The same conditional theorem with ordinary forbidden-family Turan
density and all quantifiers expanded. -/
theorem ordinary_density_terminal_interval_of_lps_weak_cusp_coefficient_growth
    (h : Section2.LPS.SequenceWeakCuspCoefficientGrowth) :
    ∀ r : ℕ, 3 ≤ r → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, 1 - δ ≤ x → x ≤ 1 →
        ∃ forbidden : Set (FiniteGraph r), SetFamily.turanDensity forbidden = x := by
  intro r hr
  exact (terminalIntervalClaim_iff r).mp
    (main_theorem_of_lps_weak_cusp_coefficient_growth h r hr)

end IntervalsTuran.OriginalProof
