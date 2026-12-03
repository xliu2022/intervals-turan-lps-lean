module

public import IntervalsTuran.OriginalProof.ThreeInterval
public import IntervalsTuran.OriginalProof.Section2.LPSFamily
public import IntervalsTuran.OriginalProof.Section5.Lifting
public import IntervalsTuran.OriginalProof.Section5.TerminalInterval

/-!
# Theorem 1.1 by the original paper's route, with its remaining LPS bound explicit

The concrete AP prime sequence, PSL2 groups and degree-138 inverse-closed
sets are constructed. The original Section 3 asymptotic and extraction,
Section 4 infinite configurations, and Section 5 balanced lift / complete
join arguments are proved. The specialized LPS zero-sum bound is the one
unproved mathematical premise of the final original-route theorem.

This file does not invoke the separately completed MGG proof.

Author and maintainer: Xizhi Liu.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

open Set Spectral Spectrum Section5

/-- The original paper's argument from its spectral-family interface.
Every density conclusion is the ordinary forbidden-family Turán density. -/
theorem main_theorem_of_smooth_spectral_family (F : SmoothSpectralFamily) :
    MainTheoremStatement := by
  obtain ⟨v, hv, hI⟩ := three_interval_of_smooth_spectral_family F
  intro r hr
  have hc : 0 < liftScale r := liftScale_pos (by omega)
  apply terminalIntervalClaim_of_finite_lagrangian_interval (by omega)
    (mul_lt_mul_of_pos_left hv hc)
  intro x hx
  have hy : x / liftScale r ∈ Icc (cliqueRatioValue 2699 limitValue) v := by
    constructor
    · apply (le_div_iff₀ hc).mpr
      simpa only [mul_comm] using hx.1
    · apply (div_le_iff₀ hc).mpr
      simpa only [mul_comm] using hx.2
  have h := (hI hy).lift hr
  have heq : liftScale r * (x / liftScale r) = x := by
    field_simp [ne_of_gt hc]
  rwa [heq] at h

/-- The original route now has exactly the concrete LPS zero-sum bound as
its explicit mathematical premise. No proof of this premise is supplied. -/
theorem main_theorem_of_lps_zeroSum_bound
    (hLPS : Section2.LPS.SequenceZeroSumBound) : MainTheoremStatement :=
  main_theorem_of_smooth_spectral_family (Section2.LPS.smoothSpectralFamilyOfZeroSum hLPS)

/-- Expanded ordinary-density statement, preserving the exact remaining
LPS premise in its type. -/
theorem ordinary_density_terminal_interval_of_lps_zeroSum_bound
    (hLPS : Section2.LPS.SequenceZeroSumBound) :
    ∀ r : ℕ, 3 ≤ r → ∃ δ : ℝ, 0 < δ ∧
      ∀ x : ℝ, 1 - δ ≤ x → x ≤ 1 →
        ∃ forbidden : Set (FiniteGraph r), SetFamily.turanDensity forbidden = x := by
  intro r hr
  exact (terminalIntervalClaim_iff r).mp (main_theorem_of_lps_zeroSum_bound hLPS r hr)

end IntervalsTuran.OriginalProof
