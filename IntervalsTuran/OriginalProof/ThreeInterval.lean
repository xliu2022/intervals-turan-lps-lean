module

public import IntervalsTuran.OriginalProof.Section3
public import IntervalsTuran.OriginalProof.Section4.Interval
public import IntervalsTuran.OriginalProof.Section5.LimitValues
public import IntervalsTuran.Construction.BaseParameters

/-!
# Original Sections 3 and 4 assembled

The original Cayley gadget, compact perturbation asymptotic, tail-envelope
subsequence extraction, infinite greedy set and its actual nonembeddability
family produce a nondegenerate interval. Actual finite graph limits are
retained for the original Section 5 argument.

Author and maintainer: Xizhi Liu.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof

open Set Spectral Spectrum Analysis Section5

/-- Original Theorem 4.1, including finite witnesses for every interval point.
The explicit original spectral input has not been discharged in this theorem. -/
theorem three_interval_of_smooth_spectral_family (F : SmoothSpectralFamily) :
    ∃ v : ℝ, cliqueRatioValue 2699 limitValue < v ∧
      Icc (cliqueRatioValue 2699 limitValue) v ⊆
        {x | FiniteLagrangianLimit 3 x} := by
  obtain ⟨P, hP, hanti, hlim, hratio⟩ := Section3.theorem_3_1 F
  let a : DensityInterval := ⟨limitValue, limitValue_pos.le, limitValue_lt_one.le⟩
  obtain ⟨v, hv, -, hw⟩ := Section4.exists_full_interval_with_finite_witnesses
    2699 a P limitValue_lt_cliqueRatioValue hP hanti.antitone hlim hratio
  exact ⟨v, hv, fun y hy => hw y hy⟩

end IntervalsTuran.OriginalProof
