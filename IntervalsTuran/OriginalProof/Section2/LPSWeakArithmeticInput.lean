/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckeSingleRate
public import IntervalsTuran.OriginalProof.Section2.LPSArithmeticInput

/-!
# One explicit cusp coefficient rate suffices for the downstream spectral bound

The coefficient remains that of the genuine `sequenceCuspForm`. Its rate
`(49/4)^(2*n)` is an explicit arithmetic hypothesis, not an asserted theorem.
The exact single-rate Hecke argument turns it into the norm bound `47/2`.
This module does not assert the sharp Ramanujan bound from the weaker input.
-/

@[expose] public section

open Filter Asymptotics

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- A single growth rate of the actual cusp coefficients transfers to the
actual adjacency Hecke trace on the zero-sum space. -/
theorem sequence_singleRateHeckeTrace_of_cuspCoefficient (j : ℕ) {t : ℝ}
    (h : (fun n : ℕ => sequenceCuspCoefficient j n) =O[atTop]
      fun n : ℕ => t^(2*n)) :
    (fun n : ℕ => (sequenceGraph j).zeroSumHeckeTrace 137 (2*n)) =O[atTop]
      fun n : ℕ => t^(2*n) := by
  have hreal : (fun n : ℕ => quadraticResidual j (2*n)) =O[atTop]
      fun n : ℕ => t^(2*n) := by
    rw [show (fun n : ℕ => sequenceCuspCoefficient j n) =
      (fun n : ℕ => Complex.ofReal (quadraticResidual j (2*n))) by
        funext n
        exact sequenceCuspCoefficient_eq_quadraticResidual j n] at h
    exact Complex.isBigO_ofReal_left.mp h
  simpa only [sequence_zeroSumHeckeTrace_eq_quadraticResidual] using
    hreal.const_mul_left (((sequenceGraph j).order : ℝ)/2)

theorem sequence_hasZeroSumBound_of_cuspSingleRate (j : ℕ) {t : ℝ}
    (ht : Real.sqrt 137 < t)
    (h : (fun n : ℕ => sequenceCuspCoefficient j n) =O[atTop]
      fun n : ℕ => t^(2*n)) :
    (sequenceGraph j).HasZeroSumBound (t + 137/t) :=
  (sequenceGraph j).hasZeroSumBound_of_singleRateHeckeTrace
    (by norm_num) ht (sequence_singleRateHeckeTrace_of_cuspCoefficient j h)

theorem sequence_hasZeroSumBound_47_div_2_of_cuspSingleRate (j : ℕ)
    (h : (fun n : ℕ => sequenceCuspCoefficient j n) =O[atTop]
      fun n : ℕ => ((49 : ℝ)/4)^(2*n)) :
    (sequenceGraph j).HasZeroSumBound (47/2) := by
  have hb := sequence_hasZeroSumBound_of_cuspSingleRate j
    Hecke.sqrt_137_lt_49_div_4 h
  intro f hf
  exact (hb f hf).trans (mul_le_mul_of_nonneg_right
    Hecke.rate_49_div_4_bound_lt.le ((sequenceGraph j).l2Norm_nonneg f))

/-- A deliberately unproved, weaker arithmetic input at one rational rate.
Its constants may depend on the actual prime index `j`. -/
def SequenceWeakCuspCoefficientGrowth : Prop :=
  ∀ j, (fun n : ℕ => sequenceCuspCoefficient j n) =O[atTop]
    fun n : ℕ => ((49 : ℝ)/4)^(2*n)

/-- The verified weaker analytic endgame; this supplies a downstream
`47/2` spectral bound while retaining the explicit coefficient hypothesis. -/
theorem sequenceZeroSumBound_47_div_2_of_weakCuspCoefficientGrowth
    (h : SequenceWeakCuspCoefficientGrowth) :
    ∀ j, (sequenceGraph j).HasZeroSumBound (47/2) :=
  fun j => sequence_hasZeroSumBound_47_div_2_of_cuspSingleRate j (h j)

theorem sequenceWeakCuspCoefficientGrowth_of_sharpGrowth
    (h : SequenceCuspCoefficientGrowth) : SequenceWeakCuspCoefficientGrowth :=
  fun j => h j ((49 : ℝ)/4) Hecke.sqrt_137_lt_49_div_4

end IntervalsTuran.OriginalProof.Section2.LPS
