/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSThetaCount
public import IntervalsTuran.OriginalProof.Section2.LPSFamily
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSThetaCuspidalRemainder

/-!
# Actual LPS representation residuals are coefficients of a genuine cusp form

The imported cusp form is the analytic theta series minus its proved
Eisenstein correction, with vanishing proved at every cusp. This file
identifies its even prime-power coefficients with the actual representation
counts of our integer quadratic form. No coefficient-growth bound is assumed
or asserted here.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups UpperHalfPlane ModularForm

noncomputable section

theorem cuspCoefficient_eq_count_sub_main (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (n : ℕ) :
    PowerSeries.coeff (137^(2*n))
      (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4)) =
      (quadraticRepresentationCount q (2*n) : ℂ) -
        4 * (∑ i ∈ Finset.range (2*n + 1), (137 : ℂ)^i) /
          ((q : ℂ) * ((q : ℂ)^2 - 1)) := by
  have hpq : ¬ q ∣ 137 := by
    intro h
    have hle := Nat.le_of_dvd (by norm_num : 0 < 137) h
    omega
  rw [coeff_qExpansion_lpsThetaCuspidalRemainder_even_power 137 q hq4
      (by decide) hpq n,
    coeff_lpsTraceThetaSeries_eq_representationCount q (2*n) (by omega),
    ArithmeticFunction.sigma_one_apply_prime_pow (by decide : Nat.Prime 137)]
  simp only [Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat]

theorem cuspCoefficient_eq_ofReal (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (n : ℕ) :
    PowerSeries.coeff (137^(2*n))
      (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4)) =
      Complex.ofReal ((quadraticRepresentationCount q (2*n) : ℝ) -
        4 * (∑ i ∈ Finset.range (2*n + 1), (137 : ℝ)^i) /
          ((q : ℝ) * ((q : ℝ)^2 - 1))) := by
  rw [cuspCoefficient_eq_count_sub_main q hq hq4 n]
  push_cast
  rfl

theorem cuspCoefficient_re (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (n : ℕ) :
    (PowerSeries.coeff (137^(2*n))
      (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4))).re =
      (quadraticRepresentationCount q (2*n) : ℝ) -
        4 * (∑ i ∈ Finset.range (2*n + 1), (137 : ℝ)^i) /
          ((q : ℝ) * ((q : ℝ)^2 - 1)) := by
  rw [cuspCoefficient_eq_ofReal q hq hq4 n]
  rfl

theorem cuspCoefficient_im (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (n : ℕ) :
    (PowerSeries.coeff (137^(2*n))
      (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4))).im = 0 := by
  rw [cuspCoefficient_eq_ofReal q hq hq4 n]
  rfl

theorem sequencePrime_mod_four_eq (j : ℕ) : primeSequence j % 4 = 1 := by
  have h := primeSequence_mod_four j
  exact h

/-- The genuine weight-two Mathlib cusp form for the actual prime sequence. -/
def sequenceCuspForm (j : ℕ) :
    CuspForm (CongruenceSubgroup.Gamma0 ((4 * primeSequence j)^2) :
      Subgroup (GL (Fin 2) ℝ)) 2 := by
  letI : Fact (primeSequence j).Prime := ⟨(primeSequence_spec j).1⟩
  exact lpsThetaCuspidalRemainder (primeSequence j) (sequencePrime_mod_four_eq j)

/-- Its actual Fourier coefficient at the even power `137^(2*n)`. -/
def sequenceCuspCoefficient (j n : ℕ) : ℂ :=
  PowerSeries.coeff (137^(2*n)) (UpperHalfPlane.qExpansion 1 (sequenceCuspForm j))

theorem sequenceCuspCoefficient_eq_ofReal (j n : ℕ) :
    sequenceCuspCoefficient j n =
      Complex.ofReal ((quadraticRepresentationCount (primeSequence j) (2*n) : ℝ) -
        2 / ((sequenceGraph j).order : ℝ) *
          ∑ i ∈ Finset.range (2*n + 1), (137 : ℝ)^i) := by
  let : Fact (primeSequence j).Prime := ⟨(primeSequence_spec j).1⟩
  change PowerSeries.coeff (137^(2*n))
    (UpperHalfPlane.qExpansion 1
      (lpsThetaCuspidalRemainder (primeSequence j) (sequencePrime_mod_four_eq j))) = _
  rw [cuspCoefficient_eq_ofReal (primeSequence j) (primeSequence_spec j).2.1
    (sequencePrime_mod_four_eq j) n]
  congr 1
  have hord : ((sequenceGraph j).order : ℝ) =
      (primeSequence j : ℝ) * ((primeSequence j : ℝ)^2 - 1) / 2 := by
    rw [sequenceGraph_order]
    exact Spectral.pslOrder_cast (primeSequence j)
  rw [hord]
  have hq : (137 : ℝ) < primeSequence j := by exact_mod_cast (primeSequence_spec j).2.1
  have hd : (primeSequence j : ℝ) * ((primeSequence j : ℝ)^2 - 1) ≠ 0 := by
    apply mul_ne_zero
    · linarith
    · nlinarith
  field_simp [hd]
  ring

theorem sequenceCuspCoefficient_re (j n : ℕ) :
    (sequenceCuspCoefficient j n).re =
      (quadraticRepresentationCount (primeSequence j) (2*n) : ℝ) -
        2 / ((sequenceGraph j).order : ℝ) *
          ∑ i ∈ Finset.range (2*n + 1), (137 : ℝ)^i := by
  rw [sequenceCuspCoefficient_eq_ofReal]
  rfl

theorem sequenceCuspCoefficient_im (j n : ℕ) :
    (sequenceCuspCoefficient j n).im = 0 := by
  rw [sequenceCuspCoefficient_eq_ofReal]
  rfl

theorem norm_sequenceCuspCoefficient (j n : ℕ) :
    ‖sequenceCuspCoefficient j n‖ =
      |(quadraticRepresentationCount (primeSequence j) (2*n) : ℝ) -
        2 / ((sequenceGraph j).order : ℝ) *
          ∑ i ∈ Finset.range (2*n + 1), (137 : ℝ)^i| := by
  rw [sequenceCuspCoefficient_eq_ofReal, Complex.norm_real, Real.norm_eq_abs]

end

end IntervalsTuran.OriginalProof.Section2.LPS
