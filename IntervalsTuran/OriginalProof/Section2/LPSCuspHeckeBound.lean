/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckeComplexBound
public import IntervalsTuran.OriginalProof.Section2.LPSArithmeticInput
public import IntervalsTuran.OriginalProof.Vendor.QECertHeckeSpace.LPSCuspHeckeRealSpectrum

/-!
# The actual cusp Hecke spectrum controls the required LPS coefficients

The Petersson pairing, self-adjoint Hecke operator, finite dimension and real
eigenbasis in the imported modules are proved for the genuine weight-two
Mathlib cusp space. Here their actual Fourier expansion converts a bound on
the real Hecke eigenvalues to the optimal even prime-power coefficient bound.

The arithmetic eigenvalue bound remains an explicit premise. In particular,
real eigenvalues and a positive Petersson pairing alone do not prove it.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups UpperHalfPlane ModularForm

noncomputable section

/-- A bound on the eigenvalues of the genuine, unnormalised weight-two
Hecke operator. This is a proposition to prove, not an asserted theorem. -/
def CuspHeckeEigenvalueBound (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hNp : p.Coprime N) : Prop :=
  ∀ (x : ℝ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2),
    f ≠ 0 → lpsCuspHeckeLinearMap N p hNp f = (x : ℂ) • f →
      |x| ≤ 2 * Real.sqrt p

/-- The actual finite eigenbasis gives a coefficient bound for every cusp
form, including cusp spaces of dimension zero. Its constant may depend on
the form and the level. -/
theorem cusp_even_coefficient_bound_of_hecke (N p : ℕ)
    [NeZero N] [Fact p.Prime] (hNp : p.Coprime N)
    (h : CuspHeckeEigenvalueBound N p hNp)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖PowerSeries.coeff (p^(2*n)) (UpperHalfPlane.qExpansion 1 f)‖ ≤
        C * (((2*n+1 : ℕ) : ℝ) * (p : ℝ)^n) := by
  classical
  obtain ⟨b, lambda, hb, hexp⟩ :=
    lpsCuspHecke_exists_realCoefficientExpansion N p hNp
  have hbound (i) : |lambda i| ≤ 2 * Real.sqrt (p : ℝ) :=
    h (lambda i) (b i) (b.ne_zero i) (hb i)
  let a := fun i => b.repr f i
  let c := fun i => PowerSeries.coeff 1 (UpperHalfPlane.qExpansion 1 (b i))
  refine ⟨∑ i, ‖a i‖ * ‖c i‖, Finset.sum_nonneg (fun i _ =>
    mul_nonneg (norm_nonneg _) (norm_nonneg _)), ?_⟩
  intro n
  rw [hexp]
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  simpa only [Complex.ofReal_natCast] using
    Hecke.norm_sum_even_le hp lambda hbound a c n

/-- The actual sequence level is nonzero. -/
theorem sequenceCuspLevel_ne_zero (j : ℕ) : (4 * primeSequence j)^2 ≠ 0 := by
  have hq := (primeSequence_spec j).1.ne_zero
  exact pow_ne_zero _ (mul_ne_zero (by decide) hq)

/-- `137` is a good Hecke prime for every actual theta level. -/
theorem sequenceCuspLevel_coprime (j : ℕ) :
    Nat.Coprime 137 ((4 * primeSequence j)^2) := by
  have hq : Nat.Coprime 137 (primeSequence j) :=
    (Nat.coprime_primes (by decide) (primeSequence_spec j).1).mpr
      (by have h := (primeSequence_spec j).2.1; omega)
  exact ((by decide : Nat.Coprime 137 4).mul_right hq).pow_right 2

/-- The true Hecke endomorphism of the same cusp space containing
`sequenceCuspForm j`. -/
def sequenceCuspHecke (j : ℕ) :
    Module.End ℂ (CuspForm
      (CongruenceSubgroup.Gamma0 ((4 * primeSequence j)^2) : Subgroup (GL (Fin 2) ℝ)) 2) := by
  letI : NeZero ((4 * primeSequence j)^2) := ⟨sequenceCuspLevel_ne_zero j⟩
  letI : Fact (Nat.Prime 137) := ⟨by decide⟩
  exact lpsCuspHeckeLinearMap ((4 * primeSequence j)^2) 137
    (sequenceCuspLevel_coprime j)

/-- A remaining arithmetic theorem about the actual Hecke operator on the
full weight-two cusp space. No inhabitant is asserted in this file. -/
def SequenceCuspHeckeEigenvalueBound : Prop :=
  ∀ (j : ℕ) (x : ℝ)
    (f : CuspForm
      (CongruenceSubgroup.Gamma0 ((4 * primeSequence j)^2) : Subgroup (GL (Fin 2) ℝ)) 2),
    f ≠ 0 → sequenceCuspHecke j f = (x : ℂ) • f →
      |x| ≤ 2 * Real.sqrt 137

/-- An eigenvalue estimate on the genuine cusp space yields the optimal
coefficient estimate for the particular theta-minus-Eisenstein cusp form. -/
theorem sequenceOptimalCuspCoefficientBound_of_heckeEigenvalues
    (h : SequenceCuspHeckeEigenvalueBound) : SequenceOptimalCuspCoefficientBound := by
  intro j
  let : NeZero ((4 * primeSequence j)^2) := ⟨sequenceCuspLevel_ne_zero j⟩
  let : Fact (Nat.Prime 137) := ⟨by decide⟩
  have hbound : CuspHeckeEigenvalueBound ((4 * primeSequence j)^2) 137
      (sequenceCuspLevel_coprime j) := by
    intro x f hf heig
    exact h j x f hf heig
  exact cusp_even_coefficient_bound_of_hecke ((4 * primeSequence j)^2) 137
    (sequenceCuspLevel_coprime j) hbound (sequenceCuspForm j)

theorem sequenceCuspCoefficientGrowth_of_heckeEigenvalues
    (h : SequenceCuspHeckeEigenvalueBound) : SequenceCuspCoefficientGrowth :=
  sequenceCuspCoefficientGrowth_of_optimalBound
    (sequenceOptimalCuspCoefficientBound_of_heckeEigenvalues h)

end

end IntervalsTuran.OriginalProof.Section2.LPS
