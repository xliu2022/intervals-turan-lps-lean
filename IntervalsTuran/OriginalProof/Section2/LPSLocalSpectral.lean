/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSCuspHeckeBound
public import IntervalsTuran.OriginalProof.Section2.SpectralConnectivity

/-!
# The fixed-137 spectral reduction for an individual residue prime

This module removes the prime-sequence wrapper from the existing LPS
spectral argument. For any actual residue prime `q > 137` with `q % 4 = 1`
and root data, the restricted Hecke trace is the real Fourier coefficient
of the actual weight-two theta-minus-Eisenstein cusp form, multiplied by
half the actual graph order.

A sharp eigenvalue estimate for the genuine cusp Hecke operator at level
`(4*q)^2` then implies the sharp zero-sum bound for this particular Cayley
graph and hence generation. The arithmetic Hecke estimate is an explicit
premise throughout; this file does not assert or prove that estimate.
-/

@[expose] public section

open scoped BigOperators MatrixGroups UpperHalfPlane ModularForm

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct

noncomputable section

/-- The actual theta level is nonzero for each residue prime. -/
theorem localCuspLevel_ne_zero (q : ℕ) [Fact q.Prime] : (4 * q)^2 ≠ 0 :=
  pow_ne_zero _ (mul_ne_zero (by decide) (Fact.out : q.Prime).ne_zero)

/-- The degree prime `137` does not divide this actual theta level. -/
theorem localCuspLevel_coprime (q : ℕ) [Fact q.Prime] (hq : 137 < q) :
    Nat.Coprime 137 ((4 * q)^2) := by
  have hpq : Nat.Coprime 137 q :=
    (Nat.coprime_primes (by decide) (Fact.out : q.Prime)).mpr (by omega)
  exact ((by decide : Nat.Coprime 137 4).mul_right hpq).pow_right 2

local instance localCuspLevelNeZero (q : ℕ) [Fact q.Prime] : NeZero ((4 * q)^2) :=
  ⟨localCuspLevel_ne_zero q⟩

/-- The genuine cusp form for a single allowed residue prime. -/
def localCuspForm (q : ℕ) [Fact q.Prime] (hq4 : q % 4 = 1) :
    CuspForm (CongruenceSubgroup.Gamma0 ((4 * q)^2) :
      Subgroup (GL (Fin 2) ℝ)) 2 :=
  lpsThetaCuspidalRemainder q hq4

/-- Its actual Fourier coefficient at the even power `137^(2*n)`. -/
def localCuspCoefficient (q : ℕ) [Fact q.Prime] (hq4 : q % 4 = 1) (n : ℕ) : ℂ :=
  PowerSeries.coeff (137^(2*n)) (UpperHalfPlane.qExpansion 1 (localCuspForm q hq4))

/-- The order of the concrete graph, cast without truncated subtraction
or division into the real field. -/
theorem cayley_order_cast (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    ((cayley q hq D).order : ℝ) = (q : ℝ) * ((q : ℝ)^2 - 1) / 2 := by
  rw [cayley_order, ← Spectral.pslOrder_eq_standard]
  exact Spectral.pslOrder_cast q

/-- The actual Fourier coefficient is the exact representation-count
residual, with its main term normalized by the actual graph order. -/
theorem localCuspCoefficient_eq_ofReal (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q) (n : ℕ) :
    localCuspCoefficient q hq4 n =
      Complex.ofReal ((quadraticRepresentationCount q (2*n) : ℝ) -
        2 / ((cayley q hq D).order : ℝ) *
          ∑ i ∈ Finset.range (2*n + 1), (137 : ℝ)^i) := by
  change PowerSeries.coeff (137^(2*n))
    (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4)) = _
  rw [cuspCoefficient_eq_ofReal q hq hq4 n]
  congr 1
  rw [cayley_order_cast]
  have hqr : (137 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hd : (q : ℝ) * ((q : ℝ)^2 - 1) ≠ 0 := by
    apply mul_ne_zero
    · linarith
    · nlinarith
  field_simp [hd]
  ring

theorem localCuspCoefficient_re (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q) (n : ℕ) :
    (localCuspCoefficient q hq4 n).re =
      (quadraticRepresentationCount q (2*n) : ℝ) -
        2 / ((cayley q hq D).order : ℝ) *
          ∑ i ∈ Finset.range (2*n + 1), (137 : ℝ)^i := by
  rw [localCuspCoefficient_eq_ofReal q hq hq4 D n]
  rfl

theorem localCuspCoefficient_im (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q) (n : ℕ) :
    (localCuspCoefficient q hq4 n).im = 0 := by
  rw [localCuspCoefficient_eq_ofReal q hq hq4 D n]
  rfl

theorem heckePolynomial_eval_cayley_valency (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (n : ℕ) :
    (Hecke.polynomial 137 n).eval ((cayley q hq D).valency : ℝ) =
      ∑ i ∈ Finset.range (n + 1), (137 : ℝ)^i := by
  rw [cayley_valency]
  simpa only [Nat.cast_ofNat, show (137 : ℝ) + 1 = 138 by norm_num] using
    lpsHeckePolynomial_eval_add_one_eq_geomSum ℝ 137 n

/-- The restricted trace subtracts exactly one constant direction,
independently of connectivity or generation. -/
theorem cayley_zeroSumHeckeTrace_eq_quadraticCount (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q) (n : ℕ) :
    (cayley q hq D).zeroSumHeckeTrace 137 n =
      ((cayley q hq D).order : ℝ) / 2 * (quadraticRepresentationCount q n : ℝ) -
        ∑ i ∈ Finset.range (n + 1), (137 : ℝ)^i := by
  rw [(cayley q hq D).zeroSumHeckeTrace_eq_full_sub,
    heckePolynomial_eval_cayley_valency, cayley_hecke_trace_eq_representationCount]

/-- The exact local arithmetic-to-spectral identity, without any
Hecke bound or other unproved arithmetic premise. -/
theorem cayley_zeroSumHeckeTrace_eq_localCuspCoefficient_re (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q) (n : ℕ) :
    (cayley q hq D).zeroSumHeckeTrace 137 (2*n) =
      ((cayley q hq D).order : ℝ) / 2 * (localCuspCoefficient q hq4 n).re := by
  rw [cayley_zeroSumHeckeTrace_eq_quadraticCount, localCuspCoefficient_re q hq hq4 D n]
  field_simp [(cayley q hq D).order_real_ne_zero]

/-- The actual local Hecke eigenvalue estimate implies the optimal
even-prime-power coefficient estimate for this actual cusp form. -/
theorem localCuspCoefficient_bound_of_heckeEigenvalues (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1)
    (h : CuspHeckeEigenvalueBound ((4*q)^2) 137 (localCuspLevel_coprime q hq)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖localCuspCoefficient q hq4 n‖ ≤
        C * (((2*n+1 : ℕ) : ℝ) * (137 : ℝ)^n) :=
  cusp_even_coefficient_bound_of_hecke ((4*q)^2) 137
    (localCuspLevel_coprime q hq) h (localCuspForm q hq4)

/-- A coefficient estimate for this one actual cusp form gives the
sharp bound on the entire zero-sum space of this one actual graph. -/
theorem cayley_zeroSumBound_of_localCuspCoefficientBound (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q)
    (h : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ,
      ‖localCuspCoefficient q hq4 n‖ ≤
        C * (((2*n+1 : ℕ) : ℝ) * (137 : ℝ)^n)) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) := by
  obtain ⟨C, hC, hbound⟩ := h
  apply (cayley q hq D).hasZeroSumBound_of_heckeTraceGrowth (by norm_num)
  apply (cayley q hq D).heckeTraceGrowth_of_coefficient_bound (by norm_num)
    (((cayley q hq D).order : ℝ) / 2 * C) (by positivity)
  intro n
  rw [cayley_zeroSumHeckeTrace_eq_localCuspCoefficient_re q hq hq4 D n, abs_mul,
    abs_of_nonneg (show 0 ≤ ((cayley q hq D).order : ℝ) / 2 by positivity)]
  calc
    _ ≤ ((cayley q hq D).order : ℝ) / 2 * ‖localCuspCoefficient q hq4 n‖ :=
      mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    _ ≤ ((cayley q hq D).order : ℝ) / 2 *
        (C * (((2*n+1 : ℕ) : ℝ) * (137 : ℝ)^n)) :=
      mul_le_mul_of_nonneg_left (hbound n) (by positivity)
    _ = _ := by ring

/-- The local sharp spectral implication. Its sole unproved arithmetic
premise is visibly the estimate for the genuine cusp Hecke operator. -/
theorem cayley_zeroSumBound_of_heckeEigenvalues (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q)
    (h : CuspHeckeEigenvalueBound ((4*q)^2) 137 (localCuspLevel_coprime q hq)) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) :=
  cayley_zeroSumBound_of_localCuspCoefficientBound q hq hq4 D
    (localCuspCoefficient_bound_of_heckeEigenvalues q hq hq4 h)

/-- The entire zero-sum bound already implies actual generation;
generation is not an independent premise of the local spectral argument. -/
theorem cayley_generates_of_zeroSumBound (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (D : RootData q)
    (h : (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137)) :
    Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  apply (cayley q hq D).closure_generators_eq_top_of_zeroSum h
  rw [cayley_valency]
  exact ramanujanBound_lt_valency

/-- Actual generation follows conditionally from the one local cusp
Hecke input. This does not prove that arithmetic input. -/
theorem cayley_generates_of_heckeEigenvalues (q : ℕ) [Fact q.Prime]
    (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q)
    (h : CuspHeckeEigenvalueBound ((4*q)^2) 137 (localCuspLevel_coprime q hq)) :
    Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ :=
  cayley_generates_of_zeroSumBound q hq D
    (cayley_zeroSumBound_of_heckeEigenvalues q hq hq4 D h)

end

end IntervalsTuran.OriginalProof.Section2.LPS
