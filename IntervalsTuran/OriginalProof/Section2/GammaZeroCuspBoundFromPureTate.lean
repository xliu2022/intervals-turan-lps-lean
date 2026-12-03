/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GammaZeroHeckeFrobeniusTate
public import IntervalsTuran.OriginalProof.Section2.QExpansionJacobianPeriodTateEquiv
public import IntervalsTuran.OriginalProof.Section2.ActualCuspHeckePolynomial
public import IntervalsTuran.OriginalProof.Section2.CuspHeckeTateBridge

@[expose] public section

/-! # The original cusp Hecke bound from an original Tate annihilator

All Hecke actions, the period comparison, the integral characteristic
polynomial, and the Frobenius quadratic relation are the actual proved
objects. The sole remaining arithmetic input is a monic pure polynomial
annihilating this very arithmetic Frobenius on the original JH Tate module.
-/
set_option autoImplicit false
set_option maxHeartbeats 200000
noncomputable section
open scoped TensorProduct MatrixGroups
open ModularCurve Polynomial Module
namespace IntervalsTuran.OriginalProof.Section2.LPS

local notation "Qb" => AlgebraicClosure ℚ
local instance actualTateFinite (M r : ℕ) [NeZero M] [Fact r.Prime] :
    Module.Finite ℤ_[r] (TateModule r (JH M ⊤)) :=
  (HeckePeriodLattice.tate_finite_and_free_of_period_lattice r
    (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH M ⊤))
    (AnalyticOrbitPicard.actualJHTateToPeriodLatticeEquiv M r)).1
local instance actualTateFree (M r : ℕ) [NeZero M] [Fact r.Prime] :
    Module.Free ℤ_[r] (TateModule r (JH M ⊤)) :=
  (HeckePeriodLattice.tate_finite_and_free_of_period_lattice r
    (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH M ⊤))
    (AnalyticOrbitPicard.actualJHTateToPeriodLatticeEquiv M r)).2

/-- The square of the actual integral cusp polynomial is the characteristic
polynomial of the actual Hecke action on the original arithmetic Tate module. -/
theorem actualJHTate_hecke_charpoly
    (M p r : ℕ) [NeZero M] [Fact p.Prime] [Fact r.Prime]
    (hM : 2 ≤ M) (hpM : p.Coprime M) :
    (TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤))
      (HeckeCorrespondence.pic0Hecke Qb M ⊤ p)).charpoly =
      ((ActualCuspHeckePolynomial.polynomial M p hM hpM) ^ 2).map
        (algebraMap ℤ ℤ_[r]) := by
  have h := HeckePeriodLattice.charpoly_tate_eq_map_of_period_lattice r
    (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH M ⊤))
    (AnalyticOrbitPicard.actualJHTateToPeriodLatticeEquiv M r)
    (TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤))
      (HeckeCorrespondence.pic0Hecke Qb M ⊤ p))
    (ActualHeckePeriodLattice.heckeEnd M p hpM)
    (AnalyticOrbitPicard.actualJHTateToPeriodLatticeEquiv_hecke_rep M r p hpM)
  exact h.trans (congrArg (Polynomial.map (algebraMap ℤ ℤ_[r]))
    (ActualCuspHeckePolynomial.period_charpoly_eq_sq M p hM hpM))

/-- The actual spectral conclusion consumes only purity and annihilation;
all geometric comparison, finite freeness and quadratic inputs are proved. -/
theorem cuspHeckeEigenvalueBound_of_actual_pure_tate_annihilator
    (A : ValuationSubring Qb) (M p r : ℕ) [NeZero M]
    [Fact p.Prime] [Fact r.Prime]
    (hA : A.LiesOverPrime p) (hp : 5 ≤ p) (hpM : p.Coprime M)
    (h4M : 4 ∣ M) (hpr : p ≠ r)
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ p)
    (P : ℤ[X]) (hP : P.Monic)
    (hpure : ∀ z : ℂ, (P.map (algebraMap ℤ ℂ)).IsRoot z →
      ‖z‖ = Real.sqrt (p : ℝ))
    (hPF : Polynomial.aeval
      (TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤))
        (JH.arithmeticGaloisRep M ⊤ σ))
      (P.map (algebraMap ℤ ℤ_[r])) = 0) :
    CuspHeckeEigenvalueBound M p hpM := by
  have hM : 2 ≤ M := (by norm_num : 2 ≤ 4).trans
    (Nat.le_of_dvd (NeZero.pos M) h4M)
  have hpM' : ¬ p ∣ M := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hpM
  exact cuspHeckeEigenvalueBound_of_integral_model (R := ℤ_[r]) (K := ℚ_[r])
    M p hpM P (ActualCuspHeckePolynomial.polynomial M p hM hpM)
    hP (ActualCuspHeckePolynomial.polynomial_monic M p hM hpM)
    (TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤))
      (JH.arithmeticGaloisRep M ⊤ σ))
    (TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤))
      (HeckeCorrespondence.pic0Hecke Qb M ⊤ p))
    hPF (HeckeReduction.gammaZero_tate_quadratic_end A M p hA hp hpM' h4M σ hσ r hpr)
    (actualJHTate_hecke_charpoly M p r hM hpM)
    (ActualCuspHeckePolynomial.polynomial_map M p hM hpM).symm hpure

end IntervalsTuran.OriginalProof.Section2.LPS
#print axioms IntervalsTuran.OriginalProof.Section2.LPS.actualJHTate_hecke_charpoly
#print axioms IntervalsTuran.OriginalProof.Section2.LPS.cuspHeckeEigenvalueBound_of_actual_pure_tate_annihilator
