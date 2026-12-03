/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ActualHeckePeriodLattice
public import IntervalsTuran.OriginalProof.Section2.PrincipalDimensionTheorem
public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriodPolynomial.CharacteristicPolynomial
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly

@[expose] public section

/-!
# Integral characteristic polynomial of the actual cusp Hecke operator

The proved real independence of the original integer period basis and the
actual Hecke action on that same lattice supply the integer polynomial.
No lattice, stability, rank inequality or polynomial is an input. Its square
is the characteristic polynomial of the actual integral period action.
In particular every cusp Hecke eigenvalue is an algebraic integer. A sharp
absolute-value bound still needs the separate arithmetic purity theorem.
-/

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.ActualCuspHeckePolynomial

open QEC.Coding.TannerLiftedProduct Module Polynomial
open scoped MatrixGroups ModularForm UpperHalfPlane

local instance latticeFinite (N : ℕ) [NeZero N] :
    Module.Finite ℤ (ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤)) :=
  ActualPeriodLattice.periodLattice_finite _

local instance latticeFree (N : ℕ) [NeZero N] :
    Module.Free ℤ (ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤)) :=
  ActualPeriodLattice.periodLattice_free _

local instance cuspFinite (N : ℕ) [NeZero N] :
    FiniteDimensional ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) 2) :=
  lpsGamma0CuspFiniteDimensional N 2

/-- The integer polynomial is supplied by the actual lattice and its proved action. -/
theorem exists_monic_map_eq_charpoly_and_period_charpoly_eq_sq
    (N p : ℕ) [NeZero N] [Fact p.Prime] (hN : 2 ≤ N) (hNp : p.Coprime N) :
    ∃ Q : ℤ[X], Q.Monic ∧
      Q.map (algebraMap ℤ ℂ) = (lpsCuspHeckeLinearMap N p hNp).charpoly ∧
      (ActualHeckePeriodLattice.heckeEnd N p hNp).charpoly = Q ^ 2 := by
  obtain ⟨Q, hQ, hQC, hQτ⟩ :=
    Module.End.exists_monic_map_eq_charpoly_and_charpoly_eq_sq_of_span_real_dual_eq_top
      (CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
        ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp))
      (HeckeGammaZeroTransport.charpoly_heckeTLinH_top_map_conj N p hNp)
      (ModularCurve.periodLatticeOf (CohCarrier.GammaH N ⊤))
      (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH N ⊤))
      (PrincipalDimensionTheorem.actual_period_basis_linearIndependent N hN)
      (ActualPeriodLattice.span_real_periodLatticeBasis_eq_top (CohCarrier.GammaH N ⊤))
      (ActualHeckePeriodLattice.heckeEnd N p hNp)
      (ActualHeckePeriodLattice.coe_heckeEnd_apply N p hNp)
  exact ⟨Q, hQ, hQC.trans (HeckeGammaZeroTransport.charpoly_heckeTLinH_top N p hNp), hQτ⟩

/-- The monic integer lift of the genuine cusp characteristic polynomial. -/
def polynomial (N p : ℕ) [NeZero N] [Fact p.Prime] (hN : 2 ≤ N)
    (hNp : p.Coprime N) : ℤ[X] :=
  (exists_monic_map_eq_charpoly_and_period_charpoly_eq_sq N p hN hNp).choose

theorem polynomial_monic (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hN : 2 ≤ N) (hNp : p.Coprime N) : (polynomial N p hN hNp).Monic :=
  (exists_monic_map_eq_charpoly_and_period_charpoly_eq_sq N p hN hNp).choose_spec.1

theorem polynomial_map (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hN : 2 ≤ N) (hNp : p.Coprime N) :
    (polynomial N p hN hNp).map (algebraMap ℤ ℂ) =
      (lpsCuspHeckeLinearMap N p hNp).charpoly :=
  (exists_monic_map_eq_charpoly_and_period_charpoly_eq_sq N p hN hNp).choose_spec.2.1

theorem period_charpoly_eq_sq (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hN : 2 ≤ N) (hNp : p.Coprime N) :
    (ActualHeckePeriodLattice.heckeEnd N p hNp).charpoly = (polynomial N p hN hNp) ^ 2 :=
  (exists_monic_map_eq_charpoly_and_period_charpoly_eq_sq N p hN hNp).choose_spec.2.2

/-- Actual eigenvalues are integral, with no Tate or purity premise. -/
theorem eigenvalue_isIntegral (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hN : 2 ≤ N) (hNp : p.Coprime N) (a : ℂ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) 2) (hf : f ≠ 0)
    (he : lpsCuspHeckeLinearMap N p hNp f = a • f) : IsIntegral ℤ a := by
  have hroot : (lpsCuspHeckeLinearMap N p hNp).charpoly.IsRoot a :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp
      (Module.End.hasEigenvalue_of_hasEigenvector
        ⟨Module.End.mem_eigenspace_iff.mpr he, hf⟩)
  refine ⟨polynomial N p hN hNp, polynomial_monic N p hN hNp, ?_⟩
  rw [← Polynomial.eval_map, polynomial_map]
  exact hroot

end IntervalsTuran.OriginalProof.Section2.ActualCuspHeckePolynomial
