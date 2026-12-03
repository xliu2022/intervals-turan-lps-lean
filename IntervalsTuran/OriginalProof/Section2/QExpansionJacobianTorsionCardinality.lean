/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionJacobianPeriodTateEquiv
public import IntervalsTuran.OriginalProof.Section2.TateTorsionCardinality

@[expose] public section

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct

namespace IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard

open _root_.ModularCurve AlgebraicCurve

variable (N : ℕ) [NeZero N]
local notation "Λ" => periodLatticeOf (CohCarrier.GammaH N ⊤)
local instance : (CohCarrier.GammaH N ⊤).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma1_le_GammaH N ⊤)

/-- Every finite-order point of the actual period quotient comes from the
original arithmetic Jacobian. -/
theorem actualJHToPeriod_mem_range_of_isOfFinAddOrder
    (y : AnalyticOrbitDivisors.PeriodQuotient (CohCarrier.GammaH N ⊤))
    (hy : IsOfFinAddOrder y) : y ∈ (actualJHToPeriod N).range := by
  let e := actualPic0PeriodEquiv N ⊤
  obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
  have hny' : (n : ℤ) • y = 0 := by simpa only [natCast_zsmul] using hny
  have hy' : (n : ℤ) • e.symm y = 0 := by
    rw [← map_zsmul, hny', map_zero]
  obtain ⟨x, _, hx⟩ := JacobianBaseChange.toComplexPic0_torsion_surjective
    N ⊤ n (Nat.ne_of_gt hn) (e.symm y) hy'
  refine ⟨x, ?_⟩
  change e (JacobianBaseChange.toComplexPic0 N ⊤ x) = y
  rw [hx, e.apply_symm_apply]

variable (r : ℕ) [Fact r.Prime]

/-- A basis of the actual arithmetic Tate module, transported from the proved
finite integer basis of the original integral-period lattice. -/
def actualJHTateBasis :
    Module.Basis (Fin (Module.finrank ℤ Λ)) ℤ_[r] (TateModule r (JH N ⊤)) :=
  ((ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH N ⊤)).baseChange ℤ_[r]).map
    (actualJHTateToPeriodLatticeEquiv N r).symm

theorem actualJHTate_projection_surjective (n : ℕ) (y : JH N ⊤)
    (hy : y ∈ Submodule.torsionBy ℤ (JH N ⊤) ((r ^ n : ℕ) : ℤ)) :
    ∃ x : TateModule r (JH N ⊤), TateModule.proj r (JH N ⊤) n x = y :=
  TateTorsionCardinality.exists_proj_eq_of_periodMap ℂ Λ (actualJHToPeriod N)
    (actualJHToPeriod_injective N) (actualJHToPeriod_mem_range_of_isOfFinAddOrder N) n y hy

/-- The source Jacobian has the exact prime-power torsion count required by
the kernel/determinant comparison. No assertion about the residual Picard
group, or about equality of its Tate rank, is used. -/
theorem actualJH_natCard_torsionBy (n : ℕ) :
    Nat.card (Submodule.torsionBy ℤ (JH N ⊤) ((r ^ n : ℕ) : ℤ)) =
      (r ^ n) ^ Module.finrank ℤ Λ :=
  TateTorsionCardinality.natCard_torsionBy_of_basis_and_projection
    (actualJHTateBasis N r) (actualJHTate_projection_surjective N r) n

end IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard

#print axioms IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard.actualJHTateBasis
#print axioms IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard.actualJHTate_projection_surjective
#print axioms IntervalsTuran.OriginalProof.Section2.AnalyticOrbitPicard.actualJH_natCard_torsionBy
