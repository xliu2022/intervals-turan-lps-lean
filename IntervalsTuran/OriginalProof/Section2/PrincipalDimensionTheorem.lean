/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDegree
public import IntervalsTuran.OriginalProof.Section2.PrincipalDimensionFromCanonical

@[expose] public section

/-! # Unconditional principal-level dimension and period rank
The actual canonical-degree formula discharges the last geometric input of
the previous principal-rank assembly. Every statement here has only its
original level/group hypotheses: no hdimension or canonical-degree premise.
-/

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups

namespace IntervalsTuran.OriginalProof.Section2.PrincipalDimensionTheorem
open PrincipalCuspWidth Module ModularCurve.Period CongruenceSubgroup

theorem dimension_bound (N : ℕ) (hN : 2 ≤ N) :
    12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index := by
  have : NeZero N := ⟨by omega⟩
  apply PrincipalDimensionFromCanonical.dimension_bound_of_canonical_degree N hN
  exact (FunctionFieldCanonicalDegree.degree_differentialDivisor_eq N
    (FunctionFieldDifferentials.D_j_ne_zero N)).le

theorem principal_rank_bound (N : ℕ) (hN : 2 ≤ N) :
    finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) ≤ 2 * finrank ℂ (CuspForm (Gamma N) 2) :=
  PrincipalCharacterRankAssembly.principal_rank_bound_of_dimension N hN (dimension_bound N hN)

theorem rank_bound (N : ℕ) (hN : 2 ≤ N)
    (Γ : Subgroup SL(2, ℤ)) (hle : Gamma N ≤ Γ) :
    finrank ℤ (parabolicHoms ℤ Γ ℤ) ≤ 2 * finrank ℂ (CuspForm Γ 2) :=
  PrincipalCharacterRankAssembly.rank_bound_of_dimension N hN Γ hle (dimension_bound N hN)

theorem parabolic_rank_bound_GammaH (N : ℕ) (hN : 2 ≤ N) (H : Subgroup (ZMod N)ˣ) :
    finrank ℤ (parabolicHoms ℤ (CohCarrier.GammaH N H) ℤ) ≤
      2 * finrank ℂ (CuspForm (CohCarrier.GammaH N H) 2) :=
  PrincipalCharacterRankAssembly.parabolic_rank_bound_GammaH_of_dimension N hN H
    (dimension_bound N hN)

theorem actual_period_basis_linearIndependent (N : ℕ) (hN : 2 ≤ N) :
    letI : NeZero N := ⟨by omega⟩
    LinearIndependent ℝ (fun i =>
      (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH N ⊤) i :
        Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2))) :=
  PrincipalCharacterRankAssembly.actual_period_basis_linearIndependent_of_dimension N hN
    (dimension_bound N hN)

end IntervalsTuran.OriginalProof.Section2.PrincipalDimensionTheorem
