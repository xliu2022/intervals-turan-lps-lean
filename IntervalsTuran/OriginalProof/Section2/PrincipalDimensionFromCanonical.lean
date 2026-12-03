/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRamificationSum
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspInjection
public import IntervalsTuran.OriginalProof.Section2.PrincipalCharacterRankAssembly

@[expose] public section

/-! # The remaining canonical-degree input to the principal period argument

The actual ramification sum and analytic cusp-form injection are proved.
This reduction isolates the one global geometric input still needed: the
degree of a canonical divisor is at most twice the dimension of regular
differentials minus two. The input is explicit in every theorem below; these
are not unconditional dimension or period-basis theorems.
-/

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.PrincipalDimensionFromCanonical

open AlgebraicCurve LevelNFunctionField FunctionFieldDifferentials
open FunctionFieldCanonicalDivisors PrincipalCuspWidth
open Module ModularCurve.Period CongruenceSubgroup
open scoped MatrixGroups LevelNFunctionField

variable (N : ℕ) [NeZero N]

theorem dimension_bound_of_canonical_degree (hN : 2 ≤ N)
    (hcanonical : Divisor.degree (differentialDivisor N (D_j_ne_zero N)) ≤
      2 * (finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) - 2) :
    12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index := by
  have hlower := FunctionFieldRamificationSum.six_mul_level_mul_degree_differentialDivisor_ge N hN
  have hupper := mul_le_mul_of_nonneg_left hcanonical (show 0 ≤ 6 * (N : ℤ) by positivity)
  have hinj : (finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) ≤
      finrank ℂ (CuspForm (Gamma N) 2) := by
    exact_mod_cast FunctionFieldCuspInjection.finrank_regularDifferentials_le_cuspForm N
  have hmul := mul_le_mul_of_nonneg_left hinj (show 0 ≤ 12 * (N : ℤ) by positivity)
  have h : 12 * (N : ℤ) + (N : ℤ) * (Gpm N).index ≤
      12 * (N : ℤ) * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index := by
    nlinarith
  exact_mod_cast h

theorem principal_rank_bound_of_canonical_degree (hN : 2 ≤ N)
    (hcanonical : Divisor.degree (differentialDivisor N (D_j_ne_zero N)) ≤
      2 * (finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) - 2) :
    finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) ≤ 2 * finrank ℂ (CuspForm (Gamma N) 2) :=
  PrincipalCharacterRankAssembly.principal_rank_bound_of_dimension N hN
    (dimension_bound_of_canonical_degree N hN hcanonical)

theorem rank_bound_of_canonical_degree (hN : 2 ≤ N)
    (Γ : Subgroup SL(2, ℤ)) (hle : Gamma N ≤ Γ)
    (hcanonical : Divisor.degree (differentialDivisor N (D_j_ne_zero N)) ≤
      2 * (finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) - 2) :
    finrank ℤ (parabolicHoms ℤ Γ ℤ) ≤ 2 * finrank ℂ (CuspForm Γ 2) :=
  PrincipalCharacterRankAssembly.rank_bound_of_dimension N hN Γ hle
    (dimension_bound_of_canonical_degree N hN hcanonical)

theorem parabolic_rank_bound_GammaH_of_canonical_degree (hN : 2 ≤ N)
    (H : Subgroup (ZMod N)ˣ)
    (hcanonical : Divisor.degree (differentialDivisor N (D_j_ne_zero N)) ≤
      2 * (finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) - 2) :
    finrank ℤ (parabolicHoms ℤ (CohCarrier.GammaH N H) ℤ) ≤
      2 * finrank ℂ (CuspForm (CohCarrier.GammaH N H) 2) :=
  PrincipalCharacterRankAssembly.parabolic_rank_bound_GammaH_of_dimension N hN H
    (dimension_bound_of_canonical_degree N hN hcanonical)

theorem actual_period_basis_linearIndependent_of_canonical_degree (hN : 2 ≤ N)
    (hcanonical : Divisor.degree (differentialDivisor N (D_j_ne_zero N)) ≤
      2 * (finrank ℂ (regularDifferentials ℂ (FunctionField N)) : ℤ) - 2) :
    LinearIndependent ℝ (fun i =>
      (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH N ⊤) i :
        Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2))) :=
  PrincipalCharacterRankAssembly.actual_period_basis_linearIndependent_of_dimension N hN
    (dimension_bound_of_canonical_degree N hN hcanonical)

end IntervalsTuran.OriginalProof.Section2.PrincipalDimensionFromCanonical
