/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDegree
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldRamificationSum
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspInjection
public import IntervalsTuran.OriginalProof.Section2.PrincipalCharacterBound
public import IntervalsTuran.OriginalProof.Section2.PrincipalBettiAssembly
public import IntervalsTuran.OriginalProof.Section2.CuspPeterssonRiesz
public import IntervalsTuran.OriginalProof.Section2.ActualPeriodLattice

/-! # Actual dimension and period prerequisites for the Riemann form

The principal-level canonical degree, actual cusp injection, and proved
character bounds supply the congruence rank bound. The original period map
and Petersson representation are exposed with their literal integral types.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open Module CongruenceSubgroup UpperHalfPlane MeasureTheory

namespace IntervalsTuran.OriginalProof.Section2.CongruencePeriodRank
open AlgebraicCurve LevelNFunctionField FunctionFieldDifferentials
open FunctionFieldCanonicalDivisors PrincipalCuspWidth
open ModularCurve.Period
open scoped LevelNFunctionField PrincipalCuspWidth

theorem dimension_bound (N : ℕ) (hN : 2 ≤ N) :
    12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index := by
  haveI : NeZero N := ⟨by omega⟩
  have hcanonical := (FunctionFieldCanonicalDegree.degree_differentialDivisor_eq N
    (FunctionFieldDifferentials.D_j_ne_zero N)).le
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

theorem principal_rank_bound (N : ℕ) (hN : 2 ≤ N) :
    finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) ≤ 2 * finrank ℂ (CuspForm (Gamma N) 2) := by
  haveI : NeZero N := ⟨by omega⟩
  exact PrincipalBettiAssembly.principal_rank_bound_of_character_bounds_and_dimension N hN
    (PrincipalCharacterBound.finrank_addMonoidHom_Gpm_le N hN)
    (BassSerreCuspDim.finrank_parabolicHoms_add_natCard_le_finrank_addMonoidHom_add_one
      (Gpm N) (neg_one_mem_Gpm N) ℚ)
    (dimension_bound N hN)

theorem rank_bound (Γ : Subgroup SL(2, ℤ)) (hΓ : IsCongruenceSubgroup Γ) :
    finrank ℤ (parabolicHoms ℤ Γ ℤ) ≤ 2 * finrank ℂ (CuspForm Γ 2) :=
  PrincipalPeriodReduction.rank_bound_of_isCongruenceSubgroup Γ hΓ principal_rank_bound

end IntervalsTuran.OriginalProof.Section2.CongruencePeriodRank

namespace ModularCurve
open IntervalsTuran.OriginalProof.Section2

theorem finrank_real_parabolicHoms_le_two_mul_finrank_cuspForm_of_isCongruenceSubgroup
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hΓ : IsCongruenceSubgroup Γ) :
    finrank ℝ (Period.parabolicHoms ℝ Γ ℝ) ≤ 2 * finrank ℂ (CuspForm Γ 2) := by
  rw [ActualPeriodSpace.finrank_parabolic_real_eq_int Γ]
  exact CongruencePeriodRank.rank_bound Γ hΓ

theorem exists_isParabolicHom_apply_eq_periodOf (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    ∃ Φ : Additive Γ →+ Module.Dual ℂ (CuspForm Γ 2),
      Period.IsParabolicHom Γ Φ ∧ ∀ γ : Γ, Φ (Additive.ofMul γ) = periodOf Γ γ := by
  refine ⟨ActualPeriodLattice.periodFunctionalHom Γ, ?_, fun γ => rfl⟩
  intro γ hγ
  ext f
  change periodOf Γ γ f = 0
  rw [← periodMapOf_apply_eq_periodOf]
  exact (periodMapOf_mem_parabolicHoms Γ f) γ hγ

theorem exists_cuspForm_petersson_eq_of_finiteIndex
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (ℓ : Module.Dual ℂ (CuspForm Γ 2)) :
    ∃ f : CuspForm Γ 2, ∀ g : CuspForm Γ 2,
      Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet Γ,
        petersson 2 ⇑f ⇑g τ) = ℓ g := by
  have hpm : Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) = Γ :=
    sup_eq_left.mpr (Subgroup.zpowers_le.mpr hneg)
  simpa only [CuspPeterssonRiesz.B, CuspPeterssonRiesz.FS, hpm] using CuspPeterssonRiesz.main (Γ := Γ) ℓ

end ModularCurve
