/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Section2.PrincipalCharacterBound
public import IntervalsTuran.OriginalProof.Section2.PrincipalCuspRankAssembly

@[expose] public section

/-!
# Supply both group-theoretic bounds in the actual principal period argument

The sharp character dimension bound is now proved for the actual plus/minus
principal subgroup. Together with the already supplied cusp-rank inequality,
this closes the sufficient Betti upper bound. The principal-rank, GammaH and
actual period-basis results retain only the geometric cusp-form dimension bound.
-/

set_option autoImplicit false
open scoped MatrixGroups
open scoped IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth
open Module ModularCurve.Period CongruenceSubgroup

namespace IntervalsTuran.OriginalProof.Section2.PrincipalCharacterRankAssembly

open PrincipalCuspWidth

/-- The sufficient Betti upper inequality now has no unsupplied dimension input. -/
theorem betti_upper_bound (N : ℕ) (hN : 2 ≤ N) :
    6 * N * finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) + 6 * (Gpm N).index ≤
      12 * N + N * (Gpm N).index :=
  PrincipalCuspRankAssembly.betti_upper_bound_of_character_bound N hN
    (PrincipalCharacterBound.finrank_addMonoidHom_Gpm_le N hN)

/-- Only the geometric cusp-form dimension bound remains at principal level. -/
theorem principal_rank_bound_of_dimension (N : ℕ) (hN : 2 ≤ N)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) ≤ 2 * finrank ℂ (CuspForm (Gamma N) 2) :=
  PrincipalCuspRankAssembly.principal_rank_bound_of_character_bound_and_dimension N hN
    (PrincipalCharacterBound.finrank_addMonoidHom_Gpm_le N hN) hdimension

/-- The same geometric bound descends to every group containing the principal subgroup. -/
theorem rank_bound_of_dimension (N : ℕ) (hN : 2 ≤ N)
    (Γ : Subgroup SL(2, ℤ)) (hle : Gamma N ≤ Γ)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    finrank ℤ (parabolicHoms ℤ Γ ℤ) ≤ 2 * finrank ℂ (CuspForm Γ 2) :=
  PrincipalCuspRankAssembly.rank_bound_of_character_bound_and_dimension N hN Γ hle
    (PrincipalCharacterBound.finrank_addMonoidHom_Gpm_le N hN) hdimension

/-- Supply the actual GammaH rank premise from geometry alone. -/
theorem parabolic_rank_bound_GammaH_of_dimension
    (N : ℕ) (hN : 2 ≤ N) (H : Subgroup (ZMod N)ˣ)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    finrank ℤ (parabolicHoms ℤ (CohCarrier.GammaH N H) ℤ) ≤
      2 * finrank ℂ (CuspForm (CohCarrier.GammaH N H) 2) :=
  PrincipalCuspRankAssembly.parabolic_rank_bound_GammaH_of_character_bound_and_dimension N hN H
    (PrincipalCharacterBound.finrank_addMonoidHom_Gpm_le N hN) hdimension

/-- The original actual period basis needs only the remaining geometric dimension bound. -/
theorem actual_period_basis_linearIndependent_of_dimension
    (N : ℕ) (hN : 2 ≤ N)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    letI : NeZero N := ⟨by omega⟩
    LinearIndependent ℝ (fun i =>
      (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH N ⊤) i :
        Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2))) :=
  PrincipalCuspRankAssembly.actual_period_basis_linearIndependent_of_character_bound_and_dimension
    N hN (PrincipalCharacterBound.finrank_addMonoidHom_Gpm_le N hN) hdimension

end IntervalsTuran.OriginalProof.Section2.PrincipalCharacterRankAssembly
