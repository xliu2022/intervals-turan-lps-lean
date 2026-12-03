/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Section2.CuspCharacterRank
public import IntervalsTuran.OriginalProof.Section2.PrincipalBettiAssembly
public import IntervalsTuran.OriginalProof.Section2.GammaHPrincipalPeriodReduction

@[expose] public section

/-!
# Supply the actual cusp-rank constraint in the principal period argument

The general cusp-character inequality specializes to the existing plus/minus
principal subgroup over the rationals. It supplies the previous `hcusp` input
in the Betti, principal-rank, normal-descent and actual LPS period-basis APIs.
The sharp bound on all rational characters and the geometric cusp-form
dimension lower bound remain the two explicit mathematical inputs.
-/

set_option autoImplicit false

open scoped MatrixGroups
open scoped IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth
open Module ModularCurve.Period CongruenceSubgroup

namespace IntervalsTuran.OriginalProof.Section2.PrincipalCuspRankAssembly

open CuspWidth PrincipalCuspWidth

/-- The actual rational cusp-rank inequality for the plus/minus principal subgroup. -/
theorem cusp_constraint_rank_Gpm (N : ℕ) [NeZero N] :
    finrank ℚ (parabolicHoms ℚ (Gpm N) ℚ) + Nat.card (Cusp (Gpm N)) ≤
      finrank ℚ (Additive (Gpm N) →+ ℚ) + 1 :=
  BassSerreCuspDim.finrank_parabolicHoms_add_natCard_le_finrank_addMonoidHom_add_one
    (Gpm N) (neg_one_mem_Gpm N) ℚ

/-- The sufficient Betti upper inequality now needs only the sharp character bound. -/
theorem betti_upper_bound_of_character_bound (N : ℕ) (hN : 2 ≤ N)
    (hcharacters : finrank ℚ (Additive (Gpm N) →+ ℚ) ≤ 1 + (Gpm N).index / 6) :
    6 * N * finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) + 6 * (Gpm N).index ≤
      12 * N + N * (Gpm N).index := by
  haveI : NeZero N := ⟨by omega⟩
  exact PrincipalBettiAssembly.betti_upper_bound_of_character_bounds N hN hcharacters
    (cusp_constraint_rank_Gpm N)

/-- Supply the principal-rank premise from the two remaining dimension bounds. -/
theorem principal_rank_bound_of_character_bound_and_dimension (N : ℕ) (hN : 2 ≤ N)
    (hcharacters : finrank ℚ (Additive (Gpm N) →+ ℚ) ≤ 1 + (Gpm N).index / 6)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) ≤ 2 * finrank ℂ (CuspForm (Gamma N) 2) := by
  haveI : NeZero N := ⟨by omega⟩
  exact PrincipalBettiAssembly.principal_rank_bound_of_character_bounds_and_dimension
    N hN hcharacters (cusp_constraint_rank_Gpm N) hdimension

/-- The same two inputs descend to every subgroup containing the principal subgroup. -/
theorem rank_bound_of_character_bound_and_dimension
    (N : ℕ) (hN : 2 ≤ N) (Γ : Subgroup SL(2, ℤ)) (hle : Gamma N ≤ Γ)
    (hcharacters : finrank ℚ (Additive (Gpm N) →+ ℚ) ≤ 1 + (Gpm N).index / 6)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    finrank ℤ (parabolicHoms ℤ Γ ℤ) ≤ 2 * finrank ℂ (CuspForm Γ 2) := by
  haveI : NeZero N := ⟨by omega⟩
  exact PrincipalBettiAssembly.rank_bound_of_character_bounds_and_dimension
    N hN Γ hle hcharacters (cusp_constraint_rank_Gpm N) hdimension

/-- Supply the actual GammaH parabolic-rank premise used by the LPS bridge. -/
theorem parabolic_rank_bound_GammaH_of_character_bound_and_dimension
    (N : ℕ) (hN : 2 ≤ N) (H : Subgroup (ZMod N)ˣ)
    (hcharacters : finrank ℚ (Additive (Gpm N) →+ ℚ) ≤ 1 + (Gpm N).index / 6)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    finrank ℤ (parabolicHoms ℤ (CohCarrier.GammaH N H) ℤ) ≤
      2 * finrank ℂ (CuspForm (CohCarrier.GammaH N H) 2) := by
  haveI : NeZero N := ⟨by omega⟩
  exact LPS.parabolic_rank_bound_GammaH_of_principal_rank_bound N H
    (principal_rank_bound_of_character_bound_and_dimension N hN hcharacters hdimension)

/-- The actual period basis has no separate cusp-constraint premise. -/
theorem actual_period_basis_linearIndependent_of_character_bound_and_dimension
    (N : ℕ) (hN : 2 ≤ N)
    (hcharacters : finrank ℚ (Additive (Gpm N) →+ ℚ) ≤ 1 + (Gpm N).index / 6)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    letI : NeZero N := ⟨by omega⟩
    LinearIndependent ℝ (fun i =>
      (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH N ⊤) i :
        Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2))) := by
  haveI : NeZero N := ⟨by omega⟩
  exact LPS.actual_period_basis_linearIndependent_of_principal_rank_bound N
    (principal_rank_bound_of_character_bound_and_dimension N hN hcharacters hdimension)

end IntervalsTuran.OriginalProof.Section2.PrincipalCuspRankAssembly
