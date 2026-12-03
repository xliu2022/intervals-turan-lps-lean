/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The coefficient comparison and numerical assembly adapt parts of the principal
Betti proof in TianyiPeng/fermats-last-theorem, fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. Complete source and the exact adaptation
are retained in external-audit/adapter-v0.8/principal-betti-assembly/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PrincipalTraceIndex
public import IntervalsTuran.OriginalProof.Section2.ParabolicPlusMinusRank
public import IntervalsTuran.OriginalProof.Section2.PrincipalPeriodReduction

/-!
# Assemble the sufficient principal Betti upper bound

The integer/rational rank comparison uses the actual compatible parabolic
bases. Adjoining minus one uses the actual restriction equivalence. The cusp
count and divisibility of the index are supplied by the newly proved principal
width and trace results.

Two group-theoretic inequalities remain explicit inputs: a sharp upper bound
on all rational characters and the cusp-constraint rank inequality. The final
principal cusp-form bound also retains the geometric dimension lower bound.
No complete Betti equality or reverse transfer inequality is required.
-/

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups
open Module ModularCurve.Period CongruenceSubgroup

namespace IntervalsTuran.OriginalProof.Section2.PrincipalBettiAssembly

open CuspWidth PrincipalCuspWidth PrincipalTraceIndex

/-- Actual integer and rational parabolic ranks agree for a finite-index subgroup. -/
theorem finrank_int_eq_finrank_rat (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    finrank ℤ (parabolicHoms ℤ Γ ℤ) = finrank ℚ (parabolicHoms ℚ Γ ℚ) := by
  obtain ⟨n, b, hb⟩ := exists_basis_parabolicHoms_of_isAddTorsionFree Γ
  obtain ⟨bQ, _⟩ := hb ℚ
  rw [finrank_eq_card_basis b, finrank_eq_card_basis bQ]

/-- The coefficient comparison and the actual plus/minus restriction identify
the integer principal rank with the rational rank on the extended subgroup. -/
theorem finrank_principal_int_eq_finrank_Gpm_rat (N : ℕ) [NeZero N] :
    finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) =
      finrank ℚ (parabolicHoms ℚ (Gpm N) ℚ) :=
  (finrank_int_eq_finrank_rat (Gamma N)).trans
    (finrank_parabolicHoms_sup_zpowers_neg_one ℚ (Gamma N) ℚ).symm

/-- The actual cusp count and index divisibility turn the two remaining
character inequalities into the sufficient Betti upper inequality. -/
theorem betti_upper_bound_of_character_bounds (N : ℕ) (hN : 2 ≤ N)
    (hcharacters : finrank ℚ (Additive (Gpm N) →+ ℚ) ≤ 1 + (Gpm N).index / 6)
    (hcusp : finrank ℚ (parabolicHoms ℚ (Gpm N) ℚ) + Nat.card (Cusp (Gpm N)) ≤
      finrank ℚ (Additive (Gpm N) →+ ℚ) + 1) :
    6 * N * finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) + 6 * (Gpm N).index ≤
      12 * N + N * (Gpm N).index := by
  haveI : NeZero N := ⟨by omega⟩
  obtain ⟨k, hk⟩ := six_dvd_index N hN
  have hk6 : (Gpm N).index / 6 = k := by
    rw [hk]
    exact Nat.mul_div_cancel_left k (by norm_num)
  have hbound : finrank ℚ (parabolicHoms ℚ (Gpm N) ℚ) + Nat.card (Cusp (Gpm N)) ≤
      2 + k := by omega
  rw [finrank_principal_int_eq_finrank_Gpm_rat N]
  calc
    6 * N * finrank ℚ (parabolicHoms ℚ (Gpm N) ℚ) + 6 * (Gpm N).index =
        (6 * N) * (finrank ℚ (parabolicHoms ℚ (Gpm N) ℚ) + Nat.card (Cusp (Gpm N))) := by
          rw [index_Gpm_eq N]
          ring
    _ ≤ (6 * N) * (2 + k) := Nat.mul_le_mul_left (6 * N) hbound
    _ = 12 * N + N * (Gpm N).index := by rw [hk]; ring

/-- The remaining group inequalities and geometric cusp-form lower bound
supply the exact principal-rank premise of the existing normal descent. -/
theorem principal_rank_bound_of_character_bounds_and_dimension (N : ℕ) (hN : 2 ≤ N)
    (hcharacters : finrank ℚ (Additive (Gpm N) →+ ℚ) ≤ 1 + (Gpm N).index / 6)
    (hcusp : finrank ℚ (parabolicHoms ℚ (Gpm N) ℚ) + Nat.card (Cusp (Gpm N)) ≤
      finrank ℚ (Additive (Gpm N) →+ ℚ) + 1)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    finrank ℤ (parabolicHoms ℤ (Gamma N) ℤ) ≤ 2 * finrank ℂ (CuspForm (Gamma N) 2) :=
  PrincipalPeriodReduction.principal_rank_bound_of_betti_bound_and_dimension N hN
    (betti_upper_bound_of_character_bounds N hN hcharacters hcusp) hdimension

/-- The same concrete inputs give the rank bound for each subgroup containing
the principal subgroup, with normality and finite index supplied internally. -/
theorem rank_bound_of_character_bounds_and_dimension
    (N : ℕ) (hN : 2 ≤ N) (Γ : Subgroup SL(2, ℤ)) (hle : Gamma N ≤ Γ)
    (hcharacters : finrank ℚ (Additive (Gpm N) →+ ℚ) ≤ 1 + (Gpm N).index / 6)
    (hcusp : finrank ℚ (parabolicHoms ℚ (Gpm N) ℚ) + Nat.card (Cusp (Gpm N)) ≤
      finrank ℚ (Additive (Gpm N) →+ ℚ) + 1)
    (hdimension : 12 * N + N * (Gpm N).index ≤
      12 * N * finrank ℂ (CuspForm (Gamma N) 2) + 6 * (Gpm N).index) :
    finrank ℤ (parabolicHoms ℤ Γ ℤ) ≤ 2 * finrank ℂ (CuspForm Γ 2) := by
  haveI : NeZero N := ⟨by omega⟩
  exact PrincipalPeriodReduction.rank_bound_of_principal_rank_bound N Γ hle
    (principal_rank_bound_of_character_bounds_and_dimension N hN hcharacters hcusp hdimension)

end IntervalsTuran.OriginalProof.Section2.PrincipalBettiAssembly
