/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The numerical assembly and congruence-subgroup reduction adapt the corresponding
proofs in TianyiPeng/fermats-last-theorem at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. See the retained upstream notices and
external-audit/adapter-v0.7/principal-period-reduction/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PeriodNormalDescent
public import IntervalsTuran.OriginalProof.Section2.ParabolicLevelOne
public import IntervalsTuran.OriginalProof.Section2.ActualPeriodRank

/-!
# Reduction of the actual period-rank problem to principal congruence subgroups

The actual normal-subgroup descent transfers a rank upper bound for one
principal congruence subgroup to every subgroup containing it. At level one
the bound is proved without additional inputs. At higher levels, the Betti
upper bound and the geometric cusp-form dimension lower bound are explicit
premises: this module does not assert that either has been proved. The Betti
equality is stronger than needed and is not required by this interface.

The final result supplies precisely the real linear independence needed by
the existing actual-period spectral bridge, without an extra lattice or basis.
-/

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups
open Module CongruenceSubgroup

namespace IntervalsTuran.OriginalProof.Section2.PrincipalPeriodReduction

/-- The elementary numerical assembly, with both outstanding mathematical
inputs stated on their actual principal-congruence objects. -/
theorem principal_rank_bound_of_betti_bound_and_dimension (N : ℕ) (hN : 2 ≤ N)
    (hbetti :
      6 * N * finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (Gamma N) ℤ) +
          6 * (Gamma N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))).index ≤
        12 * N + N * (Gamma N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))).index)
    (hdimension :
      12 * N + N * (Gamma N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))).index ≤
        12 * N * finrank ℂ (CuspForm (Gamma N) 2) +
          6 * (Gamma N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))).index) :
    finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (Gamma N) ℤ) ≤
      2 * finrank ℂ (CuspForm (Gamma N) 2) := by
  set r := finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (Gamma N) ℤ)
  set d := finrank ℂ (CuspForm (Gamma N) 2)
  set μ := (Gamma N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))).index
  have h1 : 6 * N * r + 6 * μ ≤ 12 * N * d + 6 * μ := le_trans hbetti hdimension
  have h2 : 6 * N * r ≤ 6 * N * (2 * d) := by
    have h3 : 6 * N * r ≤ 12 * N * d := Nat.le_of_add_le_add_right h1
    calc
      6 * N * r ≤ 12 * N * d := h3
      _ = 6 * N * (2 * d) := by ring
  have hpos : 0 < 6 * N := by omega
  exact Nat.le_of_mul_le_mul_left h2 hpos

/-- A single principal-level rank upper bound suffices for each containing
subgroup. The normality and finite-index proofs are supplied internally. -/
theorem rank_bound_of_principal_rank_bound (N : ℕ) [NeZero N]
    (Γ : Subgroup SL(2, ℤ)) (hle : Gamma N ≤ Γ)
    (hprincipal : finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (Gamma N) ℤ) ≤
      2 * finrank ℂ (CuspForm (Gamma N) 2)) :
    finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) ≤
      2 * finrank ℂ (CuspForm Γ 2) := by
  haveI : (Gamma N).Normal := Gamma_normal N
  exact ModularCurve.finrank_parabolicHoms_le_two_mul_finrank_cuspForm_of_le_of_normal
    (Gamma N) Γ hle inferInstance hprincipal

/-- The congruence case reduces to the higher principal levels. Level one
is discharged by the actual vanishing proof, rather than supplied as a premise. -/
theorem rank_bound_of_isCongruenceSubgroup (Γ : Subgroup SL(2, ℤ))
    (hΓ : IsCongruenceSubgroup Γ)
    (hprincipal : ∀ N : ℕ, 2 ≤ N →
      finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (Gamma N) ℤ) ≤
        2 * finrank ℂ (CuspForm (Gamma N) 2)) :
    finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) ≤
      2 * finrank ℂ (CuspForm Γ 2) := by
  obtain ⟨N, hN, hle⟩ := hΓ
  haveI : NeZero N := ⟨hN⟩
  apply rank_bound_of_principal_rank_bound N Γ hle
  rcases Nat.lt_or_ge N 2 with h | h
  · obtain rfl : N = 1 := by omega
    exact ParabolicLevelOne.finrank_parabolicHoms_gamma_one_le_two_mul_finrank_cuspForm
  · exact hprincipal N h

/-- With the principal-level upper bound, nondegeneracy supplies the other
inequality and gives the exact rank of parabolic characters. -/
theorem rank_eq_of_principal_rank_bound (N : ℕ) [NeZero N]
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hle : Gamma N ≤ Γ)
    (hprincipal : finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (Gamma N) ℤ) ≤
      2 * finrank ℂ (CuspForm (Gamma N) 2)) :
    finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) =
      2 * finrank ℂ (CuspForm Γ 2) :=
  le_antisymm (rank_bound_of_principal_rank_bound N Γ hle hprincipal)
    (ActualPeriodSpace.two_mul_finrank_cusp_le_parabolic Γ)

/-- The actual integer period basis is real linearly independent once the
principal-level rank upper bound is supplied. Real spanning is already proved. -/
theorem periodLatticeBasis_linearIndependent_of_principal_rank_bound
    (N : ℕ) [NeZero N] (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (hle : Gamma N ≤ Γ)
    (hprincipal : finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (Gamma N) ℤ) ≤
      2 * finrank ℂ (CuspForm (Gamma N) 2)) :
    LinearIndependent ℝ (fun i =>
      (ActualPeriodLattice.periodLatticeBasis Γ i : Module.Dual ℂ (CuspForm Γ 2))) :=
  ActualPeriodRank.linearIndependent_periodLatticeBasis_of_parabolic_rank_le Γ
    (rank_bound_of_principal_rank_bound N Γ hle hprincipal)

end IntervalsTuran.OriginalProof.Section2.PrincipalPeriodReduction
