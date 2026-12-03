/-
Copyright 2026 Anthropic, PBC. See the accompanying upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The actual principal-cusp membership and width computations are extracted from
TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Source and exact adaptation records: external-audit/adapter-v0.8/principal-cusp-width/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CuspWidth
public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Width and cusp count for the principal subgroup with -1 adjoined

For the actual subgroup `Gpm N = Gamma N ⊔ zpowers (-1)`, a power `T^n`
belongs to the group exactly when `N` divides `n`. Normality makes every
cusp width equal to `N`. Summing orbit widths gives the actual group index
as `N` times the number of cusps. The width and index theorems require only
`NeZero N`, so levels one and two are included.

No Betti-rank formula or cusp-form dimension estimate is assumed or supplied.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth

open scoped MatrixGroups
open scoped IntervalsTuran.OriginalProof.Section2.CuspWidth
open MulAction Function CuspWidth

variable (N : ℕ)

abbrev Gpm : Subgroup SL(2, ℤ) := CongruenceSubgroup.Gamma N ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))

scoped instance zpowers_neg_one_normal : (Subgroup.zpowers (-1 : SL(2, ℤ))).Normal :=
  ⟨fun n hn g => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
    have hc : Commute g ((-1 : SL(2, ℤ)) ^ k) := (Commute.neg_one_right g).zpow_right k
    rw [hc.eq, mul_inv_cancel_right]
    exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k⟩

theorem neg_one_mem_Gpm : (-1 : SL(2, ℤ)) ∈ Gpm N :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

theorem mem_Gpm_of_mem {g : SL(2, ℤ)} (hg : g ∈ CongruenceSubgroup.Gamma N) : g ∈ Gpm N :=
  Subgroup.mem_sup_left hg

theorem neg_mem_Gpm {g : SL(2, ℤ)} (hg : g ∈ Gpm N) : -g ∈ Gpm N := by
  rw [← neg_one_mul]; exact (Gpm N).mul_mem (neg_one_mem_Gpm N) hg

theorem exists_of_mem_Gpm {g : SL(2, ℤ)} (hg : g ∈ Gpm N) :
    ∃ γ : SL(2, ℤ), γ ∈ CongruenceSubgroup.Gamma N ∧ (g = γ ∨ g = -γ) := by
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hg
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  refine ⟨y, hy, ?_⟩
  have h2 : ((-1 : SL(2, ℤ)) ^ (2 : ℤ)) = 1 := by rw [zpow_two]; simp
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [← two_mul, zpow_mul, h2, one_zpow, mul_one]
  · right
    rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one, mul_neg_one]

scoped instance Gpm_finiteIndex [NeZero N] : (Gpm N).FiniteIndex :=
  Subgroup.finiteIndex_of_le (le_sup_left : CongruenceSubgroup.Gamma N ≤ Gpm N)

theorem Gpm_normal : (Gpm N).Normal := by
  refine ⟨fun g hg x => ?_⟩
  obtain ⟨γ, hγ, h⟩ := exists_of_mem_Gpm N hg
  have hc : x * γ * x⁻¹ ∈ CongruenceSubgroup.Gamma N :=
    (CongruenceSubgroup.Gamma_normal N).conj_mem γ hγ x
  rcases h with rfl | rfl
  · exact mem_Gpm_of_mem N hc
  · rw [mul_neg, neg_mul]
    exact neg_mem_Gpm N (mem_Gpm_of_mem N hc)

theorem conj_mem_Gpm_iff (g x : SL(2, ℤ)) : g⁻¹ * x * g ∈ Gpm N ↔ x ∈ Gpm N := by
  constructor
  · intro h
    have := (Gpm_normal N).conj_mem _ h g
    rwa [show g * (g⁻¹ * x * g) * g⁻¹ = x by group] at this
  · intro h
    have := (Gpm_normal N).conj_mem _ h g⁻¹
    rwa [inv_inv] at this

theorem T_zpow_mem_Gpm_iff [NeZero N] (n : ℤ) :
    ModularGroup.T ^ n ∈ Gpm N ↔ (N : ℤ) ∣ n := by
  constructor
  · intro h
    obtain ⟨γ, hγ, h⟩ := exists_of_mem_Gpm N h
    rw [CongruenceSubgroup.Gamma_mem] at hγ
    have hb := hγ.2.1
    rcases h with h | h
    · rw [← h, ModularGroup.coe_T_zpow] at hb
      simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, Matrix.empty_val'] at hb
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    · have h' : γ = -(ModularGroup.T ^ n) := by rw [h, neg_neg]
      rw [h', Matrix.SpecialLinearGroup.coe_neg, ModularGroup.coe_T_zpow] at hb
      simp only [Matrix.neg_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.empty_val', Int.cast_neg,
        neg_eq_zero] at hb
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  · intro h
    apply mem_Gpm_of_mem
    have := CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma (N : ℤ) n h
    rwa [Int.natAbs_natCast] at this

theorem width_Gpm [NeZero N] (x : SL(2, ℤ) ⧸ Gpm N) : width (Gpm N) x = N := by
  induction x using QuotientGroup.induction_on with
  | H g =>
    have key : ∀ n : ℤ, (width (Gpm N) (g : SL(2, ℤ) ⧸ Gpm N) : ℤ) ∣ n ↔ (N : ℤ) ∣ n := by
      intro n
      rw [← conj_zpow_mem_iff, conj_mem_Gpm_iff, T_zpow_mem_Gpm_iff]
    apply Nat.dvd_antisymm
    · exact Int.natCast_dvd_natCast.mp ((key N).mpr (dvd_refl _))
    · exact Int.natCast_dvd_natCast.mp ((key _).mp (dvd_refl _))

theorem index_Gpm_eq [NeZero N] : (Gpm N).index = N * Nat.card (Cusp (Gpm N)) := by
  rw [Subgroup.index_eq_sum_minimalPeriod (Gpm N) ModularGroup.T]
  have : ∀ q : Cusp (Gpm N), minimalPeriod (ModularGroup.T • ·) q.out = N :=
    fun q => width_Gpm N q.out
  simp only [this, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card,
    mul_comm]

end IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth

end
