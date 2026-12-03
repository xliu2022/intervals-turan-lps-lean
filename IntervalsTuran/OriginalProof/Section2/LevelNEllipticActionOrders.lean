/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The lower-left-entry obstruction is selected from TianyiPeng/fermats-last-theorem
at 9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact Galois action orders are
an authored integration with the actual kernel theorem.
Complete sources and adaptations are retained in
external-audit/adapter-v0.16/leveln-elliptic-action-orders/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LevelNExactDegree

/-!
# Exact elliptic generator orders in the actual Galois group

For levels at least two the actual images of S and ST have orders two and
three over the same C(j). Their powers equal one exactly at the corresponding
multiples. The proof uses the actual signed principal subgroup kernel and its
lower-left matrix entry, with no extra faithfulness premise.

These are algebraic automorphism orders. Geometric place stability and
ramification are supplied separately.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LevelNEllipticActionOrders

open scoped MatrixGroups LevelNFunctionField LevelNFunctionAction LevelNFixedField
open LevelNExactDegree PrincipalCuspWidth

theorem entry_10_eq_zero_of_mem_Gpm (N : ℕ) {g : SL(2, ℤ)} (hg : g ∈ Gpm N) :
    ((g 1 0 : ℤ) : ZMod N) = 0 := by
  obtain ⟨γ, hγ, rfl | rfl⟩ := exists_of_mem_Gpm N hg
  · exact (CongruenceSubgroup.Gamma_mem.mp hγ).2.2.1
  · rw [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg,
      (CongruenceSubgroup.Gamma_mem.mp hγ).2.2.1, neg_zero]

theorem S_sq : (ModularGroup.S : SL(2, ℤ)) ^ 2 = -1 := by decide

theorem ST_cube : (ModularGroup.S * ModularGroup.T : SL(2, ℤ)) ^ 3 = -1 := by decide

theorem S_not_mem_Gpm {N : ℕ} (hN : 2 ≤ N) : ModularGroup.S ∉ Gpm N := by
  intro h
  haveI : Fact (1 < N) := ⟨hN⟩
  have h10 := entry_10_eq_zero_of_mem_Gpm N h
  simpa [ModularGroup.coe_S] using h10

theorem ST_not_mem_Gpm {N : ℕ} (hN : 2 ≤ N) : ModularGroup.S * ModularGroup.T ∉ Gpm N := by
  intro h
  haveI : Fact (1 < N) := ⟨hN⟩
  have h10 := entry_10_eq_zero_of_mem_Gpm N h
  simp [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_S, ModularGroup.coe_T,
    Matrix.mul_apply, Fin.sum_univ_two] at h10

theorem orderOf_galoisActionHom_S (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    orderOf (galoisActionHom N ModularGroup.S) = 2 := by
  apply orderOf_eq_prime
  · apply (galoisActionHom_pow_eq_one_iff N ModularGroup.S 2).mpr
    rw [S_sq]
    exact neg_one_mem_Gpm N
  · intro h
    apply S_not_mem_Gpm hN
    rw [← ker_galoisActionHom, MonoidHom.mem_ker]
    exact h

theorem orderOf_galoisActionHom_ST (N : ℕ) [NeZero N] (hN : 2 ≤ N) :
    orderOf (galoisActionHom N (ModularGroup.S * ModularGroup.T)) = 3 := by
  apply orderOf_eq_prime
  · apply (galoisActionHom_pow_eq_one_iff N (ModularGroup.S * ModularGroup.T) 3).mpr
    rw [ST_cube]
    exact neg_one_mem_Gpm N
  · intro h
    apply ST_not_mem_Gpm hN
    rw [← ker_galoisActionHom, MonoidHom.mem_ker]
    exact h

theorem galoisActionHom_S_pow_eq_one_iff (N : ℕ) [NeZero N] (hN : 2 ≤ N) (n : ℕ) :
    galoisActionHom N ModularGroup.S ^ n = 1 ↔ 2 ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_galoisActionHom_S N hN]

theorem galoisActionHom_ST_pow_eq_one_iff (N : ℕ) [NeZero N] (hN : 2 ≤ N) (n : ℕ) :
    galoisActionHom N (ModularGroup.S * ModularGroup.T) ^ n = 1 ↔ 3 ∣ n := by
  rw [← orderOf_dvd_iff_pow_eq_one, orderOf_galoisActionHom_ST N hN]

end IntervalsTuran.OriginalProof.Section2.LevelNEllipticActionOrders
