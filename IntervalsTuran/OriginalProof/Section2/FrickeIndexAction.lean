/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The modular vector-action lemmas are selected from TianyiPeng/fermats-last-theorem
at commit 9e5f05a13048588eeef806e16f4cb2161801bc8a, originally copyright
Anthropic, PBC. Explicit permutations and the connection to the existing Gpm
are authored integrations. See external-audit/adapter-v0.14/fricke-index-action/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The actual modular action on nonzero Fricke indices

Row vectors over ZMod N carry the actual right matrix action of SL₂(ℤ).
The action is bijective at every level; its inverse-index version is a group
homomorphism into permutations. For nonzero N, the vectors fixed up to sign
detect the existing subgroup Gamma N joined with the central involution.

This arithmetic criterion does not assert separation or faithfulness of the
analytic Fricke functions.
-/

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FrickeIndexAction

def vecMulSL (N : ℕ) (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) : Fin 2 → ZMod N :=
  Matrix.vecMul a ((γ : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod N))

lemma vecMulSL_apply (N : ℕ) (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (j : Fin 2) :
    vecMulSL N a γ j = a 0 * (γ 0 j : ℤ) + a 1 * (γ 1 j : ℤ) := by
  simp [vecMulSL, Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.map_apply]

lemma vecMulSL_mul (N : ℕ) (a : Fin 2 → ZMod N) (γ δ : SL(2, ℤ)) :
    vecMulSL N a (γ * δ) = vecMulSL N (vecMulSL N a γ) δ := by
  have hmap : ((γ * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod N) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod N) *
        (δ : Matrix (Fin 2) (Fin 2) ℤ).map ((↑) : ℤ → ZMod N) := by
    rw [Matrix.SpecialLinearGroup.coe_mul]
    exact Matrix.map_mul (f := Int.castRingHom (ZMod N))
  simp only [vecMulSL, hmap, Matrix.vecMul_vecMul]

lemma vecMulSL_one (N : ℕ) (a : Fin 2 → ZMod N) : vecMulSL N a 1 = a := by
  simp [vecMulSL]

lemma vecMulSL_zero (N : ℕ) (γ : SL(2, ℤ)) : vecMulSL N 0 γ = 0 := by
  funext j; simp [vecMulSL_apply]

lemma vecMulSL_ne_zero {N : ℕ} {a : Fin 2 → ZMod N} (ha : a ≠ 0) (γ : SL(2, ℤ)) :
    vecMulSL N a γ ≠ 0 := by
  intro h
  apply ha
  have := congrArg (fun b ↦ vecMulSL N b γ⁻¹) h
  simpa [← vecMulSL_mul, vecMulSL_one, vecMulSL_zero] using this

lemma vecMulSL_of_mem_Gamma {N : ℕ} (a : Fin 2 → ZMod N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) : vecMulSL N a γ = a := by
  obtain ⟨h₀₀, h₀₁, h₁₀, h₁₁⟩ := CongruenceSubgroup.Gamma_mem.mp hγ
  funext j
  fin_cases j <;> simp [vecMulSL_apply, h₀₀, h₀₁, h₁₀, h₁₁]

lemma vecMulSL_neg (N : ℕ) (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) :
    vecMulSL N a (-γ) = -vecMulSL N a γ := by
  funext j
  simp [vecMulSL_apply, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, add_comm]

abbrev FrickeIdx (N : ℕ) : Type := {a : Fin 2 → ZMod N // a ≠ 0}

scoped instance frickeIdxFintype (N : ℕ) [NeZero N] : Fintype (FrickeIdx N) := by
  unfold FrickeIdx; infer_instance

def vecMulPerm (N : ℕ) (γ : SL(2, ℤ)) : Equiv.Perm (FrickeIdx N) where
  toFun i := ⟨vecMulSL N i.1 γ, vecMulSL_ne_zero i.2 γ⟩
  invFun i := ⟨vecMulSL N i.1 γ⁻¹, vecMulSL_ne_zero i.2 γ⁻¹⟩
  left_inv i := by
    apply Subtype.ext
    change vecMulSL N (vecMulSL N i.1 γ) γ⁻¹ = i.1
    rw [← vecMulSL_mul, mul_inv_cancel, vecMulSL_one]
  right_inv i := by
    apply Subtype.ext
    change vecMulSL N (vecMulSL N i.1 γ⁻¹) γ = i.1
    rw [← vecMulSL_mul, inv_mul_cancel, vecMulSL_one]

theorem vecMulPerm_apply (N : ℕ) (γ : SL(2, ℤ)) (i : FrickeIdx N) :
    (vecMulPerm N γ i).1 = vecMulSL N i.1 γ := rfl

theorem vecMulPerm_one (N : ℕ) : vecMulPerm N 1 = 1 := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  exact vecMulSL_one N i.1

theorem vecMulPerm_mul (N : ℕ) (γ δ : SL(2, ℤ)) :
    vecMulPerm N (γ * δ) = vecMulPerm N δ * vecMulPerm N γ := by
  apply Equiv.ext
  intro i
  apply Subtype.ext
  exact vecMulSL_mul N i.1 γ δ

def indexActionHom (N : ℕ) : SL(2, ℤ) →* Equiv.Perm (FrickeIdx N) where
  toFun γ := vecMulPerm N γ⁻¹
  map_one' := by rw [inv_one, vecMulPerm_one]
  map_mul' γ δ := by rw [mul_inv_rev, vecMulPerm_mul]

theorem indexActionHom_apply (N : ℕ) (γ : SL(2, ℤ)) (i : FrickeIdx N) :
    (indexActionHom N γ i).1 = vecMulSL N i.1 γ⁻¹ := rfl

theorem card_frickeIdx (N : ℕ) [NeZero N] : Fintype.card (FrickeIdx N) = N ^ 2 - 1 := by
  have h1 : Fintype.card (Fin 2 → ZMod N) = N ^ 2 := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h2 : Fintype.card {a : Fin 2 → ZMod N // a = 0} = 1 := Fintype.card_subtype_eq 0
  have h3 := Fintype.card_subtype_compl (fun a : Fin 2 → ZMod N => a = 0)
  rw [h1, h2] at h3
  exact h3

theorem mem_Gamma_or_neg_mem_of_vecMulSL {N : ℕ} [NeZero N] (γ : SL(2, ℤ))
    (h : ∀ a : Fin 2 → ZMod N, a ≠ 0 → vecMulSL N a γ = a ∨ vecMulSL N a γ = -a) :
    γ ∈ CongruenceSubgroup.Gamma N ∨ -γ ∈ CongruenceSubgroup.Gamma N := by

  rcases Nat.lt_or_ge 1 N with hN | hN
  · haveI : Fact (1 < N) := ⟨hN⟩
    have h10 : (1 : ZMod N) ≠ 0 := one_ne_zero
    have r1 := h ![1, 0] (fun e ↦ h10 (by simpa using congrFun e 0))
    have r2 := h ![0, 1] (fun e ↦ h10 (by simpa using congrFun e 1))
    have r3 := h ![1, 1] (fun e ↦ h10 (by simpa using congrFun e 0))
    simp only [funext_iff, Fin.forall_fin_two, vecMulSL_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, one_mul, zero_mul, add_zero, zero_add,
      Pi.neg_apply, neg_zero] at r1 r2 r3
    have e01 : ((γ 0 1 : ℤ) : ZMod N) = 0 := by rcases r1 with ⟨_, e⟩ | ⟨_, e⟩ <;> exact e
    have e10 : ((γ 1 0 : ℤ) : ZMod N) = 0 := by rcases r2 with ⟨e, _⟩ | ⟨e, _⟩ <;> exact e
    have e0011 : ((γ 0 0 : ℤ) : ZMod N) = ((γ 1 1 : ℤ) : ZMod N) := by
      rcases r3 with ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
        (rw [e10, add_zero] at c1; rw [e01, zero_add] at c2; rw [c1, c2])
    rw [CongruenceSubgroup.Gamma_mem, CongruenceSubgroup.Gamma_mem]
    simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Int.cast_neg, neg_eq_zero]
    rcases r1 with ⟨a1, _⟩ | ⟨a1, _⟩
    · left; exact ⟨a1, e01, e10, by rw [← e0011]; exact a1⟩
    · right; exact ⟨by rw [a1, neg_neg], e01, e10, by rw [← e0011, a1, neg_neg]⟩
  · have : N = 1 := by have := NeZero.ne N; omega
    subst this
    left
    simp [CongruenceSubgroup.Gamma_one_top]

theorem mem_Gpm_iff_vecMulSL (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    γ ∈ PrincipalCuspWidth.Gpm N ↔
      ∀ a : Fin 2 → ZMod N, a ≠ 0 → vecMulSL N a γ = a ∨ vecMulSL N a γ = -a := by
  constructor
  · intro h a _
    obtain ⟨δ, hδ, rfl | rfl⟩ := PrincipalCuspWidth.exists_of_mem_Gpm N h
    · exact Or.inl (vecMulSL_of_mem_Gamma a hδ)
    · exact Or.inr (by rw [vecMulSL_neg, vecMulSL_of_mem_Gamma a hδ])
  · intro h
    rcases mem_Gamma_or_neg_mem_of_vecMulSL γ h with hγ | hγ
    · exact PrincipalCuspWidth.mem_Gpm_of_mem N hγ
    · simpa only [neg_neg] using
        PrincipalCuspWidth.neg_mem_Gpm N (PrincipalCuspWidth.mem_Gpm_of_mem N hγ)

end IntervalsTuran.OriginalProof.Section2.FrickeIndexAction
