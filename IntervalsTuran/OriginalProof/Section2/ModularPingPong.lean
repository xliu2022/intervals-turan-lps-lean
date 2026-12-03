/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Extracted from TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, the 519-line proof
S_ModularGroup_exists_mulEquiv_freeProduct_quotient_center.
See external-audit/adapter-v0.10/modular-ping-pong/ for complete provenance.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularIrrationalAction
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.Tactic.FinCases
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.ZMod.Basic
public import Mathlib.SetTheory.Cardinal.Order

/-!
# The actual modular ping-pong representation

Positive and negative irrational points give the two ping-pong domains. The
resulting representation of the actual C₂*C₃ is injective, and S,T generation
identifies its image with the image of the concrete modular action.
-/

@[expose] public section

set_option autoImplicit false

open Matrix MatrixGroups ModularGroup
open scoped Pointwise
open scoped IntervalsTuran.OriginalProof.Section2.ModularGroupPingPong.IrrationalPt
open scoped IntervalsTuran.OriginalProof.Section2.ModularGroupPingPong

namespace IntervalsTuran.OriginalProof.Section2.ModularGroupPingPong

def Pos : Set IrrationalPt := {x | 0 < (x : ℝ)}

def Neg : Set IrrationalPt := {x | (x : ℝ) < 0}

theorem pos_nonempty : Pos.Nonempty := ⟨IrrationalPt.sqrtTwo, IrrationalPt.sqrtTwo_pos⟩

theorem neg_nonempty : Neg.Nonempty := ⟨IrrationalPt.negSqrtTwo, IrrationalPt.negSqrtTwo_neg⟩

theorem disjoint_pos_neg : Disjoint Pos Neg := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have h1 : (0 : ℝ) < (x : ℝ) := hx
  have h2 : (x : ℝ) < 0 := hx'
  linarith

theorem S_smul_coe (x : IrrationalPt) : ((S • x : IrrationalPt) : ℝ) = -1 / (x : ℝ) := by
  rw [smul_coe, moebius]
  norm_num [show (S 0 0 : ℤ) = 0 from rfl, show (S 0 1 : ℤ) = -1 from rfl,
    show (S 1 0 : ℤ) = 1 from rfl, show (S 1 1 : ℤ) = 0 from rfl]

theorem ST_smul_coe (x : IrrationalPt) :
    (((S * T) • x : IrrationalPt) : ℝ) = -1 / ((x : ℝ) + 1) := by
  rw [smul_coe, moebius]
  norm_num [show ((S * T) 0 0 : ℤ) = 0 from rfl, show ((S * T) 0 1 : ℤ) = -1 from rfl,
    show ((S * T) 1 0 : ℤ) = 1 from rfl, show ((S * T) 1 1 : ℤ) = 1 from rfl]

theorem ST_sq_smul_coe (x : IrrationalPt) :
    ((((S * T) * (S * T)) • x : IrrationalPt) : ℝ) = (-(x : ℝ) - 1) / (x : ℝ) := by
  rw [smul_coe, moebius]
  norm_num [show (((S * T) * (S * T)) 0 0 : ℤ) = -1 from rfl,
    show (((S * T) * (S * T)) 0 1 : ℤ) = -1 from rfl,
    show (((S * T) * (S * T)) 1 0 : ℤ) = 1 from rfl,
    show (((S * T) * (S * T)) 1 1 : ℤ) = 0 from rfl]
  ring

theorem S_smul_neg_mem_pos {x : IrrationalPt} (hx : x ∈ Neg) : S • x ∈ Pos := by
  show (0 : ℝ) < ((S • x : IrrationalPt) : ℝ)
  rw [S_smul_coe]
  exact div_pos_of_neg_of_neg (by norm_num) hx

theorem ST_smul_pos_mem_neg {x : IrrationalPt} (hx : x ∈ Pos) : (S * T) • x ∈ Neg := by
  show (((S * T) • x : IrrationalPt) : ℝ) < 0
  rw [ST_smul_coe]
  apply div_neg_of_neg_of_pos (by norm_num)
  have : (0 : ℝ) < (x : ℝ) := hx
  linarith

theorem ST_sq_smul_pos_mem_neg {x : IrrationalPt} (hx : x ∈ Pos) :
    ((S * T) * (S * T)) • x ∈ Neg := by
  show ((((S * T) * (S * T)) • x : IrrationalPt) : ℝ) < 0
  rw [ST_sq_smul_coe]
  have : (0 : ℝ) < (x : ℝ) := hx
  apply div_neg_of_neg_of_pos (by linarith) this


noncomputable def permS : Equiv.Perm IrrationalPt := toPerm S

noncomputable def permU : Equiv.Perm IrrationalPt := toPerm (S * T)

theorem permS_sq : permS ^ 2 = 1 := by
  rw [permS, ← map_pow, show S ^ 2 = -1 from by decide, toPerm_neg_one]

theorem permU_pow_three : permU ^ 3 = 1 := by
  rw [permU, ← map_pow, show (S * T) ^ 3 = -1 from by decide, toPerm_neg_one]

theorem permS_ne_one : permS ≠ 1 := by
  intro h
  have h2 : permS IrrationalPt.sqrtTwo = IrrationalPt.sqrtTwo := by rw [h]; rfl
  have h3 : ((S • IrrationalPt.sqrtTwo : IrrationalPt) : ℝ) = (IrrationalPt.sqrtTwo : ℝ) :=
    congrArg _ h2
  rw [S_smul_coe] at h3
  have hpos := IrrationalPt.sqrtTwo_pos
  have : -1 / (IrrationalPt.sqrtTwo : ℝ) < 0 := div_neg_of_neg_of_pos (by norm_num) hpos
  linarith

theorem permU_ne_one : permU ≠ 1 := by
  intro h
  have h2 : permU IrrationalPt.sqrtTwo = IrrationalPt.sqrtTwo := by rw [h]; rfl
  have h3 : (((S * T) • IrrationalPt.sqrtTwo : IrrationalPt) : ℝ)
      = (IrrationalPt.sqrtTwo : ℝ) := congrArg _ h2
  rw [ST_smul_coe] at h3
  have hpos := IrrationalPt.sqrtTwo_pos
  have : -1 / ((IrrationalPt.sqrtTwo : ℝ) + 1) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (by linarith)
  linarith

theorem permU_sq_ne_one : permU ^ 2 ≠ 1 := by
  intro h
  have h2 : (permU ^ 2) IrrationalPt.sqrtTwo = IrrationalPt.sqrtTwo := by rw [h]; rfl
  have hcoe : (permU ^ 2) IrrationalPt.sqrtTwo
      = (((S * T) * (S * T)) • IrrationalPt.sqrtTwo : IrrationalPt) := by
    rw [pow_two, permU, ← map_mul]
    rfl
  rw [hcoe] at h2
  have h3 : ((((S * T) * (S * T)) • IrrationalPt.sqrtTwo : IrrationalPt) : ℝ)
      = (IrrationalPt.sqrtTwo : ℝ) := congrArg _ h2
  rw [ST_sq_smul_coe] at h3
  have hpos := IrrationalPt.sqrtTwo_pos
  have : (-(IrrationalPt.sqrtTwo : ℝ) - 1) / (IrrationalPt.sqrtTwo : ℝ) < 0 :=
    div_neg_of_neg_of_pos (by linarith) hpos
  linarith

scoped instance fact_prime_two_freeProduct : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
scoped instance fact_prime_three_freeProduct : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem orderOf_permS : orderOf permS = 2 :=
  orderOf_eq_prime permS_sq permS_ne_one

theorem orderOf_permU : orderOf permU = 3 :=
  orderOf_eq_prime permU_pow_three permU_ne_one

open Subgroup

abbrev G23 (i : Fin 2) : Type := Multiplicative (ZMod (i.val + 2))

scoped instance factOneLt (i : Fin 2) : Fact (1 < i.val + 2) := ⟨by omega⟩

noncomputable def gen : Fin 2 → Equiv.Perm IrrationalPt := ![permS, permU]

@[scoped simp] theorem gen_zero : gen 0 = permS := rfl
@[scoped simp] theorem gen_one : gen 1 = permU := rfl

theorem gen_pow_eq_one (i : Fin 2) : gen i ^ (i.val + 2) = 1 := by
  fin_cases i
  · exact permS_sq
  · exact permU_pow_three

noncomputable def incl (i : Fin 2) : G23 i →* Equiv.Perm IrrationalPt where
  toFun x := gen i ^ (Multiplicative.toAdd x).val
  map_one' := by rw [toAdd_one, ZMod.val_zero, pow_zero]
  map_mul' x y := by
    rw [toAdd_mul, ZMod.val_add, ← pow_eq_pow_mod _ (gen_pow_eq_one i), pow_add]

theorem incl_ofAdd_one (i : Fin 2) : incl i (Multiplicative.ofAdd 1) = gen i := by
  show gen i ^ (Multiplicative.toAdd (Multiplicative.ofAdd (1 : ZMod (i.val + 2)))).val = gen i
  rw [toAdd_ofAdd, ZMod.val_one, pow_one]

theorem incl_zero_eq (h : G23 0) (hne : h ≠ 1) : incl 0 h = permS := by
  have hh : h = Multiplicative.ofAdd 1 := by
    revert hne; revert h; decide
  subst hh
  rw [incl_ofAdd_one, gen_zero]

theorem incl_one_eq (h : G23 1) (hne : h ≠ 1) :
    incl 1 h = permU ∨ incl 1 h = permU * permU := by
  have hh : h = Multiplicative.ofAdd 1 ∨
      h = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := by
    revert hne; revert h; decide
  rcases hh with rfl | rfl
  · left; rw [incl_ofAdd_one, gen_one]
  · right; rw [map_mul, incl_ofAdd_one, gen_one]

def pingPongSet : Fin 2 → Set IrrationalPt := ![Pos, Neg]

@[scoped simp] theorem pingPongSet_zero : pingPongSet 0 = Pos := rfl
@[scoped simp] theorem pingPongSet_one : pingPongSet 1 = Neg := rfl

theorem pingPong : Pairwise fun i j => ∀ h : G23 i, h ≠ 1 →
    incl i h • pingPongSet j ⊆ pingPongSet i := by
  intro i j hij h hne
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rintro _ ⟨y, hy, rfl⟩
    show incl 0 h • y ∈ Pos
    rw [incl_zero_eq h hne]
    exact S_smul_neg_mem_pos hy
  · rintro _ ⟨y, hy, rfl⟩
    show incl 1 h • y ∈ Neg
    rcases incl_one_eq h hne with h1 | h2
    · rw [h1]
      exact ST_smul_pos_mem_neg hy
    · rw [h2, permU, ← map_mul]
      exact ST_sq_smul_pos_mem_neg hy
  · exact absurd rfl hij

theorem three_le_card_factor_one : 3 ≤ Cardinal.mk (G23 1) := by
  have hc : Fintype.card (G23 1) = 3 := by decide
  rw [Cardinal.mk_fintype, hc]
  norm_num

theorem lift_injective : Function.Injective (Monoid.CoprodI.lift incl) := by
  apply Monoid.CoprodI.lift_injective_of_ping_pong incl
    (Or.inr ⟨1, three_le_card_factor_one⟩) pingPongSet
  · intro i
    fin_cases i
    · exact pos_nonempty
    · exact neg_nonempty
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact disjoint_pos_neg
    · exact disjoint_pos_neg.symm
    · exact absurd rfl hij
  · exact pingPong

theorem range_lift_eq : (Monoid.CoprodI.lift incl).range = toPerm.range := by
  apply le_antisymm
  · rw [Monoid.CoprodI.range_eq_iSup]
    apply iSup_le
    intro i
    rintro _ ⟨x, rfl⟩
    show gen i ^ (Multiplicative.toAdd x).val ∈ toPerm.range
    refine Subgroup.pow_mem _ ?_ _
    fin_cases i
    · exact ⟨S, rfl⟩
    · exact ⟨S * T, rfl⟩
  · rw [MonoidHom.range_eq_map, ← SpecialLinearGroup.SL2Z_generators, MonoidHom.map_closure,
      Subgroup.closure_le]
    rintro _ ⟨x, hx, rfl⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    have hS : toPerm S ∈ (Monoid.CoprodI.lift incl).range := by
      refine ⟨Monoid.CoprodI.of (i := 0) (Multiplicative.ofAdd 1), ?_⟩
      rw [Monoid.CoprodI.lift_of, incl_ofAdd_one, gen_zero, permS]
    have hST : toPerm (S * T) ∈ (Monoid.CoprodI.lift incl).range := by
      refine ⟨Monoid.CoprodI.of (i := 1) (Multiplicative.ofAdd 1), ?_⟩
      rw [Monoid.CoprodI.lift_of, incl_ofAdd_one, gen_one, permU]
    rcases hx with rfl | rfl
    · exact hS
    · have : toPerm T = (toPerm S)⁻¹ * toPerm (S * T) := by
        rw [← map_inv, ← map_mul, inv_mul_cancel_left]
      rw [this]
      exact mul_mem (inv_mem hS) hST

end IntervalsTuran.OriginalProof.Section2.ModularGroupPingPong
