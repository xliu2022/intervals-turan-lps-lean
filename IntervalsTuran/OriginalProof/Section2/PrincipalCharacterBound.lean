/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The generator lifting and evaluation argument is adapted from the retained
TianyiPeng/fermats-last-theorem character-rank source at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, originally copyright Anthropic, PBC.
Here a genuine bounded generating family replaces the free basis, and only
the dimension upper bound is proved. See external-audit/adapter-v0.12/
principal-character-bound/ for full source attribution and the exact changes.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CoprodGeneratorCount
public import IntervalsTuran.OriginalProof.Section2.PrincipalCoprodFreeAction
public import IntervalsTuran.OriginalProof.Section2.CuspCharacterRank

/-!
# The sharp rational character bound for the actual principal subgroup

Connected transversal edge generators are counted before lifting them through
the existing SL₂ projection. Their lifts together with −I generate the actual
subgroup. Characters in characteristic zero vanish on −I, so evaluation on the
bounded finite family is injective. No free basis or evaluation surjectivity is
assumed or constructed.
-/

@[expose] public section
set_option autoImplicit false

open Matrix MatrixGroups Subgroup Module
open scoped IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth
open scoped IntervalsTuran.OriginalProof.Section2.GroupTheory.BassSerre

noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.PrincipalCharacterBound

open BassSerreCuspSL2 PrincipalCuspWidth GroupTheory

variable (Γ : Subgroup SL(2, ℤ))

abbrev toImage : Γ →* Hm Γ := π.subgroupMap Γ

theorem eq_one_or_eq_neg_of_toImage_eq_one (hneg : (-1 : SL(2, ℤ)) ∈ Γ) {x : Γ}
    (h : toImage Γ x = 1) : x = 1 ∨ x = ⟨-1, hneg⟩ := by
  have h' : π (x : SL(2, ℤ)) = 1 := congrArg Subtype.val h
  rw [π_apply, MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff, mem_center_iff_eq] at h'
  rcases h' with h1 | h1
  · left; exact Subtype.ext h1
  · right; exact Subtype.ext h1

/-- Lift any actually generating family, adding only the known central involution. -/
theorem exists_lift_generators (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    {ι : Type*} (r : ι → Hm Γ) (hr : Subgroup.closure (Set.range r) = ⊤) :
    ∃ gens : ι → Γ, Subgroup.closure (Set.range gens ∪ {⟨-1, hneg⟩}) = ⊤ := by
  classical
  have hsurj := π.subgroupMap_surjective Γ
  choose gens hgens using fun i => hsurj (r i)
  refine ⟨gens, ?_⟩
  set C : Subgroup Γ := Subgroup.closure (Set.range gens ∪ {⟨-1, hneg⟩}) with hC
  have hnegC : (⟨-1, hneg⟩ : Γ) ∈ C := Subgroup.subset_closure (Set.mem_union_right _ rfl)
  have hgensC : ∀ i, gens i ∈ C := fun i =>
    Subgroup.subset_closure (Set.mem_union_left _ (Set.mem_range_self i))
  have hker : (toImage Γ).ker ≤ C := by
    intro x hx
    rcases eq_one_or_eq_neg_of_toImage_eq_one Γ hneg (MonoidHom.mem_ker.mp hx) with rfl | rfl
    · exact one_mem C
    · exact hnegC
  have himage : Subgroup.map (toImage Γ) C = ⊤ := by
    rw [eq_top_iff, ← hr, Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact ⟨gens i, hgensC i, hgens i⟩
  have hsup : C ⊔ (toImage Γ).ker = ⊤ := by
    rw [← Subgroup.comap_map_eq, himage, Subgroup.comap_top]
  exact (sup_of_le_left hker).symm.trans hsup

/-- Evaluation on a finite generating family modulo −I bounds character dimension. -/
theorem finrank_le_card_of_generators (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    {ι : Type*} [Finite ι] (gens : ι → Γ)
    (hcl : Subgroup.closure (Set.range gens ∪ {⟨-1, hneg⟩}) = ⊤)
    (K : Type) [Field K] [CharZero K] :
    finrank K (Additive Γ →+ K) ≤ Nat.card ι := by
  classical
  haveI : Fintype ι := Fintype.ofFinite _
  let ev : (Additive Γ →+ K) →ₗ[K] (ι → K) :=
    { toFun := fun φ i => φ (Additive.ofMul (gens i))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hneg0 : ∀ φ : Additive Γ →+ K, φ (Additive.ofMul (⟨-1, hneg⟩ : Γ)) = 0 := by
    intro φ
    have h2 : (⟨-1, hneg⟩ : Γ) * ⟨-1, hneg⟩ = 1 := by
      apply Subtype.ext
      show (-1 : SL(2, ℤ)) * -1 = 1
      rw [neg_mul_neg, one_mul]
    have : φ (Additive.ofMul (⟨-1, hneg⟩ : Γ)) + φ (Additive.ofMul (⟨-1, hneg⟩ : Γ)) = 0 := by
      rw [← map_add, ← ofMul_mul, h2, ofMul_one, map_zero]
    have h3 : (2 : K) * φ (Additive.ofMul (⟨-1, hneg⟩ : Γ)) = 0 := by rw [two_mul]; exact this
    exact (mul_eq_zero.mp h3).resolve_left two_ne_zero
  have hinj : Function.Injective ev := by
    intro φ ψ h
    have key : ∀ γ : Γ, φ (Additive.ofMul γ) = ψ (Additive.ofMul γ) := by
      intro γ
      have hγ : γ ∈ Subgroup.closure (Set.range gens ∪ {⟨-1, hneg⟩}) := by
        rw [hcl]; exact Subgroup.mem_top γ
      induction hγ using Subgroup.closure_induction with
      | mem x hx =>
        rcases hx with ⟨i, rfl⟩ | hx
        · exact congrFun h i
        · rw [Set.mem_singleton_iff] at hx
          subst hx
          rw [hneg0, hneg0]
      | one => rw [ofMul_one, map_zero, map_zero]
      | mul x y _ _ hx hy => rw [ofMul_mul, map_add, map_add, hx, hy]
      | inv x _ hx => rw [ofMul_inv, map_neg, map_neg, hx]
    exact AddMonoidHom.ext fun a => key (Additive.toMul a)
  simpa only [Module.finrank_fintype_fun_eq_card, Nat.card_eq_fintype_card] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- The actual rational character bound, with no unsupplied group-theoretic input. -/
theorem finrank_addMonoidHom_Gpm_le (N : ℕ) (hN : 2 ≤ N) :
    finrank ℚ (Additive (Gpm N) →+ ℚ) ≤ 1 + (Gpm N).index / 6 := by
  haveI : NeZero N := ⟨by omega⟩
  haveI := PrincipalCoprodFreeAction.finiteIndex_Hm_Gpm N hN
  have hfree := PrincipalCoprodFreeAction.vertex_action_free_Gpm N hN
  have hfree' := BassSerre.forall_smul_eq_of_forall_mem hfree
  obtain ⟨D, _, hD⟩ := BassSerre.exists_transversal (Hm (Gpm N)) (BassSerre.Vertex.mk 0 1)
  let R : Type := BassSerre.nonTreeRep (Hm (Gpm N)) hD
  haveI : Finite R := BassSerre.finite_nonTreeRep hD hfree'
  let r : R → Hm (Gpm N) := BassSerre.basisFun (Hm (Gpm N)) hD
  have hr : Subgroup.closure (Set.range r) = ⊤ := BassSerre.closure_range_basisFun hD hfree'
  obtain ⟨gens, hgens⟩ := exists_lift_generators (Gpm N) (neg_one_mem_Gpm N) r hr
  have hrank := finrank_le_card_of_generators (Gpm N) (neg_one_mem_Gpm N) gens hgens ℚ
  have hcount := BassSerre.nat_card_nonTreeRep_add_card_vertexOrbits_le hD hfree
  have horbit := FreeActionTree.card_vertexOrbits (Hm (Gpm N))
    (PrincipalCoprodFreeAction.conjTrivial_range_Gpm N hN)
  have hcard0 : Nat.card (G23 0) = 2 := PrincipalCoprodFreeAction.natCard_G23 0
  have hcard1 : Nat.card (G23 1) = 3 := PrincipalCoprodFreeAction.natCard_G23 1
  rw [hcard0, hcard1, PrincipalCoprodFreeAction.index_Hm_Gpm] at horbit
  rw [horbit, PrincipalCoprodFreeAction.index_Hm_Gpm] at hcount
  change _ ≤ Nat.card (BassSerre.nonTreeRep (Hm (Gpm N)) hD) at hrank
  obtain ⟨k, hk⟩ := PrincipalTraceIndex.six_dvd_index N hN
  omega

end IntervalsTuran.OriginalProof.Section2.PrincipalCharacterBound
end
