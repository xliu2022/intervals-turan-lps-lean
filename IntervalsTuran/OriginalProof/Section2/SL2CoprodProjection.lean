/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Source: TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. Complete source, licenses and
an exact patch are retained in external-audit/adapter-v0.11/sl2-projection/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularFreeProduct
public import Mathlib.GroupTheory.Index

/-!
# The actual projection from SL₂(ℤ) to the existing free product

The projection uses the previously constructed equivalence and the actual cusp
word. For any subgroup containing −I, its image has the same preimage and index.
No finite-index hypothesis is needed for these statements.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix MatrixGroups Subgroup MulAction

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.BassSerreCuspSL2

abbrev G23 (i : Fin 2) : Type := Multiplicative (ZMod (i.val + 2))
abbrev Gp : Type := Monoid.CoprodI G23
abbrev PSL : Type := SL(2, ℤ) ⧸ Subgroup.center SL(2, ℤ)

/-- The same cusp word used by the existing free-product character construction. -/
abbrev τ : Gp := BassSerreCusp.τ

/-- The concrete, already verified specified-generator equivalence. -/
abbrev e : Gp ≃* PSL := ModularGroupPingPong.mulEquiv

theorem mem_center_iff_eq (A : SL(2, ℤ)) : A ∈ Subgroup.center SL(2, ℤ) ↔ A = 1 ∨ A = -1 :=
  ModularGroupPingPong.mem_center_iff_eq A

theorem e_of_zero : e (Monoid.CoprodI.of (i := 0) (Multiplicative.ofAdd 1)) = QuotientGroup.mk ModularGroup.S :=
  ModularGroupPingPong.mulEquiv_of_zero

theorem e_of_one : e (Monoid.CoprodI.of (i := 1) (Multiplicative.ofAdd 1))
    = QuotientGroup.mk (ModularGroup.S * ModularGroup.T) :=
  ModularGroupPingPong.mulEquiv_of_one

theorem e_τ : e τ = QuotientGroup.mk ModularGroup.T :=
  ModularFreeProduct.cuspGenerator_image

def π : SL(2, ℤ) →* Gp := e.symm.toMonoidHom.comp (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))

theorem π_apply (g : SL(2, ℤ)) : π g = e.symm (QuotientGroup.mk g) := rfl

theorem π_T : π ModularGroup.T = τ := by
  rw [π_apply, ← e_τ, MulEquiv.symm_apply_apply]

theorem π_surjective : Function.Surjective π :=
  e.symm.surjective.comp (QuotientGroup.mk'_surjective _)

theorem π_ker_le (Γ : Subgroup SL(2, ℤ)) (hneg : (-1 : SL(2, ℤ)) ∈ Γ) : π.ker ≤ Γ := by
  intro z hz
  rw [MonoidHom.mem_ker, π_apply, MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff] at hz
  rcases (mem_center_iff_eq z).mp hz with rfl | rfl
  · exact one_mem Γ
  · exact hneg

section Main

variable (Γ : Subgroup SL(2, ℤ))

abbrev Hm : Subgroup Gp := Γ.map π

theorem comap_Hm (hneg : (-1 : SL(2, ℤ)) ∈ Γ) : (Hm Γ).comap π = Γ := Subgroup.comap_map_eq_self (π_ker_le Γ hneg)

theorem mem_Γ_iff (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (g : SL(2, ℤ)) : g ∈ Γ ↔ π g ∈ Hm Γ := by
  conv_lhs => rw [← comap_Hm Γ hneg]
  rfl

theorem index_Hm (hneg : (-1 : SL(2, ℤ)) ∈ Γ) : (Hm Γ).index = Γ.index := Subgroup.index_map_eq _ π_surjective (π_ker_le Γ hneg)

end Main

end IntervalsTuran.OriginalProof.Section2.BassSerreCuspSL2
