/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The zero-sum extension proof is extracted from TianyiPeng/fermats-last-theorem,
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a. The complete 194-line source,
licenses and exact patch are retained in external-audit/adapter-v0.11/sl2-zero-sum-extension/.
The final three generator-interface lemmas are authored integration results.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SL2CuspTransport
public import IntervalsTuran.OriginalProof.Section2.CoprodZeroSumExtension
public import IntervalsTuran.OriginalProof.Section2.CuspWidth
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Zero-sum cusp assignments on actual subgroups of SL₂(ℤ)

Transport the existing free-product extension through the actual quotient
projection and cusp equivalence. The expanded theorem retains every membership
proof argument and arbitrary additive commutative targets. The final lemmas
identify its generators with the existing CuspWidth.genΓ construction.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix MatrixGroups Subgroup MulAction

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.BassSerreCuspSL2

theorem exists_addMonoidHom_conj_T_pow_minimalPeriod_eq_of_finsum_eq_zero (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex]
    (hneg : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ Γ) (R : Type) [AddCommGroup R]
    (a : MulAction.orbitRel.Quotient (Subgroup.zpowers ModularGroup.T)
          (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ Γ) → R)
    (ha : ∑ᶠ c, a c = 0) :
    ∃ φ : Additive Γ →+ R,
      ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℤ)
        (hg : g⁻¹ * ModularGroup.T ^ Function.minimalPeriod (fun x => ModularGroup.T • x)
                (g : Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ Γ) * g ∈ Γ),
        φ (Additive.ofMul ⟨_, hg⟩)
          = a (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers ModularGroup.T) _)
              (g : Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ Γ)) := by
  haveI : (Hm Γ).FiniteIndex := ⟨by rw [index_Hm Γ hneg]; exact Subgroup.FiniteIndex.index_ne_zero⟩

  set a' : MulAction.orbitRel.Quotient (Subgroup.zpowers τ) (Gp ⧸ Hm Γ) → R :=
    fun c => a ((Θ Γ hneg).symm c) with ha'def
  have ha' : ∑ᶠ c, a' c = 0 := by
    rw [← ha]
    exact finsum_eq_of_bijective (Θ Γ hneg).symm (Θ Γ hneg).symm.bijective fun c => rfl
  obtain ⟨φH, hφH⟩ :=
    CoprodZeroSumExtension.exists_addMonoidHom_conj_pow_minimalPeriod_eq_of_finsum_eq_zero τ rfl (Hm Γ) R a' ha'
  refine ⟨φH.comp (MonoidHom.toAdditive (π.subgroupMap Γ)), fun g hg => ?_⟩
  have hk : (π g)⁻¹ * τ ^ Function.minimalPeriod (fun x => τ • x) ((π g : Gp) : Gp ⧸ Hm Γ) * π g
      ∈ Hm Γ := by
    rw [← θ_mk Γ, ← minimalPeriod_eq Γ hneg, ← π_T, ← map_pow, ← map_inv, ← map_mul,
      ← map_mul, ← mem_Γ_iff Γ hneg]
    exact hg
  have key := hφH (π g) hk
  rw [AddMonoidHom.comp_apply]
  have hmap : (MonoidHom.toAdditive (π.subgroupMap Γ)) (Additive.ofMul ⟨_, hg⟩)
      = Additive.ofMul ⟨_, hk⟩ := by
    show Additive.ofMul (π.subgroupMap Γ ⟨_, hg⟩) = _
    congr 1
    apply Subtype.ext
    show π (g⁻¹ * ModularGroup.T ^ _ * g) = _
    rw [map_mul, map_mul, map_inv, map_pow, π_T, minimalPeriod_eq Γ hneg, θ_mk]
  rw [hmap, key, ha'def]
  show a ((Θ Γ hneg).symm (Θ Γ hneg (Quotient.mk _ (g : SL(2, ℤ) ⧸ Γ)))) = _
  rw [Equiv.symm_apply_apply]

/-! The actual pre-existing cusp generator supplies the membership argument. -/

theorem conj_T_pow_minimalPeriod_mem (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) :
    g⁻¹ * ModularGroup.T ^ Function.minimalPeriod (fun x => ModularGroup.T • x)
      (g : SL(2, ℤ) ⧸ Γ) * g ∈ Γ := by
  simpa only [CuspWidth.gen, CuspWidth.width, zpow_natCast] using CuspWidth.gen_mem Γ g

theorem genΓ_eq_conj_T_pow_minimalPeriod (Γ : Subgroup SL(2, ℤ)) (g : SL(2, ℤ)) :
    CuspWidth.genΓ Γ g = ⟨_, conj_T_pow_minimalPeriod_mem Γ g⟩ := by
  apply Subtype.ext
  simp only [CuspWidth.genΓ, CuspWidth.gen, CuspWidth.width, zpow_natCast]

theorem exists_addMonoidHom_genΓ_eq_of_finsum_eq_zero
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
    (R : Type) [AddCommGroup R] (a : CuspWidth.Cusp Γ → R) (ha : ∑ᶠ c, a c = 0) :
    ∃ φ : Additive Γ →+ R, ∀ g : SL(2, ℤ),
      φ (Additive.ofMul (CuspWidth.genΓ Γ g)) =
        a (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers ModularGroup.T) _)
          (g : SL(2, ℤ) ⧸ Γ)) := by
  obtain ⟨φ, hφ⟩ :=
    exists_addMonoidHom_conj_T_pow_minimalPeriod_eq_of_finsum_eq_zero Γ hneg R a ha
  refine ⟨φ, fun g => ?_⟩
  rw [genΓ_eq_conj_T_pow_minimalPeriod]
  exact hφ g (conj_T_pow_minimalPeriod_mem Γ g)

end IntervalsTuran.OriginalProof.Section2.BassSerreCuspSL2
