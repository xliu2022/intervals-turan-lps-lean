/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The cusp-character dimension bound is extracted from TianyiPeng/fermats-last-theorem,
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a, proof lines 16–129 and 133–139.
The extension supplier is replaced by the actual current-project theorem.
See external-audit/adapter-v0.11/cusp-character-rank/ for complete provenance.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SL2ZeroSumExtension
public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriods.Basic
public import Mathlib.GroupTheory.Schreier
public import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Tactic.NormNum

/-!
# The cusp constraint on the actual parabolic character space

Evaluation on actual cusp generators annihilates parabolic characters, while
all zero-sum cusp values lie in its range. Finite generation supplies finite
dimensionality of the full character space. Rank-nullity then gives the
required inequality over an arbitrary field, including positive characteristic.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix MatrixGroups Subgroup MulAction ModularCurve.Period
open scoped BigOperators

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.BassSerreCuspDim

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (K : Type) [Field K]

abbrev Cu : Type := orbitRel.Quotient (zpowers ModularGroup.T) (SL(2, ℤ) ⧸ Γ)

def cusp (x : SL(2, ℤ) ⧸ Γ) : Cu Γ := Quotient.mk (orbitRel (zpowers ModularGroup.T) _) x

theorem cusp_surjective : Function.Surjective (cusp Γ) := Quotient.mk_surjective

def wd (x : SL(2, ℤ) ⧸ Γ) : ℕ := Function.minimalPeriod (fun y => ModularGroup.T • y) x

theorem gen_mem (g : SL(2, ℤ)) : g⁻¹ * ModularGroup.T ^ wd Γ (g : SL(2, ℤ) ⧸ Γ) * g ∈ Γ := by
  have h0 : ModularGroup.T ^ wd Γ (g : SL(2, ℤ) ⧸ Γ) • (g : SL(2, ℤ) ⧸ Γ) = (g : SL(2, ℤ) ⧸ Γ) :=
    (MulAction.pow_smul_eq_iff_minimalPeriod_dvd).mpr dvd_rfl
  have h1 : ((ModularGroup.T ^ wd Γ (g : SL(2, ℤ) ⧸ Γ) * g : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ)
      = (g : SL(2, ℤ) ⧸ Γ) := h0
  rw [QuotientGroup.eq] at h1
  have h2 := Γ.inv_mem h1
  simpa only [_root_.mul_inv_rev, inv_inv, mul_assoc] using h2

def rep (c : Cu Γ) : SL(2, ℤ) := Quotient.out (Quotient.out c)

theorem cusp_rep (c : Cu Γ) : cusp Γ (rep Γ c : SL(2, ℤ) ⧸ Γ) = c := by
  rw [rep, QuotientGroup.out_eq', cusp]; exact Quotient.out_eq c

def genOf (c : Cu Γ) : Γ := ⟨_, gen_mem Γ (rep Γ c)⟩

theorem trace_genOf (c : Cu Γ) :
    ((genOf Γ c : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = 2 := by
  show (((rep Γ c)⁻¹ * ModularGroup.T ^ wd Γ (rep Γ c : SL(2, ℤ) ⧸ Γ) * rep Γ c : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ).trace = 2
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul, ← zpow_natCast, ModularGroup.coe_T_zpow]
  simp [Matrix.trace_fin_two]

def ev : (Additive Γ →+ K) →ₗ[K] (Cu Γ → K) where
  toFun φ c := φ (Additive.ofMul (genOf Γ c))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem parabolicHoms_le_ker : parabolicHoms K Γ K ≤ LinearMap.ker (ev Γ K) := by
  intro φ hφ
  rw [LinearMap.mem_ker]
  funext c
  exact hφ (genOf Γ c) (by rw [trace_genOf]; norm_num)

def sumL [Fintype (Cu Γ)] : (Cu Γ → K) →ₗ[K] K where
  toFun v := ∑ c, v c
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.mul_sum]

theorem ker_sumL_le_range (hneg : (-1 : SL(2, ℤ)) ∈ Γ) [Fintype (Cu Γ)] :
    LinearMap.ker (sumL Γ K) ≤ LinearMap.range (ev Γ K) := by
  intro v hv
  rw [LinearMap.mem_ker] at hv
  have hv' : ∑ᶠ c, v c = 0 := by rw [finsum_eq_sum_of_fintype]; exact hv
  obtain ⟨φ, hφ⟩ :=
    BassSerreCuspSL2.exists_addMonoidHom_conj_T_pow_minimalPeriod_eq_of_finsum_eq_zero
      Γ hneg K v hv'
  refine ⟨φ, funext fun c => ?_⟩
  show φ (Additive.ofMul (genOf Γ c)) = v c
  have key := hφ (rep Γ c) (gen_mem Γ (rep Γ c))
  exact key.trans (congrArg v (cusp_rep Γ c))

theorem finrank_ker_sumL_add_one [Fintype (Cu Γ)] :
    Module.finrank K (LinearMap.ker (sumL Γ K)) + 1 = Fintype.card (Cu Γ) := by
  classical
  have c₀ : Cu Γ := cusp Γ ((1 : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ)
  have hsurj : Function.Surjective (sumL Γ K) := fun r =>
    ⟨Pi.single c₀ r, by simp [sumL]⟩
  have h1 : Module.finrank K (LinearMap.range (sumL Γ K)) = 1 := by
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self]
  have h2 := LinearMap.finrank_range_add_finrank_ker (sumL Γ K)
  rw [h1, Module.finrank_fintype_fun_eq_card] at h2
  omega

theorem moduleFinite_hom : Module.Finite K (Additive Γ →+ K) := by
  classical
  haveI : Group.FG SL(2, ℤ) := Group.fg_iff.mpr
    ⟨{ModularGroup.S, ModularGroup.T}, SpecialLinearGroup.SL2Z_generators, by simp⟩
  haveI hΓ : Group.FG Γ := Subgroup.fg_of_index_ne_zero _
  obtain ⟨_, s, _, hs⟩ := Group.fg_iff'.mp hΓ
  let e : (Additive Γ →+ K) →ₗ[K] (s → K) :=
    { toFun := fun φ i => φ (Additive.ofMul (i : Γ))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine Module.Finite.of_injective e ?_
  intro φ ψ h
  have key : ∀ γ : Γ, φ (Additive.ofMul γ) = ψ (Additive.ofMul γ) := by
    intro γ
    have hγ : γ ∈ Subgroup.closure (s : Set Γ) := by rw [hs]; exact Subgroup.mem_top γ
    induction hγ using Subgroup.closure_induction with
    | mem x hx => exact congrFun h ⟨x, hx⟩
    | one => rw [ofMul_one, map_zero, map_zero]
    | mul x y _ _ hx hy => rw [ofMul_mul, map_add, map_add, hx, hy]
    | inv x _ hx => rw [ofMul_inv, map_neg, map_neg, hx]
  exact AddMonoidHom.ext fun x => key (Additive.toMul x)

theorem main (hneg : (-1 : SL(2, ℤ)) ∈ Γ) :
    Module.finrank K (parabolicHoms K Γ K) + Nat.card (Cu Γ)
      ≤ Module.finrank K (Additive Γ →+ K) + 1 := by
  classical
  haveI : Fintype (Cu Γ) := Fintype.ofFinite _
  haveI := moduleFinite_hom Γ K
  have h1 : Module.finrank K (parabolicHoms K Γ K) ≤ Module.finrank K (LinearMap.ker (ev Γ K)) :=
    Submodule.finrank_mono (parabolicHoms_le_ker Γ K)
  have h2 : Module.finrank K (LinearMap.ker (sumL Γ K))
      ≤ Module.finrank K (LinearMap.range (ev Γ K)) :=
    Submodule.finrank_mono (ker_sumL_le_range Γ K hneg)
  have h3 := finrank_ker_sumL_add_one Γ K
  have h4 := LinearMap.finrank_range_add_finrank_ker (ev Γ K)
  rw [Nat.card_eq_fintype_card]
  omega


theorem finrank_parabolicHoms_add_natCard_le_finrank_addMonoidHom_add_one (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex]
    (hneg : (-1 : Matrix.SpecialLinearGroup (Fin 2) ℤ) ∈ Γ) (K : Type) [Field K] :
    Module.finrank K (ModularCurve.Period.parabolicHoms K Γ K)
      + Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers ModularGroup.T)
          (Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ Γ))
      ≤ Module.finrank K (Additive Γ →+ K) + 1 :=
  BassSerreCuspDim.main Γ K hneg

end IntervalsTuran.OriginalProof.Section2.BassSerreCuspDim

end
