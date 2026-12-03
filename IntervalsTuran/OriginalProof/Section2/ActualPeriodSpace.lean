/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The actual real-period map and its injectivity adapt the corresponding section of
S_ModularCurve_finrank_parabolicHoms_le_two_mul_finrank_cuspForm_of_le_of_normal
in TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. See the TianyiPeriods notices.
The finite-dimensionality deduction uses the actual parabolic-character basis.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriods.RealNondegeneracy
public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriods.ParabolicPeriods
public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriods.ParabolicBasis
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Finiteness.Basic

/-!
# Finite dimensionality from the actual real-period map

For every finite-index subgroup of SL₂(ℤ), the actual weight-two cusp space
injects into the real-valued parabolic characters. Their constructed integral
basis supplies real finite dimensionality, hence finite dimensionality of the
actual cusp space over both ℝ and ℂ. No finite-dimensionality or dimension bound
is supplied as a hypothesis.

The resulting dimension inequality points from the cusp space to the parabolic
characters. The opposite inequality, or real-period surjectivity, is a separate
mathematical input.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.ActualPeriodSpace

open scoped MatrixGroups

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

def rePeriod (f : CuspForm Γ 2) : Additive Γ →+ ℝ :=
  Complex.reLm.toAddMonoidHom.comp (ModularCurve.periodMapOf Γ f)

theorem rePeriod_apply (f : CuspForm Γ 2) (γ : Γ) :
    rePeriod Γ f (Additive.ofMul γ) = (ModularCurve.periodOf Γ γ f).re := by
  simp only [rePeriod, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    Complex.reLm_coe]
  rw [ModularCurve.periodMapOf_apply_eq_periodOf]

theorem rePeriod_apply' (f : CuspForm Γ 2) (a : Additive Γ) :
    rePeriod Γ f a = (ModularCurve.periodOf Γ (Additive.toMul a) f).re :=
  rePeriod_apply Γ f (Additive.toMul a)

omit [Γ.FiniteIndex] in
theorem rePeriod_isParabolicHom (f : CuspForm Γ 2) :
    ModularCurve.Period.IsParabolicHom Γ (rePeriod Γ f) := by
  intro γ hγ
  have h := ModularCurve.periodMapOf_mem_parabolicHoms Γ f
  have h0 : ModularCurve.periodMapOf Γ f (Additive.ofMul γ) = 0 := h γ hγ
  simp only [rePeriod, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
    Complex.reLm_coe, h0, Complex.zero_re]

theorem rePeriod_add (f g : CuspForm Γ 2) : rePeriod Γ (f + g) = rePeriod Γ f + rePeriod Γ g := by
  refine AddMonoidHom.ext fun a => ?_
  rw [AddMonoidHom.add_apply, rePeriod_apply', rePeriod_apply', rePeriod_apply', map_add,
    Complex.add_re]

theorem rePeriod_smul (c : ℝ) (f : CuspForm Γ 2) : rePeriod Γ (c • f) = c • rePeriod Γ f := by
  refine AddMonoidHom.ext fun a => ?_
  have hc : (c • f : CuspForm Γ 2) = (c : ℂ) • f := rfl
  rw [AddMonoidHom.smul_apply, rePeriod_apply', rePeriod_apply', hc, map_smul, smul_eq_mul,
    Complex.re_ofReal_mul, smul_eq_mul]

def realPeriodMap : CuspForm Γ 2 →ₗ[ℝ] ModularCurve.Period.parabolicHoms ℝ Γ ℝ where
  toFun f := ⟨rePeriod Γ f, rePeriod_isParabolicHom Γ f⟩
  map_add' f g := by
    apply Subtype.ext
    simp only [Submodule.coe_add, rePeriod_add]
  map_smul' c f := by
    apply Subtype.ext
    simp only [RingHom.id_apply, Submodule.coe_smul, rePeriod_smul]

theorem realPeriodMap_apply (f : CuspForm Γ 2) (γ : Γ) :
    (realPeriodMap Γ f : Additive Γ →+ ℝ) (Additive.ofMul γ) = (ModularCurve.periodOf Γ γ f).re :=
  rePeriod_apply Γ f γ

theorem realPeriodMap_injective : Function.Injective (realPeriodMap Γ) := by
  intro f g hfg
  rw [← sub_eq_zero]
  apply ModularCurve.eq_zero_of_forall_re_periodOf_eq_zero Γ (f - g)
  intro γ
  have h := congrArg (fun φ : ModularCurve.Period.parabolicHoms ℝ Γ ℝ =>
    (φ : Additive Γ →+ ℝ) (Additive.ofMul γ)) hfg
  simp only [realPeriodMap_apply] at h
  rw [map_sub, Complex.sub_re, h, sub_self]

theorem finite_and_finrank_parabolicHoms_real_eq :
    Module.Finite ℝ (ModularCurve.Period.parabolicHoms ℝ Γ ℝ) ∧
      Module.finrank ℝ (ModularCurve.Period.parabolicHoms ℝ Γ ℝ) =
        Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) := by
  obtain ⟨n, b, hb⟩ := ModularCurve.Period.exists_basis_parabolicHoms_of_isAddTorsionFree Γ
  obtain ⟨bR, -⟩ := hb ℝ
  refine ⟨Module.Finite.of_basis bR, ?_⟩
  rw [Module.finrank_eq_card_basis bR, Module.finrank_eq_card_basis b]


/-- The real parabolic-character space is finite dimensional, from its constructed
integer basis and actual compatible basis over ℝ. -/
theorem parabolicFiniteDimensional :
    FiniteDimensional ℝ (ModularCurve.Period.parabolicHoms ℝ Γ ℝ) :=
  (finite_and_finrank_parabolicHoms_real_eq Γ).1

/-- The actual compatible bases identify the real and integer ranks. -/
theorem finrank_parabolic_real_eq_int :
    Module.finrank ℝ (ModularCurve.Period.parabolicHoms ℝ Γ ℝ) =
      Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) :=
  (finite_and_finrank_parabolicHoms_real_eq Γ).2

/-- Real-period nondegeneracy embeds the actual cusp space into a finite-dimensional
space; finite dimensionality of the cusp space is therefore a conclusion. -/
theorem cuspRealFiniteDimensional : FiniteDimensional ℝ (CuspForm Γ 2) := by
  letI := parabolicFiniteDimensional Γ
  exact Module.Finite.of_injective (realPeriodMap Γ) (realPeriodMap_injective Γ)

/-- The actual cusp space has finite complex dimension for every finite-index Γ. -/
theorem cuspFiniteDimensional : FiniteDimensional ℂ (CuspForm Γ 2) := by
  letI := cuspRealFiniteDimensional Γ
  exact Module.Finite.of_restrictScalars_finite ℝ ℂ (CuspForm Γ 2)

/-- The established injection gives this lower bound on the parabolic rank.
The reverse inequality is not inferred here. -/
theorem two_mul_finrank_cusp_le_parabolic :
    2 * Module.finrank ℂ (CuspForm Γ 2) ≤
      Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) := by
  letI := parabolicFiniteDimensional Γ
  letI := cuspFiniteDimensional Γ
  have h := LinearMap.finrank_le_finrank_of_injective (realPeriodMap_injective Γ)
  rw [finrank_real_of_complex, finrank_parabolic_real_eq_int] at h
  exact h

end IntervalsTuran.OriginalProof.Section2.ActualPeriodSpace
