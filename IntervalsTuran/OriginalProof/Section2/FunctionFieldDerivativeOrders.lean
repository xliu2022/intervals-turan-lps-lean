/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Authored integration of the original place, native differential coefficients,
the checked integral coefficient theorem and Mathlib's derivation calculus.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldIntegralDifferentials
public import IntervalsTuran.OriginalProof.Section2.PlaceDifferentialCalculus

/-! # Orders of derivatives in the actual Fricke function field

Differentiating a nonzero function loses at most one order, provided its native
differential is nonzero. This proviso is essential for the original totalized
integer-valued order, which assigns order zero to the zero differential.
At every nonzero function order, characteristic zero makes the leading
derivative coefficient a unit, and the derivative order is exactly one less.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldDerivativeOrders

open AlgebraicCurve LevelNFunctionField FunctionFieldIntegralDifferentials KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates

variable (N : ℕ) [NeZero N]

theorem localDerivation_mul_uniformizer_zpow (P : Place ℂ (FunctionField N))
    (u : FunctionField N) (n : ℤ) :
    P.localDerivation (u * P.uniformizer ^ n) =
      P.uniformizer ^ (n - 1) *
        ((n : FunctionField N) * u + P.uniformizer * P.localDerivation u) := by
  have hz : P.uniformizer ^ n = P.uniformizer ^ (n - 1) * P.uniformizer := by
    calc
      P.uniformizer ^ n = P.uniformizer ^ ((n - 1) + 1) := by congr 1; omega
      _ = _ := by rw [zpow_add₀ P.uniformizer_ne_zero, zpow_one]
  rw [P.localDerivation.leibniz, P.localDerivation.leibniz_zpow,
    P.localDerivation_uniformizer]
  simp only [smul_eq_mul, zsmul_eq_mul, mul_one]
  rw [hz]
  ring

theorem ord_sub_one_le_ordDifferential_D (P : Place ℂ (FunctionField N))
    {f : FunctionField N} (hf : f ≠ 0) (hDf : D ℂ (FunctionField N) f ≠ 0) :
    P.ord f - 1 ≤ P.ordDifferential (D ℂ (FunctionField N) f) := by
  classical
  let π : P.toValuationSubring :=
    (IsDiscreteValuationRing.exists_irreducible P.toValuationSubring).choose
  have hπ : Irreducible π :=
    (IsDiscreteValuationRing.exists_irreducible P.toValuationSubring).choose_spec
  obtain ⟨u, hu⟩ := P.exists_unit_mul_zpow hf hπ
  change f = ((u : P.toValuationSubring) : FunctionField N) *
    P.uniformizer ^ P.ord f at hu
  let a : FunctionField N := ((u : P.toValuationSubring) : FunctionField N)
  let b : FunctionField N := (P.ord f : FunctionField N) * a +
    P.uniformizer * P.localDerivation a
  have hb : b ∈ P.toValuationSubring := by
    apply P.toValuationSubring.toSubring.add_mem
    · exact P.toValuationSubring.toSubring.mul_mem
        (intCast_mem P.toValuationSubring.toSubring (P.ord f))
        (u : P.toValuationSubring).property
    · exact P.toValuationSubring.toSubring.mul_mem π.property
        (differentialCoeff_D_mem N P (u : P.toValuationSubring).property)
  have hδ : P.localDerivation f = P.uniformizer ^ (P.ord f - 1) * b := by
    calc
      P.localDerivation f = P.localDerivation (a * P.uniformizer ^ P.ord f) :=
        congrArg P.localDerivation hu
      _ = _ := localDerivation_mul_uniformizer_zpow N P a (P.ord f)
  have hb0 : b ≠ 0 := by
    intro h
    apply hDf
    apply (P.localDerivation_eq_zero_iff f).mp
    rw [hδ, h, mul_zero]
  change P.ord f - 1 ≤ P.ord (P.localDerivation f)
  rw [hδ, P.ord_mul (zpow_ne_zero _ P.uniformizer_ne_zero) hb0,
    P.ord_zpow, P.ord_uniformizer, mul_one]
  exact le_add_of_nonneg_right (P.ord_nonneg_of_mem hb)

theorem ordDifferential_D_eq_sub_one_of_ord_ne_zero (P : Place ℂ (FunctionField N))
    {f : FunctionField N} (hf : P.ord f ≠ 0) :
    P.ordDifferential (D ℂ (FunctionField N) f) = P.ord f - 1 := by
  classical
  have hf0 : f ≠ 0 := by
    intro h
    exact hf (by rw [h, P.ord_zero])
  let π : P.toValuationSubring :=
    (IsDiscreteValuationRing.exists_irreducible P.toValuationSubring).choose
  have hπ : Irreducible π :=
    (IsDiscreteValuationRing.exists_irreducible P.toValuationSubring).choose_spec
  obtain ⟨u, hu⟩ := P.exists_unit_mul_zpow hf0 hπ
  change f = ((u : P.toValuationSubring) : FunctionField N) *
    P.uniformizer ^ P.ord f at hu
  let a : FunctionField N := ((u : P.toValuationSubring) : FunctionField N)
  let d : P.toValuationSubring :=
    ⟨P.localDerivation a, differentialCoeff_D_mem N P (u : P.toValuationSubring).property⟩
  let b : P.toValuationSubring :=
    (P.ord f : P.toValuationSubring) * (u : P.toValuationSubring) + π * d
  have hn : (P.ord f : ℂ) ≠ 0 := by exact_mod_cast hf
  have hnU : IsUnit (P.ord f : P.toValuationSubring) := by
    simpa only [map_intCast] using P.isUnit_algebraMap hn
  have hbU : IsUnit b := by
    have hc : IsUnit (b + -(π * d)) := by
      simpa [b] using hnU.mul u.isUnit
    refine (IsLocalRing.isUnit_or_isUnit_of_isUnit_add hc).resolve_right ?_
    intro h
    exact hπ.not_isUnit (isUnit_of_mul_isUnit_left ((IsUnit.neg_iff _).mp h))
  obtain ⟨w, hw⟩ := hbU
  have hb0 : (b : FunctionField N) ≠ 0 := by
    rw [← hw]
    simp [ne_eq, ZeroMemClass.coe_eq_zero]
  have hbOrd : P.ord (b : FunctionField N) = 0 := by
    rw [← hw]
    exact P.ord_coe_unit w
  have hδ : P.localDerivation f =
      P.uniformizer ^ (P.ord f - 1) * (b : FunctionField N) := by
    calc
      P.localDerivation f = P.localDerivation (a * P.uniformizer ^ P.ord f) :=
        congrArg P.localDerivation hu
      _ = _ := localDerivation_mul_uniformizer_zpow N P a (P.ord f)
  change P.ord (P.localDerivation f) = P.ord f - 1
  rw [hδ, P.ord_mul (zpow_ne_zero _ P.uniformizer_ne_zero) hb0,
    P.ord_zpow, P.ord_uniformizer, mul_one, hbOrd, add_zero]

end IntervalsTuran.OriginalProof.Section2.FunctionFieldDerivativeOrders
