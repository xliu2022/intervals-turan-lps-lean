/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.IntegralJFunction
public import IntervalsTuran.OriginalProof.Section2.PlaceOfOrderMap
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDivisors
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-! # A genuine rational cusp place of the q-expansion field

The actual Laurent order restricts to a nontrivial discrete order because
the integral j-series has order -1. The resulting normalized place has residue
field exactly the constants: subtracting the constant coefficient gives a
positive-order element. Thus its native closed-point degree is one over every
field, including Fp.
-/

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open HahnSeries
open scoped MatrixGroups
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.QExpansionCuspPlace

variable (K : Type*) [Field K] (Γ : Subgroup SL(2, ℤ))

def jElement : qExpFunctionFieldC K Γ :=
  ⟨jqModC K, intFormRatiosC_subset K Γ (jqModC_mem_intFormRatiosC K Γ)⟩

theorem jElement_ne_zero : jElement K Γ ≠ 0 := fun h =>
  jqModC_ne_zero K (congrArg Subtype.val h)

def orderMap (x : qExpFunctionFieldC K Γ) : WithTop ℤ :=
  (x : LaurentSeries K).orderTop

theorem orderMap_eq_top_iff (x : qExpFunctionFieldC K Γ) :
    orderMap K Γ x = ⊤ ↔ x = 0 := by
  simp only [orderMap, HahnSeries.orderTop_eq_top, ZeroMemClass.coe_eq_zero]

theorem orderMap_mul (x y : qExpFunctionFieldC K Γ) :
    orderMap K Γ (x * y) = orderMap K Γ x + orderMap K Γ y :=
  HahnSeries.orderTop_mul _ _

theorem orderMap_add (x y : qExpFunctionFieldC K Γ) :
    min (orderMap K Γ x) (orderMap K Γ y) ≤ orderMap K Γ (x + y) :=
  HahnSeries.min_orderTop_le_orderTop_add

theorem orderMap_algebraMap (c : K) (hc : c ≠ 0) :
    orderMap K Γ (algebraMap K (qExpFunctionFieldC K Γ) c) = 0 := by
  change (algebraMap K (LaurentSeries K) c).orderTop = 0
  rw [algebraMap_laurentSeries_eq_single, HahnSeries.orderTop_single hc]
  rfl

theorem orderMap_one : orderMap K Γ 1 = 0 := HahnSeries.orderTop_one

theorem orderMap_jElement : orderMap K Γ (jElement K Γ) = -1 := by
  change (jqModC K).orderTop = -1
  rw [← HahnSeries.order_eq_orderTop_of_ne_zero (jqModC_ne_zero K), order_jqModC]
  rfl

theorem orderMap_jElement_inv : orderMap K Γ (jElement K Γ)⁻¹ = 1 := by
  have hj0 := jElement_ne_zero K Γ
  have hn : orderMap K Γ (jElement K Γ)⁻¹ ≠ ⊤ :=
    (orderMap_eq_top_iff K Γ _).not.mpr (inv_ne_zero hj0)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hn
  have hh := orderMap_mul K Γ (jElement K Γ) (jElement K Γ)⁻¹
  rw [mul_inv_cancel₀ hj0, orderMap_one, orderMap_jElement, ← hn] at hh
  have heq : (0 : ℤ) = -1 + n := by
    change ((0 : ℤ) : WithTop ℤ) = ((-1 + n : ℤ) : WithTop ℤ) at hh
    exact WithTop.coe_injective hh
  have hn1 : n = 1 := by omega
  simpa [hn1] using hn.symm

theorem exists_cuspPlace :
    ∃ (P : Place K (qExpFunctionFieldC K Γ)) (e : ℕ), 0 < e ∧
      (∀ x, x ∈ P.toValuationSubring ↔ 0 ≤ orderMap K Γ x) ∧
      ∀ x, x ≠ 0 → orderMap K Γ x = (((e : ℤ) * P.ord x : ℤ) : WithTop ℤ) :=
  Place.exists_of_orderMap (orderMap K Γ) (orderMap_eq_top_iff K Γ)
    (orderMap_mul K Γ) (orderMap_add K Γ) (orderMap_algebraMap K Γ)
    ⟨(jElement K Γ)⁻¹, by rw [orderMap_jElement_inv]; norm_num,
      by rw [orderMap_jElement_inv]; exact WithTop.coe_ne_top⟩

def cuspPlace : Place K (qExpFunctionFieldC K Γ) := (exists_cuspPlace K Γ).choose

def cuspScale : ℕ := (exists_cuspPlace K Γ).choose_spec.choose

theorem cuspScale_pos : 0 < cuspScale K Γ :=
  (exists_cuspPlace K Γ).choose_spec.choose_spec.1

theorem mem_cuspPlace_iff (x : qExpFunctionFieldC K Γ) :
    x ∈ (cuspPlace K Γ).toValuationSubring ↔ 0 ≤ orderMap K Γ x :=
  (exists_cuspPlace K Γ).choose_spec.choose_spec.2.1 x

theorem orderMap_eq_scale_mul_ord (x : qExpFunctionFieldC K Γ) (hx : x ≠ 0) :
    orderMap K Γ x = (((cuspScale K Γ : ℤ) * (cuspPlace K Γ).ord x : ℤ) : WithTop ℤ) :=
  (exists_cuspPlace K Γ).choose_spec.choose_spec.2.2 x hx

theorem cuspScale_eq_one : cuspScale K Γ = 1 := by
  have h := orderMap_eq_scale_mul_ord K Γ (jElement K Γ) (jElement_ne_zero K Γ)
  rw [orderMap_jElement] at h
  have heq : (-1 : ℤ) = (cuspScale K Γ : ℤ) * (cuspPlace K Γ).ord (jElement K Γ) := by
    change ((-1 : ℤ) : WithTop ℤ) = _ at h
    exact WithTop.coe_injective h
  have hepos : (0 : ℤ) < cuspScale K Γ := by exact_mod_cast cuspScale_pos K Γ
  have hneg : (cuspPlace K Γ).ord (jElement K Γ) ≤ -1 := by
    by_contra hn
    have hn0 : 0 ≤ (cuspPlace K Γ).ord (jElement K Γ) := by omega
    have := mul_nonneg hepos.le hn0
    omega
  have : (cuspScale K Γ : ℤ) = 1 := by nlinarith
  exact_mod_cast this

theorem orderMap_eq_ord (x : qExpFunctionFieldC K Γ) (hx : x ≠ 0) :
    orderMap K Γ x = ((cuspPlace K Γ).ord x : WithTop ℤ) := by
  rw [orderMap_eq_scale_mul_ord K Γ x hx, cuspScale_eq_one]
  simp

theorem residue_algebraMap_surjective :
    Function.Surjective (algebraMap K (cuspPlace K Γ).ResidueField) := by
  intro z
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  let c : K := ((a : qExpFunctionFieldC K Γ) : LaurentSeries K).coeff 0
  let b : (cuspPlace K Γ).toValuationSubring :=
    a - algebraMap K (cuspPlace K Γ).toValuationSubring c
  have ha : 0 ≤ ((a : qExpFunctionFieldC K Γ) : LaurentSeries K).orderTop :=
    (mem_cuspPlace_iff K Γ _).mp a.2
  have horder : (1 : WithTop ℤ) ≤ orderMap K Γ (b : qExpFunctionFieldC K Γ) := by
    rw [orderMap, HahnSeries.le_orderTop_iff_forall]
    intro n hn
    have hn0 : n ≤ 0 := by
      have : n < (1 : ℤ) := by exact_mod_cast hn
      omega
    change (((a : qExpFunctionFieldC K Γ) : LaurentSeries K) -
      algebraMap K (LaurentSeries K) c).coeff n = 0
    rw [HahnSeries.coeff_sub, algebraMap_laurentSeries_eq_single]
    rcases lt_or_eq_of_le hn0 with hnneg | rfl
    · have hn' : (n : WithTop ℤ) < 0 := by exact_mod_cast hnneg
      rw [HahnSeries.coeff_eq_zero_of_lt_orderTop (hn'.trans_le ha),
        HahnSeries.coeff_single_of_ne (ne_of_lt hnneg), sub_self]
    · rw [HahnSeries.coeff_single_same]
      exact sub_self _
  have hbmax : b ∈ IsLocalRing.maximalIdeal (cuspPlace K Γ).toValuationSubring := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    have hb0 : (b : qExpFunctionFieldC K Γ) ≠ 0 := fun h =>
      hu.ne_zero (Subtype.ext h)
    have hord : (cuspPlace K Γ).ord (b : qExpFunctionFieldC K Γ) = 0 := by
      have h := (cuspPlace K Γ).ord_coe_unit hu.unit
      rwa [IsUnit.unit_spec] at h
    rw [orderMap_eq_ord K Γ _ hb0, hord] at horder
    exact (not_le_of_gt (show (0 : WithTop ℤ) < 1 from
      WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 1))) horder
  have hbzero : IsLocalRing.residue _ b = 0 :=
    (IsLocalRing.residue_eq_zero_iff b).mpr hbmax
  refine ⟨c, ?_⟩
  change IsLocalRing.residue _ (algebraMap K (cuspPlace K Γ).toValuationSubring c) =
    IsLocalRing.residue _ a
  exact (sub_eq_zero.mp (by simpa only [b, map_sub] using hbzero)).symm

theorem cuspPlace_deg : (cuspPlace K Γ).deg = 1 :=
  Module.finrank_of_bijective_algebraMap
    ⟨(algebraMap K (cuspPlace K Γ).ResidueField).injective,
      residue_algebraMap_surjective K Γ⟩

theorem exists_divisor_degree_eq_one :
    ∃ D : Divisor K (qExpFunctionFieldC K Γ), Divisor.degree D = 1 := by
  refine ⟨Finsupp.single (cuspPlace K Γ) 1, ?_⟩
  rw [Divisor.degree_single, cuspPlace_deg]
  norm_num

end ModularCurve.QExpansionCuspPlace
