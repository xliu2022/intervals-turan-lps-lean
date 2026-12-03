/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.JacobianPicardInjection
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldTorsionDescent
public import Mathlib.GroupTheory.OrderOfElement

/-! # All finite-order complex classes descend to the original Jacobian

The already constructed constant-extension injection contains every finite-order
class of the complex Picard group. Its restrictions to each nonzero torsion
layer are actual additive equivalences. The fields and divisor classes are
exactly those in `JacobianPicardInjection`; no comparison with an analytic
period quotient or with a different complex function field is asserted.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ModularCurve.JacobianBaseChange
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

local notation "Qb" => AlgebraicClosure ℚ
local notation "FQ" F₀:max => laurentBaseChange Qb F₀
local notation "FC" F₀:max => laurentBaseChange ℂ F₀

section General

variable (F₀ : IntermediateField ℚ (LaurentSeries ℚ))
variable [Fact (HFG Qb F₀)] [Fact (HFG ℂ F₀)]

attribute [local instance] algQbC algF algQbFC isScalarTower_Qb_C_FC isScalarTower_Qb_FQ_FC
  isCurveOverQ isCurveOverC

/-- Genuine descent on each nonzero torsion layer of the same complex Picard group. -/
theorem iota_torsion_surjective (n : ℕ) (hn : n ≠ 0)
    (y : Pic0 ℂ (FC F₀)) (hy : (n : ℤ) • y = 0) :
    ∃ x : Pic0 Qb (FQ F₀), (n : ℤ) • x = 0 ∧ iota F₀ x = y := by
  obtain ⟨D', rfl⟩ := Pic0.mk_surjective y
  have hprincipal : ((n : ℤ) • (D' : Divisor ℂ (FC F₀))).IsPrincipal := by
    apply (Pic0.mk_eq_zero_iff ((n : ℤ) • D')).mp
    change Pic0.mkHom ((n : ℤ) • D') = 0
    rw [map_zsmul]
    exact hy
  obtain ⟨g', hg'0, hg'⟩ := hprincipal
  obtain ⟨D, h', hh'0, hDn, hover, hoff⟩ :=
    Divisor.exists_torsion_descent_of_constantFieldExtension Qb (FQ F₀) ℂ (FC F₀)
      (hfgQ F₀) (hfgC F₀) (adjoin_range_algebraMap F₀) n hn D'
      ⟨g', hg'0, fun v => by simpa only [Finsupp.smul_apply, smul_eq_mul] using hg' v⟩
  have hDprincipal : ((n : ℤ) • D).IsPrincipal := by
    obtain ⟨g, hg0, hg⟩ := hDn
    exact ⟨g, hg0, fun v => by simpa only [Finsupp.smul_apply, smul_eq_mul] using hg v⟩
  have hDdeg : Divisor.degree D = 0 := by
    have hz := Divisor.mem_degZero.mp (Divisor.principal_le_degZero hDprincipal)
    rw [map_zsmul, smul_eq_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left (Int.natCast_ne_zero.mpr hn)
  let d : Divisor.degZero (K := Qb) (F := FQ F₀) := ⟨D, hDdeg⟩
  refine ⟨Pic0.mk d, ?_, ?_⟩
  · change (n : ℤ) • Pic0.mkHom d = 0
    rw [← map_zsmul]
    exact (Pic0.mk_eq_zero_iff ((n : ℤ) • d)).mpr hDprincipal
  · rw [iota_mk, Pic0.mk_eq_mk_iff]
    change (conorm F₀ D - (D' : Divisor ℂ (FC F₀))).IsPrincipal
    refine ⟨h'⁻¹, inv_ne_zero hh'0, fun w => ?_⟩
    rw [Finsupp.sub_apply, w.ord_inv]
    by_cases hw : ∃ v, w = liftPlace F₀ v
    · obtain ⟨v, rfl⟩ := hw
      rw [conorm_apply_liftPlace]
      have h := hover v (liftPlace F₀ v) (liftPlace_comap F₀ v)
      linarith
    · push Not at hw
      rw [conorm_apply_of_forall_ne F₀ D hw,
        hoff w (forall_comap_ne_of_ne_liftPlace F₀ hw), zero_sub]

/-- The image of the actual constant-extension map contains all finite-order points. -/
theorem iota_mem_range_of_isOfFinAddOrder (y : Pic0 ℂ (FC F₀))
    (hy : IsOfFinAddOrder y) : y ∈ (iota F₀).range := by
  obtain ⟨n, hn, hny⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hy
  obtain ⟨x, _, hx⟩ := iota_torsion_surjective F₀ n (Nat.ne_of_gt hn) y
    (by simpa only [natCast_zsmul] using hny)
  exact ⟨x, hx⟩

end General

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The original nonzero-level Jacobian supplies every complex torsion point. -/
theorem toComplexPic0_torsion_surjective (n : ℕ) (hn : n ≠ 0)
    (y : Pic0 ℂ (FC (xHFunctionField M H))) (hy : (n : ℤ) • y = 0) :
    ∃ x : JH M H, (n : ℤ) • x = 0 ∧ toComplexPic0 M H x = y :=
  iota_torsion_surjective (xHFunctionField M H) n hn y hy

/-- Finite-order coverage with only the original nonzero-level hypothesis. -/
theorem toComplexPic0_mem_range_of_isOfFinAddOrder
    (y : Pic0 ℂ (FC (xHFunctionField M H))) (hy : IsOfFinAddOrder y) :
    y ∈ (toComplexPic0 M H).range :=
  iota_mem_range_of_isOfFinAddOrder (xHFunctionField M H) y hy

/-- The actual map restricted to the original and complex `n`-torsion subgroups. -/
def toComplexPic0_torsionMap (n : ℕ) :
    Pic0.torsion Qb (xHFunctionFieldBar M H) n →+
      Pic0.torsion ℂ (FC (xHFunctionField M H)) n :=
  ((toComplexPic0 M H).domRestrict _).codRestrict _ fun x => by
    apply Pic0.mem_torsion.mpr
    change (n : ℤ) • toComplexPic0 M H (x : JH M H) = 0
    rw [← map_zsmul, Pic0.mem_torsion.mp x.2, map_zero]

/-- The constant-extension map is an equivalence on each nonzero torsion layer. -/
def toComplexPic0_torsionEquiv (n : ℕ) (hn : n ≠ 0) :
    Pic0.torsion Qb (xHFunctionFieldBar M H) n ≃+
      Pic0.torsion ℂ (FC (xHFunctionField M H)) n :=
  AddEquiv.ofBijective (toComplexPic0_torsionMap M H n) ⟨by
    intro x y h
    apply Subtype.ext
    exact toComplexPic0_injective M H (congrArg Subtype.val h), by
    intro y
    obtain ⟨x, hx, hxy⟩ := toComplexPic0_torsion_surjective M H n hn y
      (Pic0.mem_torsion.mp y.2)
    exact ⟨⟨x, Pic0.mem_torsion.mpr hx⟩, Subtype.ext hxy⟩⟩

/-- The torsion equivalence is exactly the previously constructed map on classes. -/
theorem toComplexPic0_torsionEquiv_apply (n : ℕ) (hn : n ≠ 0)
    (x : Pic0.torsion Qb (xHFunctionFieldBar M H) n) :
    (toComplexPic0_torsionEquiv M H n hn x : Pic0 ℂ (FC (xHFunctionField M H))) =
      toComplexPic0 M H x := rfl

end ModularCurve.JacobianBaseChange
