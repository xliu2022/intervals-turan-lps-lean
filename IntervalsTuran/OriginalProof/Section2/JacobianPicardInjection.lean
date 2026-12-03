/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/jacobian-work/source/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.JacobianPicardConorm
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldPrincipalDescent

/-! # Injecting the original Jacobian into its complex base-change Picard group

Principal divisors genuinely descend through the proved extension of constants.
The conorm on the original q-expansion divisor classes is therefore injective.
The final nonzero-level interface has no finite-generation, curve-structure,
place-lifting, or principal-descent premise: those have all been supplied.

This target is `Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H))`. It is not
identified here with `JHC M H ℂ`, or with the period quotient. No torsion
surjectivity or geometric Hecke compatibility is asserted in this module.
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

theorem iota_injective : Function.Injective (iota F₀) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [iota_mk, mk_eq_zero_iff, coe_conormDegZero] at hx
  rw [mk_eq_zero_iff]
  exact Divisor.isPrincipal_of_constantFieldExtension Qb (FQ F₀) ℂ (FC F₀) (hfgQ F₀) (hfgC F₀)
    (adjoin_range_algebraMap F₀) D (conorm F₀ D)
    (fun v' v h => by rw [liftPlace_unique F₀ h, conorm_apply_liftPlace])
    (fun v' h => conorm_apply_of_forall_ne F₀ _ (forall_ne_liftPlace_of_comap_ne F₀ h)) hx


/-- The comparison reflects actual principality of a divisor. -/
theorem isPrincipal_conorm_iff (D : Divisor Qb (FQ F₀)) :
    (conorm F₀ D).IsPrincipal ↔ D.IsPrincipal := by
  refine ⟨fun hD => ?_, isPrincipal_conorm F₀⟩
  exact Divisor.isPrincipal_of_constantFieldExtension Qb (FQ F₀) ℂ (FC F₀)
    (hfgQ F₀) (hfgC F₀) (adjoin_range_algebraMap F₀) D (conorm F₀ D)
    (fun v' v h => by rw [liftPlace_unique F₀ h, conorm_apply_liftPlace])
    (fun v' h => conorm_apply_of_forall_ne F₀ _ (forall_ne_liftPlace_of_comap_ne F₀ h)) hD

end General

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The actual map from the original arithmetic Jacobian to its complex
constant-extension divisor class group. -/
def toComplexPic0 :
    JH M H →+ Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H)) :=
  iota (xHFunctionField M H)

/-- All hypotheses besides a nonzero level have been discharged for this model. -/
theorem toComplexPic0_injective : Function.Injective (toComplexPic0 M H) :=
  iota_injective (xHFunctionField M H)

/-- The concrete representative formula uses the genuine, order-preserving
place lift constructed for this same function field. -/
theorem toComplexPic0_mk
    (D : Divisor.degZero (K := Qb) (F := xHFunctionFieldBar M H)) :
    toComplexPic0 M H (Pic0.mk D) =
      Pic0.mk (conormDegZero (xHFunctionField M H) D) :=
  iota_mk (xHFunctionField M H) D

/-- Equality after complex extension is exactly a principal difference over
algebraic constants. -/
theorem toComplexPic0_mk_eq_iff
    (D E : Divisor.degZero (K := Qb) (F := xHFunctionFieldBar M H)) :
    toComplexPic0 M H (Pic0.mk D) = toComplexPic0 M H (Pic0.mk E) ↔
      ((D : Divisor Qb (xHFunctionFieldBar M H)) - E).IsPrincipal := by
  rw [(toComplexPic0_injective M H).eq_iff, Pic0.mk_eq_mk_iff]

end ModularCurve.JacobianBaseChange
