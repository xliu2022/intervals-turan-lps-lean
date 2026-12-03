/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionOrdinaryJFibers
public import IntervalsTuran.OriginalProof.Section2.JacobianPicardConorm

/-! # Ordinary j fibres over algebraic constants

The actual order-preserving constant-field lift sends each algebraic place to
the complex model. The proved complex analytic order bound therefore descends
to the original arithmetic q-expansion field.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000

namespace ModularCurve
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open JacobianBaseChange
local notation "Qb" => AlgebraicClosure ℚ

local instance algebra_original_bar (M : ℕ) (H : Subgroup (ZMod M)ˣ) :
    Algebra Qb (xHFunctionFieldBar M H) :=
  (xHFunctionFieldBar M H).toSubalgebra.algebra

local instance algebra_complex_baseChange (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra ℂ (laurentBaseChange ℂ F₀) :=
  (laurentBaseChange ℂ F₀).toSubalgebra.algebra

theorem ord_sub_algebraMap_le_one_xHFunctionFieldBar
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (y : xHFunctionFieldBar M H) (hy : (y : LaurentSeries Qb) = jqModC Qb)
    (a : Qb) (ha₀ : a ≠ 0) (ha₁₇₂₈ : a ≠ 1728)
    (P : Place Qb (xHFunctionFieldBar M H)) :
    P.ord (y - algebraMap Qb (xHFunctionFieldBar M H) a) ≤ 1 := by
  have hyC : (phi (xHFunctionField M H) y : LaurentSeries ℂ) = jqModC ℂ := by
    rw [coe_phi, hy, coeffMap_jqModC]
  have haC₀ : sigmaR a ≠ 0 := (map_ne_zero_iff sigmaR sigmaR.injective).2 ha₀
  have haC₁₇₂₈ : sigmaR a ≠ 1728 := by
    intro h
    apply ha₁₇₂₈
    apply sigmaR.injective
    simpa only [map_ofNat] using h
  rw [← ord_liftPlace (xHFunctionField M H) P, map_sub, phi_algebraMap]
  exact ord_sub_algebraMap_le_one_laurentBaseChange_qExpFunctionFieldC_of_finiteIndex
    (CohCarrier.GammaH M H) (translation_mem_GammaH M H)
    (phi (xHFunctionField M H) y) hyC (sigmaR a) haC₀ haC₁₇₂₈
    (liftPlace (xHFunctionField M H) P)

end ModularCurve
