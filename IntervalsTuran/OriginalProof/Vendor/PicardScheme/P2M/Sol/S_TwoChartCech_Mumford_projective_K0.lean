/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Source P2M/Sol/S_TwoChartCech_Mumford_projective_K0.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_MumfordTruncation
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_TwoChartCech_Mumford_finite_K0
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_TwoChartCech_Mumford_flat_K0
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Module.Projective
public import Mathlib.Algebra.Module.FinitePresentation
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

namespace P2MW.S_TwoChartCech_Mumford_projective_K0

set_option autoImplicit false

noncomputable section

open scoped TensorProduct

universe u v w

open TwoChartCech.Mumford in
theorem solution
    {R : Type u} [CommRing R] [IsNoetherianRing R]
    {C0 : Type v} {C1 : Type w} [AddCommGroup C0] [Module R C0] [AddCommGroup C1] [Module R C1]
    [Module.Flat R C0] [Module.Flat R C1]
    (d : C0 →ₗ[R] C1) [Module.Finite R (LinearMap.ker d)] [Module.Finite R (C1 ⧸ LinearMap.range d)] :
    Module.Projective R (TwoChartCech.Mumford.K0 d) := by
  haveI := TwoChartCech.Mumford.finite_K0 d
  haveI := TwoChartCech.Mumford.flat_K0 d
  haveI : Module.FinitePresentation R (K0 d) := Module.finitePresentation_of_finite R _
  exact Module.Flat.projective_of_finitePresentation

end
