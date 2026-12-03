/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Source Theorems/Thm_AlgebraicCurve_CurveModel_infinite_place.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_CurveModel
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_DivisorClassGroup
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_AlgebraicCurve_CurveModel_infinite_place

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases


set_option autoImplicit false

universe u v

open AlgebraicGeometry open AlgebraicCurve hiding IsCurveOver isCurveOver_of_isIntegral_of_smoothOfRelativeDimension_one

theorem AlgebraicCurve.CurveModel.infinite_place
    {K : Type u} [Field K] [IsAlgClosed K] {F : Type v} [Field F] [Algebra K F]
    (M : CurveModel K F) : Infinite (Place K F) := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicCurve_CurveModel_infinite_place.solution
