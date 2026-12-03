/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isIso_pullbackModuleComparison.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_IdealSheafModuleMaps
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_RelCartier
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_pullbackModuleComparison_locallySurjective
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_isIso_of_locallySurjective
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isInvertible_module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

namespace P2MW.S_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isIso_pullbackModuleComparison

set_option autoImplicit false

universe u

open CategoryTheory AlgebraicGeometry

theorem solution {X X' : Scheme.{u}} (f : X' ⟶ X) {I : X.IdealSheafData} (hI : I.IsInvertible)
    (hI' : (I.comap f).IsInvertible) : IsIso (I.pullbackModuleComparison f) :=
  Scheme.Modules.IsInvertible.isIso_of_locallySurjective
    (Scheme.Modules.IsInvertible.pullback f hI.isInvertible_module) hI'.isInvertible_module
    (I.pullbackModuleComparison f)
    (Scheme.IdealSheafData.pullbackModuleComparison_locallySurjective f I)
