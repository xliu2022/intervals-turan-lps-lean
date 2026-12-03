/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: Theorems/Thm_AlgebraicGeometry_not_isAffine_of_isProper_of_smoothOfRelativeDimension_one.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_AlgebraicGeometry_not_isAffine_of_isProper_of_smoothOfRelativeDimension_one

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000


open CategoryTheory AlgebraicGeometry

universe u
theorem AlgebraicGeometry.not_isAffine_of_isProper_of_smoothOfRelativeDimension_one {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
    [IsIntegral X] [IsProper f] [SmoothOfRelativeDimension 1 f] : ¬ IsAffine X := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_not_isAffine_of_isProper_of_smoothOfRelativeDimension_one.solution
