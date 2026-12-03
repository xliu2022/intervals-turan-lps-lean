/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Source P2M/Sol/S_AlgebraicGeometry_RelPicard_isLFPSurj_relPicardPresheaf.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_TwoAffineOpenCover
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_AffineLimit
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelPicardStageHom
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_LFP_exists_fg_nonempty_iso_pullbackAlong
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

namespace P2MW.S_AlgebraicGeometry_RelPicard_isLFPSurj_relPicardPresheaf

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra

theorem solution
    (R : Type u) [CommRing R] {C : Scheme.{u}} (𝒱 : C.TwoAffineOpenCover) (c : C ⟶ Spec (CommRingCat.of R))
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) :
    AffineLimit.IsLFPSurj (relPicardPresheaf c ε) := by
  intro A _ _ x
  induction x using Quotient.inductionOn with
  | h M =>
  obtain ⟨A₀, hA₀, M₀, hiso⟩ := AlgebraicGeometry.RelPicard.LFP.exists_fg_nonempty_iso_pullbackAlong R 𝒱 c ε A M
  exact ⟨A₀, hA₀, Quotient.mk _ M₀, Quotient.sound hiso⟩
