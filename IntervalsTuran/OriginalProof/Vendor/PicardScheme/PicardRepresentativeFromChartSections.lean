/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.PicardRepresentativeFromOpenCharts
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_finiteMapData
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_exists_openCharts_relSubPicPresheaf_algEquivZeroCut_of_finiteMapData_of_isReduced

@[expose] public section
universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

namespace AlgebraicGeometry.RelPicard

/-- Glue the covering open charts supplied by the marked curve sections to
obtain a relative Picard representative. -/
theorem exists_representsRelSubPic_algEquivZeroCut_of_chartSections
    (R : Type u) [CommRing R] [IsNoetherianRing R] [_root_.IsReduced R] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (h𝔉 : ∀ m₀ : ℕ, ∃ 𝔉 : SmoothProperCurve.FiniteMapData c ε, m₀ ≤ 𝔉.m)
    (n g r : ℕ) (hgr : 2 * g < r)
    (γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c)
    (hγ : HasChartSections c γ) :
    ∃ D : RelativePic0Designation R c, Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) := by
  obtain ⟨X, f, hf, hsurj⟩ :=
    exists_openCharts_relSubPicPresheaf_algEquivZeroCut_of_finiteMapData_of_isReduced R c ε h𝔉 n g r hgr γ hγ
  let _ := hsurj
  have hG := isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_finiteMapData R c ε h𝔉
  exact exists_representsRelSubPic_of_covering_openCharts hG f hf

end AlgebraicGeometry.RelPicard
