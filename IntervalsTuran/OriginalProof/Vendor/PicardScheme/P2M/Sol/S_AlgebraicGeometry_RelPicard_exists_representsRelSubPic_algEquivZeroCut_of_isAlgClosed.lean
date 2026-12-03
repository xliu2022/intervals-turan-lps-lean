/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Adapted from the closed-field relative Picard existence proof at
9e5f05a13048588eeef806e16f4cb2161801bc8a. The Riemann–Roch construction
of the chart sections is in PicardChartSectionsOverAlgebraicallyClosedField.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.PicardChartSectionsOverAlgebraicallyClosedField
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_SmoothProperCurve_exists_finiteMapData_le_isUnit_of_twoAffineOpenCover

@[expose] public section
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
universe u
namespace P2MW.S_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_isAlgClosed

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [IsIntegral C]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) :
    ∃ D : RelativePic0Designation k c,
      Nonempty (RepresentsRelSubPic c ε (algEquivZeroCut c ε) D) ∧
        Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase := by
  letI : GeometricallyIntegral c := geometricallyIntegral_of_isAlgClosed c
  obtain ⟨U, V, hU, hV, hUV, htop⟩ := AlgebraicCurve.exists_isAffineOpen_sup_eq_top c
    (AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset c)
  let cover : C.TwoAffineOpenCover := ⟨U, V, hU, hV, htop, hUV⟩
  obtain ⟨n, g, r, hgr, γ, hγ⟩ := ChartSectionsOverClosedField.exists_hasChartSections k c
  apply exists_representsRelSubPic_algEquivZeroCut_of_finiteMapData_of_isReduced k c ε _ n g r hgr γ hγ
  intro m
  obtain ⟨𝔉, hm, -⟩ := SmoothProperCurve.exists_finiteMapData_le_isUnit_of_twoAffineOpenCover k c ε cover m
  exact ⟨𝔉, hm⟩

end P2MW.S_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_isAlgClosed
