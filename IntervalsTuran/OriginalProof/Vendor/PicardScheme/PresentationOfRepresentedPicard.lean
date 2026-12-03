/-
A smooth proper connected Picard representation and its two geometric degree
laws give the full Picard presentation needed for the Frobenius count.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.CurvePresentationKernelCounts
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.CurveModelPicardPointEquivalence

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open AlgebraicCurve
namespace IntervalsTuran.OriginalProof.PicardFrobenius
universe u v

theorem presentation_of_represented_picard_with_degree
    (K : Type u) [Field K] [IsAlgClosed K] (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (D : RelativePic0Designation K M.toBase)
    (h : RepresentsRelSubPic M.toBase s (algEquivZeroCut M.toBase s) D)
    (hsm : Smooth D.toBase) (hpr : IsProper D.toBase) (hgc : GeometricallyConnected D.toBase)
    (hdegree : HasDegreeLaws (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h)
      (RepresentsRelSubPic.relativeGroupLaw_isCommutative _)) :
    HasPicardPresentationWithDegree K F M s := by
  obtain ⟨aj, hzero, hfibre, pts, hadd, hpoint⟩ :=
    CurveModel.exists_pic0_points_abelJacobi_of_representsRelSubPic K F M s D h
  exact ⟨D, h, aj, hsm, hpr, hgc, hdegree, hzero, hfibre, pts, hadd, hpoint⟩

end IntervalsTuran.OriginalProof.PicardFrobenius
end
#print axioms IntervalsTuran.OriginalProof.PicardFrobenius.presentation_of_represented_picard_with_degree
