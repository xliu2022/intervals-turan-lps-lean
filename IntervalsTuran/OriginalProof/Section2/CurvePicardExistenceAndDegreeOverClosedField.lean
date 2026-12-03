/- Picard representability and endomorphism degrees over an algebraically closed field. -/
module
public import IntervalsTuran.OriginalProof.Section2.CurvePicardFromEndomorphismDegrees
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.RepresentedCurveCube
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.OneParameterDegreeOfCurvePicard
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.MultiplicationDegreeOfCurvePicard

@[expose] public section
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open IntervalsTuran.OriginalProof.Vendor.PicardScheme
open IntervalsTuran.OriginalProof.PicardFrobenius

namespace ModularCurve.ResidualCurve

theorem abelianEndomorphismDegreeLaws_of_isAlgClosed (K : Type*) [Field K] [IsAlgClosed K] :
    AbelianEndomorphismDegreeLaws K := by
  have hPic := ThreeSlice.curvePicardRepresentability K
  intro J f L hc hA
  intro g hg
  letI : SmoothOfRelativeDimension g f := hg
  constructor
  · intro α β hα hβ
    exact OneParameterDegree.exists_polynomial_eval_eq_endDegree_zpow_mul_of_curvePicard
      K f hPic L hc hA g α β (fun t x y => hα t x y) (fun t x y => hβ t x y)
  · exact MultiplicationDegree.endDegree_nsmul_idPoint_of_curvePicard K f hPic L hc hA g

end ModularCurve.ResidualCurve

#print axioms ModularCurve.ResidualCurve.abelianEndomorphismDegreeLaws_of_isAlgClosed
