/- A represented Picard group is an abelian scheme. Its two endomorphism degree
laws give all remaining inputs to the modular curve Frobenius formula. -/
module
public import IntervalsTuran.OriginalProof.Section2.GammaHPicardFromGeometricTheorems
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_exists_representsRelSubPic_algEquivZeroCut_of_isAlgClosed

@[expose] public section
set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open IntervalsTuran.OriginalProof.PicardFrobenius
namespace ModularCurve.ResidualCurve

/-- The one-parameter and multiplication degree formulas on abelian schemes over K. -/
def AbelianEndomorphismDegreeLaws (K : Type u) [Field K] : Prop :=
  ∀ {J : Scheme.{u}} (f : J ⟶ Spec (CommRingCat.of K)) (L : RelativeGroupLaw K f)
    (hc : L.IsCommutative), AbelianSchemePropertyBundle K f → HasDegreeLaws L hc

theorem curvePicardExistenceAndDegree_of_abelian_endomorphism_degrees
    (K : Type u) [Field K] [IsAlgClosed K] (degrees : AbelianEndomorphismDegreeLaws K) :
    CurvePicardExistenceAndDegree K := by
  intro C c _ _ _ s
  obtain ⟨D, ⟨h⟩, hsm, hpr, hgc⟩ := exists_representsRelSubPic_algEquivZeroCut_of_isAlgClosed K c s
  let L := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c s) h
  have hc : L.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative _
  letI : GeometricallyConnected D.toBase := hgc
  have hA : AbelianSchemePropertyBundle K D.toBase :=
    ⟨hsm, hpr, fun y => Scheme.Hom.isConnected_preimage_singleton D.toBase y, ⟨L⟩⟩
  exact ⟨D, h, hsm, hpr, hgc, degrees D.toBase L hc hA⟩

end ModularCurve.ResidualCurve
#print axioms ModularCurve.ResidualCurve.curvePicardExistenceAndDegree_of_abelian_endomorphism_degrees
