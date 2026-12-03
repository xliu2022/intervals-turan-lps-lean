/-
A pointed model of the modular function field exists. The two geometric
suppliers below give its Picard presentation without any assumed point
comparison, Frobenius identity, kernel formula, or arithmetic place.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GammaHPicardPresentation
public import IntervalsTuran.OriginalProof.Section2.ValuationAbovePrime
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.PresentationOfRepresentedPicard

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open IntervalsTuran.OriginalProof.PicardFrobenius
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace ModularCurve.ResidualCurve

/-- Representability for smooth, proper, integral pointed curves over K,
together with the two endomorphism degree formulas on the representing group. -/
def CurvePicardExistenceAndDegree (K : Type*) [Field K] : Prop :=
  ∀ {C : Scheme} (c : C ⟶ Spec (CommRingCat.of K))
    [IsProper c] [SmoothOfRelativeDimension 1 c] [IsIntegral C]
    (s : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) c),
    ∃ (D : RelativePic0Designation K c)
      (h : RepresentsRelSubPic c s (algEquivZeroCut c s) D),
      Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase ∧
      HasDegreeLaws (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut c s) h)
        (RepresentsRelSubPic.relativeGroupLaw_isCommutative _)

theorem gammaH_picardPresentation_of_existence_and_degree
    (A : ValuationSubring (AlgebraicClosure ℚ)) (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (hgeom : CurvePicardExistenceAndDegree (IsLocalRing.ResidueField A)) :
    gammaHPicardPresentation A M H := by
  letI : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  letI : Algebra (IsLocalRing.ResidueField A) (xHFunctionFieldC (IsLocalRing.ResidueField A) M H) :=
    (xHFunctionFieldC (IsLocalRing.ResidueField A) M H).toSubalgebra.algebra
  letI : IsCurveOver (IsLocalRing.ResidueField A) (xHFunctionFieldC (IsLocalRing.ResidueField A) M H) :=
    gammaH_isCurveOver A M H
  obtain ⟨C, ⟨s⟩⟩ := gammaH_exists_pointed_curveModel A M H
  obtain ⟨D, h, hsm, hpr, hgc, hd⟩ := hgeom C.toBase s
  exact ⟨C, s, presentation_of_represented_picard_with_degree _ _ C s D h hsm hpr hgc hd⟩

/-- In particular a prime p needs no externally chosen place. -/
theorem exists_place_picardPresentation_of_existence_and_degree
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (p : ℕ) [Fact p.Prime]
    (hgeom : ∀ (A : ValuationSubring (AlgebraicClosure ℚ)), A.LiesOverPrime p →
      CurvePicardExistenceAndDegree (IsLocalRing.ResidueField A)) :
    ∃ (A : ValuationSubring (AlgebraicClosure ℚ)) (_ : A.LiesOverPrime p),
      gammaHPicardPresentation A M H := by
  obtain ⟨A, hA⟩ := ValuationSubring.exists_liesOverPrime_charZero (AlgebraicClosure ℚ) p
  exact ⟨A, hA, gammaH_picardPresentation_of_existence_and_degree A M H (hgeom A hA)⟩

end ModularCurve.ResidualCurve
end
#print axioms ModularCurve.ResidualCurve.gammaH_picardPresentation_of_existence_and_degree
#print axioms ModularCurve.ResidualCurve.exists_place_picardPresentation_of_existence_and_degree
