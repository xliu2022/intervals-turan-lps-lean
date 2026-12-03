/- A pointed Picard presentation of a specified residual modular field. -/
module
public import IntervalsTuran.OriginalProof.Section2.GammaHKernelCountsFromPicardModel

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open scoped MatrixGroups MonoidalCategory
open AlgebraicCurve
open IntervalsTuran.OriginalProof.PicardFrobenius
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.ResidualCurve

variable (A : ValuationSubring (AlgebraicClosure ℚ)) (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)
local notation "kA" => IsLocalRing.ResidueField A
local notation "F" => qExpFunctionFieldC kA (CohCarrier.GammaH M H)
local notation "ΓH" => CohCarrier.GammaH M H
local instance presentationAlgebra : Algebra kA F := (qExpFunctionFieldC kA ΓH).toSubalgebra.algebra

/-- The zero-component Picard presentation, its point comparison and the
two endomorphism degree laws on the given residual modular curve. -/
def gammaHPicardPresentation : Prop :=
      letI : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
      letI : IsCurveOver kA F := gammaH_isCurveOver A M H
      ∃ (C : _root_.AlgebraicCurve.CurveModel kA F)
        (s : {s : Spec (CommRingCat.of kA) ⟶ C.C // s ≫ C.toBase = 𝟙 _}),
        HasPicardPresentationWithDegree kA F C s

end ModularCurve.ResidualCurve
end
