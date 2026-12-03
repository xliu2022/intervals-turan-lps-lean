/-
Specialize the represented-curve calculation to the residual modular
function field and its actual pushforward on degree-zero divisor classes.
-/
module
public import IntervalsTuran.OriginalProof.Section2.PointedPresentationKernelCounts
public import IntervalsTuran.OriginalProof.Section2.GammaHPointedResidualModel
public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusResultants
public import IntervalsTuran.OriginalProof.Section2.BombieriClosedPointLower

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
local notation "F₀" => qExpFunctionFieldC (ZMod p) (CohCarrier.GammaH M H)
local notation "ΓH" => CohCarrier.GammaH M H
local instance modelKernelAlgebra : Algebra kA F := (qExpFunctionFieldC kA ΓH).toSubalgebra.algebra
local instance primeFieldModelAlgebra : Algebra (ZMod p) F₀ := (qExpFunctionFieldC (ZMod p) ΓH).toSubalgebra.algebra

/-- The geometric input is about a Picard model of this modular field.
Finite generation, the base change and the action on every divisor class are supplied here. -/
theorem gammaH_kernel_counts_of_picard_presentation
    (hmodel :
      letI : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
      letI : IsCurveOver kA F := gammaH_isCurveOver A M H
      ∃ (C : _root_.AlgebraicCurve.CurveModel kA F)
        (s : {s : Spec (CommRingCat.of kA) ⟶ C.C // s ≫ C.toBase = 𝟙 _}),
        HasPicardPresentationWithDegree kA F C s) :
    ∃ Q : Polynomial ℚ, Q.Monic ∧ Even Q.natDegree ∧
      ∀ G : Polynomial ℤ, G.Monic → ((G.coeff 0 : ℤ) : kA) ≠ 0 →
        Finite (Polynomial.aeval (R := ℤ)
          (gammaH_frobeniusPushforward A M H p hA).toIntLinearMap G).toAddMonoidHom.ker ∧
        (Nat.card (Polynomial.aeval (R := ℤ)
          (gammaH_frobeniusPushforward A M H p hA).toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
          (G.map (Int.castRingHom ℚ)).resultant Q := by
  letI : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
  letI : CharP kA p := ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsCurveOver kA F := gammaH_isCurveOver A M H
  letI : IsCurveOver (ZMod p) F₀ := PrimeFieldCurve.gammaH_isCurveOver A M H p hA
  have hgen := QExpWeilTorsion.adjoin_range_baseChange_eq_top (QExpWeilTorsion.cst kA p) ΓH
  have hφ : ∀ x : F₀, qExpFrobeniusModL kA ΓH p (QExpWeilTorsion.baseChange (QExpWeilTorsion.cst kA p) ΓH x) =
      QExpWeilTorsion.baseChange (QExpWeilTorsion.cst kA p) ΓH (x ^ Nat.card (ZMod p)) := by
    intro x
    change qExpFrobeniusModL kA ΓH p (QExpWeilTorsion.baseChange (QExpWeilTorsion.cst kA p) ΓH x) =
      QExpWeilTorsion.baseChange (QExpWeilTorsion.cst kA p) ΓH (x ^ Nat.card (ZMod p))
    rw [Nat.card_zmod]
    exact QExpWeilTorsion.frobenius_baseChange kA ΓH p x
  exact @kernel_counts_of_pointed_presentation_over_map (ZMod p) kA F₀ F
    (inferInstanceAs (Field (ZMod p))) (inferInstanceAs (Finite (ZMod p)))
    (inferInstanceAs (Field kA)) (ValuationSubring.isAlgClosed_residueField A)
    (inferInstanceAs (Field F₀)) (inferInstanceAs (Field F))
    (qExpFunctionFieldC (ZMod p) ΓH).toSubalgebra.algebra (qExpFunctionFieldC kA ΓH).toSubalgebra.algebra
    (PrimeFieldCurve.gammaH_isCurveOver A M H p hA) (gammaH_isCurveOver A M H)
    (QExpWeilTorsion.baseChange (QExpWeilTorsion.cst kA p) ΓH)
    (PrimeFieldCurve.gammaH_finite_transcendental A M H p hA) hgen
    (qExpFrobeniusModL kA ΓH p) (qExpFrobeniusModL_isIntegral kA ΓH p) hφ
    hmodel (gammaH_frobeniusPushforward A M H p hA)
      (gammaH_frobeniusPushforward_mk A M H p hA)

end ModularCurve.ResidualCurve
end
#print axioms ModularCurve.ResidualCurve.gammaH_kernel_counts_of_picard_presentation
