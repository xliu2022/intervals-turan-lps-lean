/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrobeniusPicardFixedPoints
public import IntervalsTuran.OriginalProof.Section2.AlgebraicResidueFrobenius
public import IntervalsTuran.OriginalProof.Section2.QExpansionResidualPicard
public import IntervalsTuran.OriginalProof.Section2.QExpansionPrimeFieldCurve

/-! # Fixed classes of the original residual GammaH-top Frobenius

All finite-generation, constants, linear-disjointness, and periodicity inputs
are proved for the original q-expansion fields. The native residual Picard
Frobenius has exactly as many fixed classes as the original Picard group over
the prime field, with no comparison or fixed-count premise.
-/

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000
noncomputable section
open IntermediateField
open scoped MatrixGroups
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.ResidualCurve

theorem top_frobenius_fixedPoints_finite_and_natCard
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (M : ℕ) [NeZero M] (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p) :
    (Function.fixedPoints (gammaH_frobeniusPushforward A M ⊤ p hA)).Finite ∧
      Nat.card (Function.fixedPoints (gammaH_frobeniusPushforward A M ⊤ p hA)) =
        Nat.card (JHC M ⊤ (ZMod p)) := by
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  letI : Algebra (xHFunctionFieldC (ZMod p) M ⊤)
      (xHFunctionFieldC (IsLocalRing.ResidueField A) M ⊤) :=
    (QExpWeilTorsion.baseChange (QExpWeilTorsion.cst (IsLocalRing.ResidueField A) p)
      (CohCarrier.GammaH M ⊤)).toAlgebra
  letI : IsCurveOver (ZMod p) (xHFunctionFieldC (ZMod p) M ⊤) :=
    PrimeFieldCurve.gammaH_isCurveOver A M ⊤ p hA
  letI : IsCurveOver (IsLocalRing.ResidueField A)
      (xHFunctionFieldC (IsLocalRing.ResidueField A) M ⊤) :=
    gammaH_isCurveOver A M ⊤
  apply FrobeniusPicardFixedPoints.fixedPoints_finite_and_natCard
    (ZMod p) (IsLocalRing.ResidueField A)
    (xHFunctionFieldC (ZMod p) M ⊤)
    (xHFunctionFieldC (IsLocalRing.ResidueField A) M ⊤)
    (PrimeFieldCurve.gammaH_finite_transcendental A M ⊤ p hA)
    (gammaH_finite_transcendental A M ⊤)
    (PrimeFieldCurve.gammaH_constantsAreBase A M ⊤ p hA)
    (QExpWeilTorsion.adjoin_range_baseChange_eq_top
      (QExpWeilTorsion.cst (IsLocalRing.ResidueField A) p) (CohCarrier.GammaH M ⊤))
    (by simpa only [Nat.card_zmod] using
      ValuationSubring.residueField_frobenius_periodic A p)
    (qExpFrobeniusModL (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p)
    (qExpFrobeniusModL_isIntegral (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p)
  · intro x
    change qExpFrobeniusModL (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p
        (QExpWeilTorsion.baseChange (QExpWeilTorsion.cst (IsLocalRing.ResidueField A) p)
          (CohCarrier.GammaH M ⊤) x) =
      QExpWeilTorsion.baseChange (QExpWeilTorsion.cst (IsLocalRing.ResidueField A) p)
        (CohCarrier.GammaH M ⊤) (x ^ Nat.card (ZMod p))
    rw [Nat.card_zmod]
    exact QExpWeilTorsion.frobenius_baseChange (IsLocalRing.ResidueField A)
      (CohCarrier.GammaH M ⊤) p x
  · intro D
    rfl

end ModularCurve.ResidualCurve
