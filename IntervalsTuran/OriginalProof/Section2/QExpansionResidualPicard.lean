/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionResidualCurve
public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusPicard
public import IntervalsTuran.OriginalProof.Section2.QExpansionFiniteFieldConstants

/-! # Actual residual GammaH Picard Frobenius and Riemann–Roch

The Gauss-reduction finite-generation theorem supplies the parameter for the
specified GammaH field. Constants, Riemann–Roch, and Picard Frobenius therefore
have no curve, finite-generation, norm, or purity premise.
-/

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped MatrixGroups
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.ResidualCurve

variable (A : ValuationSubring (AlgebraicClosure ℚ))
variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem gammaH_constantsAreBase :
    ConstantsAreBase (IsLocalRing.ResidueField A)
      (xHFunctionFieldC (IsLocalRing.ResidueField A) M H) := by
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  exact QExpWeilTorsion.constantsAreBase_qExpFunctionFieldC
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H)
    (gammaH_finite_transcendental A M H)

theorem gammaH_riemannRoch :
    ∃ W : Divisor (IsLocalRing.ResidueField A)
        (xHFunctionFieldC (IsLocalRing.ResidueField A) M H),
      ∀ D : Divisor (IsLocalRing.ResidueField A)
        (xHFunctionFieldC (IsLocalRing.ResidueField A) M H),
      (ell D : ℤ) - (ell (W - D) : ℤ) = Divisor.degree D + 1 -
        (genusFF (IsLocalRing.ResidueField A)
          (xHFunctionFieldC (IsLocalRing.ResidueField A) M H) : ℤ) := by
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  exact QExpWeilTorsion.exists_weilCanonical_riemannRoch_qExpFunctionFieldC
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H)
    (gammaH_finite_transcendental A M H)

variable (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)

theorem gammaH_frobeniusInputs :
    letI : CharP (IsLocalRing.ResidueField A) p :=
      ValuationSubring.charP_residueField_of_liesOverPrime p A hA
    QExpFrobeniusInputsModL (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H) p := by
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  exact (qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H) p
    (gammaH_finite_transcendental A M H)).1

def gammaH_frobeniusPushforward :
    JHC M H (IsLocalRing.ResidueField A) →+ JHC M H (IsLocalRing.ResidueField A) :=
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  qExpFrobeniusPushforwardOfTranscendental
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H) p
    (gammaH_finite_transcendental A M H)

def gammaH_frobeniusPullback :
    JHC M H (IsLocalRing.ResidueField A) →+ JHC M H (IsLocalRing.ResidueField A) :=
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  qExpFrobeniusPullbackOfTranscendental
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H) p
    (gammaH_finite_transcendental A M H)

theorem gammaH_frobeniusPushforward_mk
    (D : Divisor.degZero (K := IsLocalRing.ResidueField A)
      (F := xHFunctionFieldC (IsLocalRing.ResidueField A) M H)) :
    letI : CharP (IsLocalRing.ResidueField A) p :=
      ValuationSubring.charP_residueField_of_liesOverPrime p A hA
    gammaH_frobeniusPushforward A M H p hA (Pic0.mk D) =
      Pic0.mk (qExpFrobeniusDegZeroPushforwardModL
        (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H) p D) := rfl

end ModularCurve.ResidualCurve
