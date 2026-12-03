/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusFixedPoints
public import IntervalsTuran.OriginalProof.Section2.FrobeniusPicardResultants
public import IntervalsTuran.OriginalProof.Section2.QExpansionCuspPlace

/-! # Cyclic resultants on the original residual Picard group

The same native closed-point polynomial determines every positive iterate of
the actual GammaH-top Picard Frobenius, including its prime-primary kernel.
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

theorem top_frobenius_fixedPoints_iterates_eq_resultant
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (M : ℕ) [NeZero M] (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)
    (P : Polynomial ℤ) (hP : P.Monic) (heven : Even P.natDegree)
    (hcounts : ∀ r : ℕ, 0 < r →
      ((∑ d ∈ Nat.divisors r,
          d * Nat.card {v : Place (ZMod p) (xHFunctionFieldC (ZMod p) M ⊤) |
            v.deg = d} : ℕ) : ℂ) =
        (p : ℂ) ^ r + 1 -
          (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum))
    (n : ℕ) (hn : 0 < n) :
    (Function.fixedPoints (⇑(gammaH_frobeniusPushforward A M ⊤ p hA))^[n]).Finite ∧
      (Nat.card (Function.fixedPoints (⇑(gammaH_frobeniusPushforward A M ⊤ p hA))^[n]) : ℂ) =
        (((P.map (Int.castRingHom ℂ)).roots.map (fun z => 1 - z ^ n)).prod) ∧
      ((Polynomial.X ^ n - 1 : Polynomial ℤ).resultant P =
        Nat.card (Function.fixedPoints (⇑(gammaH_frobeniusPushforward A M ⊤ p hA))^[n])) ∧
      ∀ (ℓ : ℕ) [Fact ℓ.Prime],
        Nat.card (AddCommGroup.primaryComponent
          (Polynomial.aeval (R := ℤ) (gammaH_frobeniusPushforward A M ⊤ p hA).toIntLinearMap
            (Polynomial.X ^ n - 1 : Polynomial ℤ)).toAddMonoidHom.ker ℓ) =
          ℓ ^ (((Polynomial.X ^ n - 1 : Polynomial ℤ).resultant P).natAbs.factorization ℓ) := by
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
  have hφ : ∀ x : xHFunctionFieldC (ZMod p) M ⊤,
      qExpFrobeniusModL (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p
        (algebraMap (xHFunctionFieldC (ZMod p) M ⊤)
          (xHFunctionFieldC (IsLocalRing.ResidueField A) M ⊤) x) =
      algebraMap (xHFunctionFieldC (ZMod p) M ⊤)
        (xHFunctionFieldC (IsLocalRing.ResidueField A) M ⊤) (x ^ Nat.card (ZMod p)) := by
    intro x
    change qExpFrobeniusModL (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p
        (QExpWeilTorsion.baseChange (QExpWeilTorsion.cst (IsLocalRing.ResidueField A) p)
          (CohCarrier.GammaH M ⊤) x) =
      QExpWeilTorsion.baseChange (QExpWeilTorsion.cst (IsLocalRing.ResidueField A) p)
        (CohCarrier.GammaH M ⊤) (x ^ Nat.card (ZMod p))
    rw [Nat.card_zmod]
    exact QExpWeilTorsion.frobenius_baseChange (IsLocalRing.ResidueField A)
      (CohCarrier.GammaH M ⊤) p x
  have hgen := QExpWeilTorsion.adjoin_range_baseChange_eq_top
    (QExpWeilTorsion.cst (IsLocalRing.ResidueField A) p) (CohCarrier.GammaH M ⊤)
  apply Pic0.fixedPoints_iterates_eq_resultant_of_fixedPlacePolynomial
    (ZMod p) (IsLocalRing.ResidueField A)
    (xHFunctionFieldC (ZMod p) M ⊤)
    (xHFunctionFieldC (IsLocalRing.ResidueField A) M ⊤)
    (PrimeFieldCurve.gammaH_finite_transcendental A M ⊤ p hA)
    (gammaH_finite_transcendental A M ⊤)
    (PrimeFieldCurve.gammaH_constantsAreBase A M ⊤ p hA)
    ⟨QExpansionCuspPlace.cuspPlace (ZMod p) (CohCarrier.GammaH M ⊤),
      QExpansionCuspPlace.cuspPlace_deg (ZMod p) (CohCarrier.GammaH M ⊤)⟩
    hgen (by simpa only [Nat.card_zmod] using
      ValuationSubring.residueField_frobenius_periodic A p)
    (qExpFrobeniusModL (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p)
    (qExpFrobeniusModL_isIntegral (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p)
    hφ (gammaH_frobeniusPushforward A M ⊤ p hA) (fun D => rfl) P hP heven
    ?_ n hn
  intro r hr
  have h := (finite_fixedPoints_restrictAlong_iterate_and_natCard_eq_sum_divisors
    (ZMod p) (IsLocalRing.ResidueField A)
    (xHFunctionFieldC (ZMod p) M ⊤)
    (xHFunctionFieldC (IsLocalRing.ResidueField A) M ⊤)
    (PrimeFieldCurve.gammaH_finite_transcendental A M ⊤ p hA)
    (gammaH_finite_transcendental A M ⊤) hgen
    (qExpFrobeniusModL (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p)
    (qExpFrobeniusModL_isIntegral (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p)
    hφ r hr).2
  rw [h]
  simpa only [Nat.card_zmod] using hcounts r hr

end ModularCurve.ResidualCurve
