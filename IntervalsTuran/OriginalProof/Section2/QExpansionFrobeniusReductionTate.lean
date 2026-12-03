/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusReductionTorsion

/-! # Actual arithmetic Frobenius under the original Tate reduction map

Every coordinate of a native Tate sequence is a torsion Picard class.
The proved torsion reduction identity therefore gives equivariance of
the actual Tate reduction map, without requiring equivariance on all
Picard classes or a divisibility premise.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntervalsTuran.OriginalProof.Section2

namespace ModularCurve.QExpFrobReduction

theorem gammaH_reduction_tateMap_arithmeticGalois
    (A : ValuationSubring (AlgebraicClosure ℚ)) (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)
    (h : ReductionInputsQExpModL A (CohCarrier.GammaH M H))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ p)
    (r : ℕ) [Fact r.Prime] (x : TateModule r (JH M H)) :
    TateTorusComparison.tateMap r (reductionQExpModL A (CohCarrier.GammaH M H) h)
        (TateTorusComparison.tateMap r (JH.arithmeticGaloisRep M H σ) x) =
      TateTorusComparison.tateMap r (ResidualCurve.gammaH_frobeniusPushforward A M H p hA)
        (TateTorusComparison.tateMap r (reductionQExpModL A (CohCarrier.GammaH M H) h) x) := by
  apply Subtype.ext
  funext n
  change reductionQExpModL A (CohCarrier.GammaH M H) h (σ • (x : ℕ → JH M H) n) = _
  apply gammaH_reduction_smul_eq_frobenius_of_torsion A M H p hA h σ hσ
    ((x : ℕ → JH M H) n) (r ^ n) (pow_ne_zero _ (Fact.out : r.Prime).ne_zero)
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  exact TateModule.torsion x n

end ModularCurve.QExpFrobReduction
