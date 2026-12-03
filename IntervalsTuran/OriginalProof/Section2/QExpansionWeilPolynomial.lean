/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/

module

public import IntervalsTuran.OriginalProof.Section2.QExpansionZetaPurity
public import IntervalsTuran.OriginalProof.Section2.ClosedPointClassNumber

@[expose] public section

/-! # Pure zeta roots and the original modular Picard class number

The same integral monic polynomial now has every genuine closed-point count,
all complex roots of norm sqrt(p), and value at one equal to the cardinality
of the original prime-field Picard quotient. Every geometric input is supplied
by the actual q-expansion field, rational cusp, and Gauss reduction proof.
-/

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups IntermediateField
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.PrimeFieldCurve

theorem gammaH_monic_closedPointCounts_eval_one_eq_natCard_pic0
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)
    (P : Polynomial ℤ) (hP : P.Monic)
    (hcount : ∀ r : ℕ, 0 < r →
      ((∑ d ∈ Nat.divisors r,
          d * Nat.card {v : Place (ZMod p) (xHFunctionFieldC (ZMod p) M H) |
            v.deg = d} : ℕ) : ℂ) =
        (p : ℂ) ^ r + 1 -
          (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum)) :
    P.eval 1 = Nat.card (JHC M H (ZMod p)) := by
  apply monic_closedPointCounts_eval_one_eq_natCard_pic0
    (K := ZMod p) (F := xHFunctionFieldC (ZMod p) M H)
    (gammaH_finite_transcendental A M H p hA) (gammaH_constantsAreBase A M H p hA)
    (QExpansionCuspPlace.exists_divisor_degree_eq_one (ZMod p) (CohCarrier.GammaH M H)) P hP
  simpa only [Nat.card_zmod] using hcount

theorem gammaH_exists_pure_closedPointPolynomial_and_classNumber
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      P.natDegree = 2 * genusFF (ZMod p) (xHFunctionFieldC (ZMod p) M H) ∧
      P.coeff 0 = (p : ℤ) ^ genusFF (ZMod p) (xHFunctionFieldC (ZMod p) M H) ∧
      (∀ r : ℕ, 0 < r →
        ((∑ d ∈ Nat.divisors r,
            d * Nat.card {v : Place (ZMod p) (xHFunctionFieldC (ZMod p) M H) |
              v.deg = d} : ℕ) : ℂ) =
          (p : ℂ) ^ r + 1 -
            (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum)) ∧
      (∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ = Real.sqrt (p : ℝ)) ∧
      P.eval 1 = Nat.card (JHC M H (ZMod p)) := by
  obtain ⟨P, hP, hdeg, h0, hcount, hpure⟩ :=
    gammaH_exists_monic_closedPointCounts_and_pure A M H p hA
  exact ⟨P, hP, hdeg, h0, hcount, hpure,
    gammaH_monic_closedPointCounts_eval_one_eq_natCard_pic0 A M H p hA P hP hcount⟩

end ModularCurve.PrimeFieldCurve
