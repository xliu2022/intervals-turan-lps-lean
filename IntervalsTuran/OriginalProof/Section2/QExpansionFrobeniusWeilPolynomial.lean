/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/

module

public import IntervalsTuran.OriginalProof.Section2.QExpansionWeilPolynomial
public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusResultants

@[expose] public section

/-! # One pure polynomial for actual modular Frobenius fixed classes

For the original GammaH-top q-expansion field, the native closed-point Weil
polynomial also computes the fixed Picard classes of every positive iterate
of the actual residual Frobenius. The primary kernels below are kernels on
the original Picard quotient; no replacement group is introduced.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open scoped MatrixGroups IntermediateField
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.ResidualCurve

theorem top_exists_pure_frobenius_fixedPointPolynomial
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (M : ℕ) [NeZero M] (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      P.natDegree = 2 * genusFF (ZMod p) (xHFunctionFieldC (ZMod p) M ⊤) ∧
      P.coeff 0 = (p : ℤ) ^ genusFF (ZMod p) (xHFunctionFieldC (ZMod p) M ⊤) ∧
      (∀ r : ℕ, 0 < r →
        ((∑ d ∈ Nat.divisors r,
            d * Nat.card {v : Place (ZMod p) (xHFunctionFieldC (ZMod p) M ⊤) |
              v.deg = d} : ℕ) : ℂ) =
          (p : ℂ) ^ r + 1 -
            (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum)) ∧
      (∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ = Real.sqrt (p : ℝ)) ∧
      P.eval 1 = Nat.card (JHC M ⊤ (ZMod p)) ∧
      ∀ n : ℕ, 0 < n →
        (Function.fixedPoints (⇑(gammaH_frobeniusPushforward A M ⊤ p hA))^[n]).Finite ∧
        (Nat.card (Function.fixedPoints
            (⇑(gammaH_frobeniusPushforward A M ⊤ p hA))^[n]) : ℂ) =
          (((P.map (Int.castRingHom ℂ)).roots.map (fun z => 1 - z ^ n)).prod) ∧
        ((Polynomial.X ^ n - 1 : Polynomial ℤ).resultant P =
          Nat.card (Function.fixedPoints
            (⇑(gammaH_frobeniusPushforward A M ⊤ p hA))^[n])) ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime],
          Nat.card (AddCommGroup.primaryComponent
            (Polynomial.aeval (R := ℤ)
              (gammaH_frobeniusPushforward A M ⊤ p hA).toIntLinearMap
              (Polynomial.X ^ n - 1 : Polynomial ℤ)).toAddMonoidHom.ker ℓ) =
            ℓ ^ (((Polynomial.X ^ n - 1 : Polynomial ℤ).resultant P).natAbs.factorization ℓ) := by
  obtain ⟨P, hP, hdeg, hzero, hcounts, hpure, hone⟩ :=
    PrimeFieldCurve.gammaH_exists_pure_closedPointPolynomial_and_classNumber A M ⊤ p hA
  refine ⟨P, hP, hdeg, hzero, hcounts, hpure, hone, ?_⟩
  have heven : Even P.natDegree := by
    rw [hdeg]
    exact even_two_mul _
  intro n hn
  exact top_frobenius_fixedPoints_iterates_eq_resultant A M p hA P hP heven hcounts n hn

end ModularCurve.ResidualCurve
