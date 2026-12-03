/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/

module

public import IntervalsTuran.OriginalProof.Section2.FiniteFieldZetaPurity
public import IntervalsTuran.OriginalProof.Section2.QExpansionLPolynomial

@[expose] public section

/-! # Purity on the original GammaH prime-field q-expansion curve

The actual finite generation, rational cusp, true constant field, Riemann–Roch,
geometric Frobenius counts and Bombieri bounds supply this integral polynomial.
No point-count estimate or purity input is assumed.
-/

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups IntermediateField
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.QExpWeilTorsion

theorem exists_monic_closedPointCounts_and_pure_qExpFunctionFieldC
    (K : Type*) [Field K] [Finite K] (Γ : Subgroup SL(2, ℤ))
    (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional K⟮x⟯ (qExpFunctionFieldC K Γ)) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      P.natDegree = 2 * genusFF K (qExpFunctionFieldC K Γ) ∧
      P.coeff 0 = (Nat.card K : ℤ) ^ genusFF K (qExpFunctionFieldC K Γ) ∧
      (∀ r : ℕ, 0 < r →
        ((∑ d ∈ Nat.divisors r,
            d * Nat.card {v : Place K (qExpFunctionFieldC K Γ) | v.deg = d} : ℕ) : ℂ) =
          (Nat.card K : ℂ) ^ r + 1 -
            (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum)) ∧
      (∀ z ∈ (P.map (Int.castRingHom ℂ)).roots,
        ‖z‖ = Real.sqrt (Nat.card K : ℝ)) :=
  exists_monic_closedPointCounts_and_pure_of_exists_transcendental_of_degree_one hfg
    (constantsAreBase_qExpFunctionFieldC K Γ hfg)
    (QExpansionCuspPlace.exists_divisor_degree_eq_one K Γ)

end ModularCurve.QExpWeilTorsion

namespace ModularCurve.PrimeFieldCurve

/-- Actual GammaH zeta purity, with every geometric and counting input proved. -/
theorem gammaH_exists_monic_closedPointCounts_and_pure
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
      (∀ z ∈ (P.map (Int.castRingHom ℂ)).roots,
        ‖z‖ = Real.sqrt (p : ℝ)) := by
  obtain ⟨P, hP, hdeg, h0, hcount⟩ := gammaH_exists_monic_closedPointCounts A M H p hA
  refine ⟨P, hP, hdeg, h0, hcount, ?_⟩
  have hpure := norm_eq_sqrt_of_monic_closedPointCounts
    (ZMod p) (xHFunctionFieldC (ZMod p) M H)
    (gammaH_finite_transcendental A M H p hA)
    (gammaH_constantsAreBase A M H p hA) P hP hdeg
    (by simpa only [Nat.card_zmod] using h0)
    (by simpa only [Nat.card_zmod] using hcount)
  simpa only [Nat.card_zmod] using hpure

end ModularCurve.PrimeFieldCurve
