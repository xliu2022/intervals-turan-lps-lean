/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FiniteFieldZetaPolynomial
public import IntervalsTuran.OriginalProof.Section2.QExpansionPrimeFieldCurve
public import IntervalsTuran.OriginalProof.Section2.QExpansionCuspPlace

/-! # The integral zeta polynomial of the actual GammaH prime-field curve

The original q-expansion function field has the actual rational cusp, true
constant field, finite Picard group, and proved Riemann–Roch. These supply all
inputs to its integral L-polynomial and monic reciprocal polynomial. The
weighted closed-point count is the count on its native places.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups IntermediateField
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.QExpWeilTorsion

theorem exists_LPolynomial_qExpFunctionFieldC
    (K : Type*) [Field K] [Finite K] (Γ : Subgroup SL(2, ℤ))
    (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional K⟮x⟯ (qExpFunctionFieldC K Γ)) :
    ∃ L : Polynomial ℤ,
      L.natDegree ≤ 2 * genusFF K (qExpFunctionFieldC K Γ) ∧ L.coeff 0 = 1 ∧
      (∀ i ≤ 2 * genusFF K (qExpFunctionFieldC K Γ),
        L.coeff (2 * genusFF K (qExpFunctionFieldC K Γ) - i) * (Nat.card K : ℤ) ^ i =
          (Nat.card K : ℤ) ^ genusFF K (qExpFunctionFieldC K Γ) * L.coeff i) ∧
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card K : ℤ) * PowerSeries.X) *
          PowerSeries.mk (fun n : ℕ =>
            (Nat.card {D : Divisor K (qExpFunctionFieldC K Γ) //
                0 ≤ D ∧ Divisor.degree D = (n : ℤ)} : ℤ)) =
        (L : PowerSeries ℤ) :=
  exists_LPolynomial_of_exists_transcendental_of_degree_one hfg
    (constantsAreBase_qExpFunctionFieldC K Γ hfg)
    (QExpansionCuspPlace.exists_divisor_degree_eq_one K Γ)

theorem exists_monic_closedPointCounts_qExpFunctionFieldC
    (K : Type*) [Field K] [Finite K] (Γ : Subgroup SL(2, ℤ))
    (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional K⟮x⟯ (qExpFunctionFieldC K Γ)) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      P.natDegree = 2 * genusFF K (qExpFunctionFieldC K Γ) ∧
      P.coeff 0 = (Nat.card K : ℤ) ^ genusFF K (qExpFunctionFieldC K Γ) ∧
      ∀ r : ℕ, 0 < r →
        ((∑ d ∈ Nat.divisors r,
            d * Nat.card {v : Place K (qExpFunctionFieldC K Γ) | v.deg = d} : ℕ) : ℂ) =
          (Nat.card K : ℂ) ^ r + 1 -
            (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum) :=
  exists_monic_closedPointCounts_of_exists_transcendental_of_degree_one hfg
    (constantsAreBase_qExpFunctionFieldC K Γ hfg)
    (QExpansionCuspPlace.exists_divisor_degree_eq_one K Γ)

end ModularCurve.QExpWeilTorsion

namespace ModularCurve.PrimeFieldCurve

/-- The native prime-field GammaH curve has a monic integral zeta polynomial,
with no assumed finite-generation, Riemann–Roch, or point-count formula. -/
theorem gammaH_exists_monic_closedPointCounts
    (A : ValuationSubring (AlgebraicClosure ℚ))
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p) :
    ∃ P : Polynomial ℤ, P.Monic ∧
      P.natDegree = 2 * genusFF (ZMod p) (xHFunctionFieldC (ZMod p) M H) ∧
      P.coeff 0 = (p : ℤ) ^ genusFF (ZMod p) (xHFunctionFieldC (ZMod p) M H) ∧
      ∀ r : ℕ, 0 < r →
        ((∑ d ∈ Nat.divisors r,
            d * Nat.card {v : Place (ZMod p) (xHFunctionFieldC (ZMod p) M H) |
              v.deg = d} : ℕ) : ℂ) =
          (p : ℂ) ^ r + 1 -
            (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum) := by
  obtain ⟨P, hPm, hPdeg, hP0, hPcount⟩ :=
    QExpWeilTorsion.exists_monic_closedPointCounts_qExpFunctionFieldC
    (ZMod p) (CohCarrier.GammaH M H) (gammaH_finite_transcendental A M H p hA)
  refine ⟨P, hPm, hPdeg, ?_, ?_⟩
  · exact hP0.trans (congrArg
      (fun q : ℤ => q ^ genusFF (ZMod p) (xHFunctionFieldC (ZMod p) M H))
      (congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_zmod p)))
  · intro r hr
    exact (hPcount r hr).trans (congrArg
      (fun q : ℂ => q ^ r + 1 -
        (((P.map (Int.castRingHom ℂ)).roots.map (fun z => z ^ r)).sum))
      (congrArg (fun n : ℕ => (n : ℂ)) (Nat.card_zmod p)))

end ModularCurve.PrimeFieldCurve
