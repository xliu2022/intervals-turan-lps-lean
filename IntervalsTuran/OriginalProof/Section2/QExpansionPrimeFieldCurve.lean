/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionResidualCurve
public import IntervalsTuran.OriginalProof.Section2.QExpansionCoefficientDimension
public import IntervalsTuran.OriginalProof.Section2.QExpansionFiniteFieldConstants
public import IntervalsTuran.OriginalProof.Section2.FiniteConstantPicard
public import IntervalsTuran.OriginalProof.Section2.FiniteEffectiveDivisors
public import IntervalsTuran.OriginalProof.Section2.FiniteLinearSystems

/-! # The actual prime-field GammaH curve

The integral j-series is the same after the prime-field coefficient embedding.
The proved coefficient-field descent theorem transports finite generation from
the actual residue curve to the original Fp q-expansion field. Its native curve
structure, constants, Riemann–Roch, closed-place finiteness and Picard finiteness
are consequently supplied without those conclusions as assumptions.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntermediateField
open scoped MatrixGroups
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.PrimeFieldCurve

def jParameter (Γ : Subgroup SL(2, ℤ)) (p : ℕ) [Fact p.Prime] :
    qExpFunctionFieldC (ZMod p) Γ :=
  ⟨jqModC (ZMod p), intFormRatiosC_subset (ZMod p) Γ (jqModC_mem_intFormRatiosC (ZMod p) Γ)⟩

theorem transcendental_jParameter (Γ : Subgroup SL(2, ℤ)) (p : ℕ) [Fact p.Prime] :
    Transcendental (ZMod p) (jParameter Γ p) := by
  intro h
  exact transcendental_jqModC (ZMod p) (h.algHom (qExpFunctionFieldC (ZMod p) Γ).val)

theorem finite_transcendental_of_residue
    {L : Type*} [Field L] [Algebra ℚ L] (A : ValuationSubring L)
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (p : ℕ) [Fact p.Prime] [CharP (IsLocalRing.ResidueField A) p] :
    ∃ x : qExpFunctionFieldC (ZMod p) Γ, Transcendental (ZMod p) x ∧
      FiniteDimensional (ZMod p)⟮x⟯ (qExpFunctionFieldC (ZMod p) Γ) := by
  obtain ⟨x, hxj, _, hfin, _⟩ :=
    exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField L A Γ hT
  have := hfin
  let φ : ZMod p →+* IsLocalRing.ResidueField A :=
    ZMod.castHom (dvd_refl p) (IsLocalRing.ResidueField A)
  have heq : (x : LaurentSeries (IsLocalRing.ResidueField A)) =
      coeffMap φ (jParameter Γ p : LaurentSeries (ZMod p)) := by
    change (x : LaurentSeries (IsLocalRing.ResidueField A)) =
      coeffMap φ (jqModC (ZMod p))
    rw [coeffMap_jqModC]
    exact hxj
  have hh := finiteDimensional_and_finrank_adjoin_le_of_eq_coeffMap φ Γ
    (jParameter Γ p) x (transcendental_jqModC (ZMod p)) heq
  exact ⟨jParameter Γ p, transcendental_jParameter Γ p, hh.1⟩

section GammaH

variable (A : ValuationSubring (AlgebraicClosure ℚ))
variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
variable (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)

local instance gammaH_finiteIndex : (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)

include hA

theorem gammaH_finite_transcendental :
    ∃ x : xHFunctionFieldC (ZMod p) M H, Transcendental (ZMod p) x ∧
      FiniteDimensional (ZMod p)⟮x⟯ (xHFunctionFieldC (ZMod p) M H) := by
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  exact finite_transcendental_of_residue A (CohCarrier.GammaH M H)
    (translation_mem_GammaH M H) p

theorem gammaH_isCurveOver : IsCurveOver (ZMod p) (xHFunctionFieldC (ZMod p) M H) :=
  isCurveOver_of_perfectField_of_exists_transcendental
    (gammaH_finite_transcendental A M H p hA)

theorem gammaH_constantsAreBase : ConstantsAreBase (ZMod p) (xHFunctionFieldC (ZMod p) M H) :=
  QExpWeilTorsion.constantsAreBase_qExpFunctionFieldC (ZMod p) (CohCarrier.GammaH M H)
    (gammaH_finite_transcendental A M H p hA)

theorem gammaH_finite_places_degree (d : ℕ) :
    {v : Place (ZMod p) (xHFunctionFieldC (ZMod p) M H) | v.deg = d}.Finite :=
  Place.finite_setOf_deg_eq_of_exists_transcendental (gammaH_finite_transcendental A M H p hA) d

theorem gammaH_finite_pic0 : Finite (JHC M H (ZMod p)) :=
  Pic0.finite_of_exists_transcendental (ZMod p) (xHFunctionFieldC (ZMod p) M H)
    (gammaH_finite_transcendental A M H p hA)

theorem gammaH_riemannRoch :
    ∃ W : Divisor (ZMod p) (xHFunctionFieldC (ZMod p) M H),
      ∀ D : Divisor (ZMod p) (xHFunctionFieldC (ZMod p) M H),
      (ell D : ℤ) - (ell (W - D) : ℤ) = Divisor.degree D + 1 -
        (genusFF (ZMod p) (xHFunctionFieldC (ZMod p) M H) : ℤ) :=
  QExpWeilTorsion.exists_weilCanonical_riemannRoch_qExpFunctionFieldC (ZMod p) (CohCarrier.GammaH M H)
    (gammaH_finite_transcendental A M H p hA)

theorem gammaH_card_effectiveDivisors_mul_eq_sum (n : ℕ) :
    n * Nat.card {D : Divisor (ZMod p) (xHFunctionFieldC (ZMod p) M H) //
        0 ≤ D ∧ Divisor.degree D = (n : ℤ)} =
      ∑ r ∈ Finset.Icc 1 n,
        (∑ d ∈ Nat.divisors r,
          d * Nat.card {v : Place (ZMod p) (xHFunctionFieldC (ZMod p) M H) | v.deg = d}) *
          Nat.card {D : Divisor (ZMod p) (xHFunctionFieldC (ZMod p) M H) //
            0 ≤ D ∧ Divisor.degree D = ((n - r : ℕ) : ℤ)} :=
  card_effectiveDivisors_mul_eq_sum_of_exists_transcendental
    (gammaH_finite_transcendental A M H p hA) n

end GammaH
end ModularCurve.PrimeFieldCurve
