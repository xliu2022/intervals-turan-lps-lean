/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/

module

public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialGaloisDescent
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialIntegralDescent
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialAnalyticDescent
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialIntegralConstruction
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialSymmetry
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.Tactic

@[expose] public section

namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomial.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomial.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomial.Source
open _root_.ModularCurve

noncomputable section

open Polynomial

namespace ModularCurve
export _root_.ModularCurve (jq ModularPolynomialData EvalSymm PhiIrreducible PhiGen.IntCoeffs PhiGen.exists_phiGenDescends PhiGen.mem_adjoin_jq_of_phiGenDescends PhiGen.exists_modularPolynomialData_coeff_eq PhiGen.evalSymm_of_coeff_evalAtJ_eq PhiGen.splits_of_coeff_evalAtJ_eq PhiGen.phiIrreducible_of_splits)
open _root_.ModularCurve

private theorem exists_phiIrreducible_evalSymm (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)] :
    ∃ data : ModularPolynomialData ℓ, PhiIrreducible data ∧ EvalSymm data.Φ := by

  haveI : NeZero ((ℓ : ℕ) : ℚ) := ⟨Nat.cast_ne_zero.mpr hℓ.out.ne_zero⟩
  haveI hcyc : IsCyclotomicExtension {ℓ} ℚ (CyclotomicField ℓ ℚ) :=
    CyclotomicField.isCyclotomicExtension (n := ℓ) (K := ℚ)
  haveI : FiniteDimensional ℚ (CyclotomicField ℓ ℚ) :=
    IsCyclotomicExtension.finiteDimensional {ℓ} ℚ (CyclotomicField ℓ ℚ)
  haveI : IsGalois ℚ (CyclotomicField ℓ ℚ) :=
    IsCyclotomicExtension.isGalois (S := {ℓ}) (K := ℚ) (L := CyclotomicField ℓ ℚ)
  obtain ⟨z, hz⟩ := IsCyclotomicExtension.exists_isPrimitiveRoot ℚ (CyclotomicField ℓ ℚ)
    (Set.mem_singleton ℓ) hℓ.out.ne_zero
  have hzu : IsUnit z := hz.isUnit hℓ.out.ne_zero
  have hζ : IsPrimitiveRoot ((hzu.unit : (CyclotomicField ℓ ℚ)ˣ) : CyclotomicField ℓ ℚ) ℓ := by
    rw [hzu.unit_spec]; exact hz
  have hζ1 : hzu.unit ^ ℓ = 1 := by
    refine Units.ext ?_
    rw [Units.val_pow_eq_pow_val, hζ.pow_eq_one, Units.val_one]

  obtain ⟨c, hc⟩ := PhiGen.exists_phiGenDescends ℓ hzu.unit hζ

  have hint : ∀ k, PhiGen.IntCoeffs (c k) := fun k => hc.intCoeffs hζ1 k
  have hmem : ∀ k, c k ∈ Algebra.adjoin ℚ {jq} :=
    fun k => PhiGen.mem_adjoin_jq_of_phiGenDescends ℓ hzu.unit hζ c hc k

  obtain ⟨data, hcoeff⟩ := PhiGen.exists_modularPolynomialData_coeff_eq hc hint hmem
  exact ⟨data,
    PhiGen.phiIrreducible_of_splits ℓ hzu.unit hζ data (PhiGen.splits_of_coeff_evalAtJ_eq hzu.unit hc data hcoeff),
    PhiGen.evalSymm_of_coeff_evalAtJ_eq hζ hc data hcoeff⟩

end ModularCurve

end

open _root_.ModularCurve _root_.IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomial.Source.ModularCurve ModularCurve.PhiGen in

theorem sourceTheorem (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)] : ∃ data : ModularPolynomialData ℓ, PhiIrreducible data ∧ EvalSymm data.Φ :=
  ModularCurve.exists_phiIrreducible_evalSymm ℓ

#print axioms sourceTheorem

alias _root_.ModularCurve.exists_phiIrreducible_evalSymm := sourceTheorem
#print axioms _root_.ModularCurve.exists_phiIrreducible_evalSymm

