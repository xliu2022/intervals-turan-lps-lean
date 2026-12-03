/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialBivariateSymmetry
public import IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomialUniqueness
public import Mathlib.Tactic

@[expose] public section
namespace ModularCurve
end ModularCurve
namespace ModularCurve
 theorem ModularPolynomialData.evalSymm_of_prime (p : ℕ) [Fact p.Prime]
     (data : ModularPolynomialData p) : EvalSymm data.Φ := by
   obtain ⟨d, _, hd⟩ := exists_phiIrreducible_evalSymm p
   rwa [ModularPolynomialData.eq_of_prime p data d]
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialCoefficientBound.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.ModularPolynomialCoefficientBound.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialCoefficientBound.Source
open _root_.ModularCurve

set_option autoImplicit false

open Polynomial ModularCurve IntervalsTuran.OriginalProof.Section2.ModularPolynomialCoefficientBound.Source.ModularCurve

namespace ModularCurve
export _root_.ModularCurve (dedekindPsi ModularPolynomialData swapInner swapBivar swapBivar_X ModularPolynomialData.evalSymm_of_prime swapBivar_eq_of_evalSymm)
open _root_.ModularCurve

theorem swapInner_eq_map (c : Polynomial ℤ) : swapInner c = c.map (C : ℤ →+* Polynomial ℤ) := by
  show Polynomial.aeval (R := ℤ) (X : Polynomial (Polynomial ℤ)) c = _
  rw [Polynomial.aeval_def, Polynomial.map]
  congr 1

theorem swapBivar_C_mul_X_pow (c : Polynomial ℤ) (b : ℕ) :
    swapBivar (C c * X ^ b) = c.map (C : ℤ →+* Polynomial ℤ) * C (X ^ b) := by
  rw [map_mul, map_pow, swapBivar_X, ← map_pow]
  congr 1
  show Polynomial.eval₂ swapInner (C X) (C c) = _
  rw [Polynomial.eval₂_C, swapInner_eq_map]

theorem coeff_coeff_swapBivar (Φ : Polynomial (Polynomial ℤ)) (k a : ℕ) :
    ((swapBivar Φ).coeff k).coeff a = (Φ.coeff a).coeff k := by
  induction Φ using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq]
  | monomial b c =>
    rw [← C_mul_X_pow_eq_monomial, swapBivar_C_mul_X_pow, coeff_mul_C, coeff_map, coeff_C_mul,
      coeff_X_pow, coeff_C_mul, coeff_X_pow]
    by_cases h : a = b
    · subst h; simp
    · simp [h]

namespace ModularPolynomialData export _root_.ModularCurve.ModularPolynomialData (natDegree_eq Φ evalSymm_of_prime) end ModularPolynomialData
open scoped ModularCurve.ModularPolynomialData in
theorem ModularPolynomialData.natDegree_coeff_le' (p : ℕ) [Fact p.Prime]
    (data : ModularPolynomialData p) (k : ℕ) : (data.Φ.coeff k).natDegree ≤ p + 1 := by
  have hsymm := swapBivar_eq_of_evalSymm (ModularPolynomialData.evalSymm_of_prime p data)
  have hdeg : data.Φ.natDegree = p + 1 := by
    rw [data.natDegree_eq, dedekindPsi_prime p]
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro a ha
  rw [← hsymm, coeff_coeff_swapBivar]
  have : data.Φ.coeff a = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hdeg]; exact_mod_cast ha)
  rw [this, Polynomial.coeff_zero]

end ModularCurve

theorem sourceTheorem (p : ℕ) [Fact p.Prime]
    (data : ModularPolynomialData p) (k : ℕ) : (data.Φ.coeff k).natDegree ≤ p + 1 :=
  ModularCurve.ModularPolynomialData.natDegree_coeff_le' p data k

alias _root_.ModularCurve.ModularPolynomialData.natDegree_coeff_le := sourceTheorem
#print axioms _root_.ModularCurve.ModularPolynomialData.natDegree_coeff_le

