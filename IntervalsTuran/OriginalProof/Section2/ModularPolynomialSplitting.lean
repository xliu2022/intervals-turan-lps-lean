/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialBasic
public import Mathlib.Tactic

@[expose] public section
namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialSplitting.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.ModularPolynomialSplitting.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialSplitting.Source
open _root_.ModularCurve

noncomputable section

open Polynomial

namespace ModularCurve
export _root_.ModularCurve (qExpand evalAtJ ModularPolynomialData coeffEmb)
open _root_.ModularCurve
namespace PhiGen
export _root_.ModularCurve.PhiGen (conj phiProd PhiGenDescends)
open _root_.ModularCurve.PhiGen

section Splitting

variable {K : Type*} [Field K] [Algebra ℚ K] {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)]
variable (ζ : Kˣ) {c : ℕ → LaurentSeries ℚ}

private theorem splits_of_coeff_evalAtJ_eq (hc : PhiGenDescends ℓ ζ c)
    (data : ModularPolynomialData ℓ)
    (hcoeff : ∀ k, evalAtJ (data.Φ.coeff k) = c k) :
    data.Φ.map (((coeffEmb K).comp (qExpand ℚ ℓ)).comp evalAtJ) = phiProd ℓ (conj ℓ ζ) := by
  refine Polynomial.ext fun k => ?_
  rw [Polynomial.coeff_map, RingHom.comp_apply, RingHom.comp_apply, hcoeff k, hc k]

end Splitting

end PhiGen
end ModularCurve

end

open _root_.ModularCurve _root_.IntervalsTuran.OriginalProof.Section2.ModularPolynomialSplitting.Source.ModularCurve _root_.ModularCurve.PhiGen _root_.IntervalsTuran.OriginalProof.Section2.ModularPolynomialSplitting.Source.ModularCurve.PhiGen in

theorem sourceTheorem {K : Type*} [Field K] [Algebra ℚ K] {ℓ : ℕ} [hℓ : Fact (Nat.Prime ℓ)] (ζ : Kˣ) {c : ℕ → LaurentSeries ℚ} (hc : PhiGenDescends ℓ ζ c) (data : ModularPolynomialData ℓ) (hcoeff : ∀ k, evalAtJ (data.Φ.coeff k) = c k) : data.Φ.map (((coeffEmb K).comp (qExpand ℚ ℓ)).comp evalAtJ) = phiProd ℓ (conj ℓ ζ) :=
  ModularCurve.PhiGen.splits_of_coeff_evalAtJ_eq ζ hc data hcoeff

#print axioms sourceTheorem

alias _root_.ModularCurve.PhiGen.splits_of_coeff_evalAtJ_eq := sourceTheorem
#print axioms _root_.ModularCurve.PhiGen.splits_of_coeff_evalAtJ_eq

