/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/

module

public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialAnalyticCoefficients
public import IntervalsTuran.OriginalProof.Section2.LevelOneLaurentJPrinciple
public import IntervalsTuran.OriginalProof.Section2.ModularCosetPolynomial
public import IntervalsTuran.OriginalProof.Section2.JFullModularInvariance
public import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Basic
public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.Tactic

@[expose] public section

namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialAnalyticDescent.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.ModularPolynomialAnalyticDescent.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.ModularPolynomialAnalyticDescent.Source
open _root_.ModularCurve

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Complex Filter Topology Function Polynomial
open scoped MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

namespace ModularCurve
export _root_.ModularCurve (jq PhiGen.PhiGenDescends PhiGen.PhiGenDescends.hasSum_cosetPoly_coeff mem_adjoin_jq_of_hasSum_of_slash_invariant cosetPoly_smul E4_cube_div_discriminant_smul)
open _root_.ModularCurve

section JT

def jt (τ : ℍ) : ℂ := ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ

lemma jt_smul (γ : SL(2, ℤ)) (τ : ℍ) : jt (γ • τ) = jt τ :=
  ModularCurve.E4_cube_div_discriminant_smul γ τ

end JT

end ModularCurve

open _root_.ModularCurve _root_.IntervalsTuran.OriginalProof.Section2.ModularPolynomialAnalyticDescent.Source.ModularCurve ModularCurve.PhiGen in
theorem sourceTheorem (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)] (ζ : (CyclotomicField ℓ ℚ)ˣ) (hζ : IsPrimitiveRoot (ζ : CyclotomicField ℓ ℚ) ℓ) (c : ℕ → LaurentSeries ℚ) (hc : PhiGenDescends ℓ ζ c) (k : ℕ) : c k ∈ Algebra.adjoin ℚ {jq} := by
  refine ModularCurve.mem_adjoin_jq_of_hasSum_of_slash_invariant (c k) _
    (ModularCurve.PhiGen.PhiGenDescends.hasSum_cosetPoly_coeff ℓ ζ hζ c hc k) fun γ τ => ?_
  exact congrArg (fun p : Polynomial ℂ => p.coeff k)
    (ModularCurve.cosetPoly_smul ℓ hℓ.out ModularCurve.jt ModularCurve.jt_smul γ τ)

end

alias _root_.ModularCurve.PhiGen.mem_adjoin_jq_of_phiGenDescends := sourceTheorem
#print axioms _root_.ModularCurve.PhiGen.mem_adjoin_jq_of_phiGenDescends

