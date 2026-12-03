/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PrimeModularFunctionFieldDegree
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialPoleBounds
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Tactic

@[expose] public section
namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomialUniqueness.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomialUniqueness.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomialUniqueness.Source
open _root_.ModularCurve

noncomputable section

open _root_.ModularCurve IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomialUniqueness.Source.ModularCurve ModularCurve.PhiGen
open scoped IntermediateField

namespace ModularCurve
export _root_.ModularCurve (jq jqN dedekindPsi ModularPolynomialData evalAtJGen algebraMap_comp_evalAtJGen ModularPolynomialData.toAdjoin PhiIrreducible finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime exists_phiIrreducible_evalSymm)
namespace W1
open _root_.ModularCurve

theorem evalAtJGen_injective : Function.Injective evalAtJGen := by
  have h : Function.Injective ((algebraMap ℚ⟮jq⟯ (LaurentSeries ℚ)) ∘ evalAtJGen) := by
    rw [← RingHom.coe_comp, algebraMap_comp_evalAtJGen]; exact evalAtJ_injective
  exact h.of_comp

theorem aeval_jqN_toAdjoin {N : ℕ} [NeZero N] (data : ModularPolynomialData N) :
    Polynomial.aeval (jqN N) data.toAdjoin = 0 := by
  rw [ModularPolynomialData.toAdjoin, Polynomial.aeval_def, Polynomial.eval₂_map, algebraMap_comp_evalAtJGen]
  exact data.eval_eq_zero

theorem natDegree_toAdjoin {N : ℕ} [NeZero N] (data : ModularPolynomialData N) :
    data.toAdjoin.natDegree = dedekindPsi N := by
  rw [ModularPolynomialData.toAdjoin, data.monic.natDegree_map, data.natDegree_eq]

theorem toAdjoin_eq_minpoly (p : ℕ) [hp : Fact p.Prime] (data : ModularPolynomialData p) :
    data.toAdjoin = minpoly ℚ⟮jq⟯ (jqN p) := by
  have hint : IsIntegral ℚ⟮jq⟯ (jqN p) := ⟨data.toAdjoin, data.toAdjoin_monic, by
    simpa [Polynomial.aeval_def] using aeval_jqN_toAdjoin data⟩
  have hdeg : (minpoly ℚ⟮jq⟯ (jqN p)).natDegree = p + 1 := by
    rw [← IntermediateField.adjoin.finrank hint]
    exact finrank_adjoin_jqN_eq_of_prime p
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) data.toAdjoin_monic
    (minpoly.dvd _ _ (aeval_jqN_toAdjoin data)) ?_
  rw [hdeg, natDegree_toAdjoin, dedekindPsi_prime p]

end ModularCurve.W1

namespace ModularCurve export _root_.ModularCurve (jq jqN dedekindPsi ModularPolynomialData evalAtJGen algebraMap_comp_evalAtJGen ModularPolynomialData.toAdjoin PhiIrreducible finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime exists_phiIrreducible_evalSymm) namespace ModularPolynomialData export _root_.ModularCurve.ModularPolynomialData (toAdjoin toAdjoin_monic monic eval_eq_zero natDegree_eq Φ) end ModularCurve.ModularPolynomialData
open scoped ModularCurve ModularCurve.ModularPolynomialData in
open _root_.IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomialUniqueness.Source.ModularCurve.W1 in
private theorem ModularCurve.ModularPolynomialData.eq_of_prime (p : ℕ) [hp : Fact (Nat.Prime p)] (d d' : ModularPolynomialData p) : d = d' := by
  have h : d.Φ = d'.Φ := by
    apply Polynomial.map_injective evalAtJGen evalAtJGen_injective
    change d.toAdjoin = d'.toAdjoin
    rw [toAdjoin_eq_minpoly, toAdjoin_eq_minpoly]
  cases d; cases d'
  cases h
  rfl

namespace ModularCurve export _root_.ModularCurve (jq jqN dedekindPsi ModularPolynomialData evalAtJGen algebraMap_comp_evalAtJGen ModularPolynomialData.toAdjoin PhiIrreducible finrank_adjoin_jqN_eq_of_prime dedekindPsi_prime exists_phiIrreducible_evalSymm) end ModularCurve
open scoped ModularCurve in
private theorem ModularCurve.phiIrreducible_of_prime (p : ℕ) [hp : Fact (Nat.Prime p)] (data : ModularPolynomialData p) : PhiIrreducible data := by
  obtain ⟨d₀, h, -⟩ := exists_phiIrreducible_evalSymm p
  rwa [ModularCurve.ModularPolynomialData.eq_of_prime p data d₀]

open _root_.ModularCurve _root_.IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomialUniqueness.Source.ModularCurve in

theorem sourceTheorem (p : ℕ) [hp : Fact (Nat.Prime p)] (d d' : ModularPolynomialData p) : d = d' :=
  ModularCurve.ModularPolynomialData.eq_of_prime p d d'

#print axioms sourceTheorem

alias _root_.ModularCurve.ModularPolynomialData.eq_of_prime := sourceTheorem
#print axioms _root_.ModularCurve.ModularPolynomialData.eq_of_prime


alias _root_.ModularCurve.phiIrreducible_of_prime := IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomialUniqueness.Source.ModularCurve.phiIrreducible_of_prime
#print axioms _root_.ModularCurve.phiIrreducible_of_prime
