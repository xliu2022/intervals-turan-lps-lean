/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PrimeModularPolynomial
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.PrimeModularFunctionFieldDegree.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.PrimeModularFunctionFieldDegree.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.PrimeModularFunctionFieldDegree.Source
open _root_.ModularCurve

noncomputable section

open Polynomial IntermediateField

namespace ModularCurve
export _root_.ModularCurve (jq jqN dedekindPsi ModularPolynomialData algebraMap_comp_evalAtJGen ModularPolynomialData.toAdjoin PhiIrreducible exists_phiIrreducible_evalSymm dedekindPsi_prime)
open _root_.ModularCurve

variable {N : ℕ} [NeZero N]

theorem aeval_jqN_toAdjoin (data : ModularPolynomialData N) : Polynomial.aeval (jqN N) data.toAdjoin = 0 := by
  rw [ModularPolynomialData.toAdjoin, Polynomial.aeval_def, Polynomial.eval₂_map, algebraMap_comp_evalAtJGen]
  exact data.eval_eq_zero

theorem minpoly_jqN_eq_toAdjoin (data : ModularPolynomialData N) (h : PhiIrreducible data) :
    minpoly ℚ⟮jq⟯ (jqN N) = data.toAdjoin :=
  (minpoly.eq_of_irreducible_of_monic h (aeval_jqN_toAdjoin data) data.toAdjoin_monic).symm

theorem finrank_adjoin_jqN_eq (data : ModularPolynomialData N) (h : PhiIrreducible data) :
    Module.finrank ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN N⟯ = dedekindPsi N := by
  have hint : IsIntegral ℚ⟮jq⟯ (jqN N) := ⟨data.toAdjoin, data.toAdjoin_monic, by
    rw [← Polynomial.aeval_def]; exact aeval_jqN_toAdjoin data⟩
  rw [IntermediateField.adjoin.finrank hint, minpoly_jqN_eq_toAdjoin data h, ModularPolynomialData.toAdjoin,
    data.monic.natDegree_map, data.natDegree_eq]

private theorem finrank_adjoin_jqN_eq_of_prime (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)] :
    Module.finrank ℚ⟮jq⟯ ℚ⟮jq⟯⟮jqN ℓ⟯ = ℓ + 1 := by
  obtain ⟨data, hirr, -⟩ := exists_phiIrreducible_evalSymm ℓ
  rw [finrank_adjoin_jqN_eq data hirr, dedekindPsi_prime ℓ]

end ModularCurve

end

set_option pp.universes true in
#check @ModularCurve.finrank_adjoin_jqN_eq

open _root_.ModularCurve _root_.IntervalsTuran.OriginalProof.Section2.PrimeModularFunctionFieldDegree.Source.ModularCurve ModularCurve.PhiGen in

theorem sourceTheorem (ℓ : ℕ) [hℓ : Fact (Nat.Prime ℓ)] : Module.finrank (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ))) (IntermediateField.adjoin (IntermediateField.adjoin ℚ ({jq} : Set (LaurentSeries ℚ))) ({jqN ℓ} : Set (LaurentSeries ℚ))) = ℓ + 1 :=
  ModularCurve.finrank_adjoin_jqN_eq_of_prime ℓ

#print axioms sourceTheorem

alias _root_.ModularCurve.finrank_adjoin_jqN_eq_of_prime := sourceTheorem
#print axioms _root_.ModularCurve.finrank_adjoin_jqN_eq_of_prime

