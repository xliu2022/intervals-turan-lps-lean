/- The explicit degree-six polynomial is the actual j(4z) minimal polynomial. -/
module
public import IntervalsTuran.OriginalProof.Section2.ExplicitPrimeTwoModularPolynomial
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialEvalExpansion
public import IntervalsTuran.OriginalProof.Section2.ModularFullGenerationClosed
public import IntervalsTuran.OriginalProof.Section2.ModularLevelFourRationalIdentities
public import IntervalsTuran.OriginalProof.Section2.LaurentExpansionOrder
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 50000
noncomputable section
namespace ModularCurve.LevelFour
open Polynomial IntermediateField
variable (K : Type*) [Field K]

theorem twoValue_jqN (d : ℕ) [NeZero d] :
    twoValue (jqNModC K d) (jqNModC K (d * 2)) = 0 := by
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  obtain ⟨data, -, -⟩ := exists_phiIrreducible_evalSymm 2
  have h := data.eval_jqNModC_mul_eq_zero K d
  rw [data.phi_eq_phiTwo] at h
  have he : (aeval (R := ℤ) (jqNModC K d)).toRingHom =
      eval₂RingHom (Int.castRingHom (LaurentSeries K)) (jqNModC K d) := by
    refine Polynomial.ringHom_ext' (RingHom.ext_int _ _) ?_
    simp
  rw [he, phiTwo_eval] at h
  exact h

theorem jqFour_ne_jq : jqNModC K 4 ≠ jqModC K := by
  intro h
  have ho := congrArg HahnSeries.order h
  rw [jqNModC, order_qExpand, order_jqModC] at ho
  norm_num at ho

theorem fourValue_jq : fourValue (jqModC K) (jqNModC K 4) = 0 := by
  apply fourValue_eq_zero (b := jqNModC K 2)
  · simpa only [jqNModC_one, one_mul] using twoValue_jqN K 1
  · simpa only [show 2 * 2 = 4 from rfl] using twoValue_jqN K 2
  · exact jqFour_ne_jq K

theorem dedekindPsi_four : dedekindPsi 4 = 6 := by
  simpa using dedekindPsi_prime_pow 2 2 (by decide) (by decide)

theorem four_ne_zero (h2 : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  convert pow_ne_zero 2 h2 using 1 <;> norm_num

theorem finrank_four [IsAlgClosed K] (h2 : (2 : K) ≠ 0) :
    Module.finrank K⟮jqModC K⟯ K⟮jqModC K⟯⟮jqNModC K 4⟯ = 6 := by
  rw [(fullPackage_of_isAlgClosed K 4 (four_ne_zero K h2)).1, dedekindPsi_four]

theorem fourPolynomial_aeval_jqFour :
    aeval (jqNModC K 4) (fourPolynomial (AdjoinSimple.gen K (jqModC K))) = 0 := by
  rw [fourPolynomial_aeval]
  exact fourValue_jq K

theorem isIntegral_jqFour : IsIntegral K⟮jqModC K⟯ (jqNModC K 4) :=
  ⟨fourPolynomial (AdjoinSimple.gen K (jqModC K)), fourPolynomial_monic _,
    fourPolynomial_aeval_jqFour K⟩

theorem minpoly_jqFour [IsAlgClosed K] (h2 : (2 : K) ≠ 0) :
    minpoly K⟮jqModC K⟯ (jqNModC K 4) =
      fourPolynomial (AdjoinSimple.gen K (jqModC K)) := by
  have hi := isIntegral_jqFour K
  have hd : (minpoly K⟮jqModC K⟯ (jqNModC K 4)).natDegree = 6 := by
    rw [← IntermediateField.adjoin.finrank hi]
    exact finrank_four K h2
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi)
    (fourPolynomial_monic _) (minpoly.dvd _ _ (fourPolynomial_aeval_jqFour K))
  rw [fourPolynomial_natDegree, hd]

end ModularCurve.LevelFour
#print axioms ModularCurve.LevelFour.twoValue_jqN
#print axioms ModularCurve.LevelFour.minpoly_jqFour
