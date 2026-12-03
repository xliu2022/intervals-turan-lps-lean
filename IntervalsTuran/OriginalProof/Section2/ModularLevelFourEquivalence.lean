/- An actual constant-preserving isomorphism from the level-four modular field
to its rational model, with the j and j(4z) images specified. -/
module
public import IntervalsTuran.OriginalProof.Section2.ModularLevelFourFunctionField
public import IntervalsTuran.OriginalProof.Section2.ModularLevelFourRationalModel
public import IntervalsTuran.OriginalProof.Section2.SimpleExtensionModelEquivalence
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 60000
noncomputable section
open Polynomial IntermediateField
namespace ModularCurve.LevelFour
variable (K : Type*) [Field K]

local instance (N : ℕ) : Algebra K (modularFunctionFieldFullC K N) :=
  (modularFunctionFieldFullC K N).toSubalgebra.algebra

def jBaseEquiv (h2 : (2 : K) ≠ 0) :
    K⟮jqModC K⟯ ≃ₐ[K] K⟮jZero (RatFunc.X : RatFunc K)⟯ :=
  (RatFunc.algEquivOfTranscendental (jqModC K) (transcendental_jqModC K)).symm.trans
    (RatFunc.algEquivOfTranscendental (jZero (RatFunc.X : RatFunc K))
      (transcendental_jZero_X K h2))

theorem jBaseEquiv_gen (h2 : (2 : K) ≠ 0) :
    jBaseEquiv K h2 (AdjoinSimple.gen K (jqModC K)) =
      AdjoinSimple.gen K (jZero (RatFunc.X : RatFunc K)) := by
  let eA := RatFunc.algEquivOfTranscendental (jqModC K) (transcendental_jqModC K)
  let eB := RatFunc.algEquivOfTranscendental (jZero (RatFunc.X : RatFunc K))
    (transcendental_jZero_X K h2)
  have hA : eA (RatFunc.X : RatFunc K) = AdjoinSimple.gen K (jqModC K) := by
    apply Subtype.ext
    exact RatFunc.algEquivOfTranscendental_X _ _
  change eB (eA.symm (AdjoinSimple.gen K (jqModC K))) = _
  rw [← hA, eA.symm_apply_apply]
  apply Subtype.ext
  exact RatFunc.algEquivOfTranscendental_X _ _

def jFullFour : modularFunctionFieldFullC K 4 := ⟨jqModC K, jqModC_mem_full K 4⟩
def jFourFull : modularFunctionFieldFullC K 4 := ⟨jqNModC K 4, jqModCd_mem_full K 4 dvd_rfl⟩

theorem exists_actual_model [IsAlgClosed K] (h2 : (2 : K) ≠ 0) :
    ∃ e : modularFunctionFieldFullC K 4 ≃ₐ[K] RatFunc K,
      e (jFullFour K) = jZero (RatFunc.X : RatFunc K) ∧
      e (jFourFull K) = jTwo (RatFunc.X : RatFunc K) := by
  let J := K⟮jqModC K⟯
  let J' := K⟮jZero (RatFunc.X : RatFunc K)⟯
  letI : FiniteDimensional J' (RatFunc K) := finite_jZero_X K h2
  have hroot : (minpoly J (jqNModC K 4)).eval₂
      ((algebraMap J' (RatFunc K)).comp (jBaseEquiv K h2).toRingHom)
      (jTwo (RatFunc.X : RatFunc K)) = 0 := by
    rw [minpoly_jqFour K h2, ← Polynomial.eval_map, map_fourPolynomial,
      fourPolynomial_eval]
    change fourValue
      (algebraMap J' (RatFunc K) (jBaseEquiv K h2 (AdjoinSimple.gen K (jqModC K))))
      (jTwo (RatFunc.X : RatFunc K)) = 0
    rw [jBaseEquiv_gen]
    exact fourValue_model K
  have hdeg : Module.finrank J' (RatFunc K) ≤ Module.finrank J J⟮jqNModC K 4⟯ := by
    rw [finrank_four K h2]
    exact finrank_jZero_X_le K h2
  obtain ⟨e, hbase, hgen⟩ := IntermediateField.exists_model_equiv J J'
    (jBaseEquiv K h2) (jqNModC K 4) (jTwo (RatFunc.X : RatFunc K))
    (isIntegral_jqFour K) hroot hdeg
  have hFull : modularFunctionFieldFullC K 4 = (J⟮jqNModC K 4⟯).restrictScalars K := by
    rw [← (fullPackage_of_isAlgClosed K 4 (four_ne_zero K h2)).2]
    exact (adjoin_simple_adjoin_simple K (jqModC K) (jqNModC K 4)).symm
  refine ⟨(IntermediateField.equivOfEq hFull).trans e, ?_, ?_⟩
  · change e (algebraMap J J⟮jqNModC K 4⟯ (AdjoinSimple.gen K (jqModC K))) = _
    rw [hbase, jBaseEquiv_gen]
    rfl
  · exact hgen

end ModularCurve.LevelFour
#print axioms ModularCurve.LevelFour.exists_actual_model
