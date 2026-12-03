/- The explicit rational model maps into every q-expansion field containing level four. -/
module
public import IntervalsTuran.OriginalProof.Section2.ModularLevelFourEquivalence
public import IntervalsTuran.OriginalProof.Section2.GammaZeroReductionDegree
public import IntervalsTuran.OriginalProof.Section2.PlacePullbackPositiveOrder
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000
noncomputable section
open IntermediateField
namespace ModularCurve.LevelFour
variable (K : Type*) [Field K] [IsAlgClosed K]

theorem exists_model_map (h2 : (2 : K) ≠ 0)
    (E : IntermediateField K (LaurentSeries K))
    (hE : modularFunctionFieldFullC K 4 ≤ E)
    (j : E) (hj : (j : LaurentSeries K) = jqModC K) :
    ∃ ι : RatFunc K →ₐ[K] E, ι (jZero (RatFunc.X : RatFunc K)) = j := by
  obtain ⟨e, he, -⟩ := exists_actual_model K h2
  let ι := (IntermediateField.inclusion hE).comp e.symm.toAlgHom
  refine ⟨ι, ?_⟩
  change IntermediateField.inclusion hE (e.symm (jZero (RatFunc.X : RatFunc K))) = j
  rw [← he, e.symm_apply_apply]
  apply Subtype.ext
  exact hj.symm

theorem exists_model_map_gammaZero (h2 : (2 : K) ≠ 0)
    (N : ℕ) [NeZero N] (h4N : 4 ∣ N)
    (j : qExpFunctionFieldC K (CongruenceSubgroup.Gamma0 N))
    (hj : (j : LaurentSeries K) = jqModC K) :
    ∃ ι : RatFunc K →ₐ[K] qExpFunctionFieldC K (CongruenceSubgroup.Gamma0 N),
      ι (jZero (RatFunc.X : RatFunc K)) = j := by
  apply exists_model_map K h2 _ _ j hj
  exact (full_degeneracyC_le K h4N).trans (GammaZeroReductionDegree.full_le_qExp K N)

end ModularCurve.LevelFour
#print axioms ModularCurve.LevelFour.exists_model_map_gammaZero
