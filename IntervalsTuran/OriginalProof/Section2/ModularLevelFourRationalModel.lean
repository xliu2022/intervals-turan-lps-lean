/- Degree bound and transcendence of the explicit rational level-four j map. -/
module
public import IntervalsTuran.OriginalProof.Section2.ModularLevelFourRationalIdentities
public import IntervalsTuran.OriginalProof.Section2.RationalFunctionDegreeBound
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
open Polynomial IntermediateField
namespace ModularCurve.LevelFour
variable (K : Type*) [Field K]

def numerator : K[X] := 16 * (X ^ 2 + 14 * X + 1) ^ 3
def denominator : K[X] := X * (X - 1) ^ 4

theorem denominator_monic : (denominator K).Monic := by
  unfold denominator
  monicity!

theorem denominator_natDegree : (denominator K).natDegree = 5 := by
  unfold denominator
  compute_degree!

theorem sixteen_ne_zero (h2 : (2 : K) ≠ 0) : (16 : K) ≠ 0 := by
  convert pow_ne_zero 4 h2 using 1 <;> norm_num

theorem numerator_natDegree (h2 : (2 : K) ≠ 0) : (numerator K).natDegree = 6 := by
  have h16 := sixteen_ne_zero K h2
  unfold numerator
  compute_degree!

theorem numerator_ne_zero (h2 : (2 : K) ≠ 0) : numerator K ≠ 0 := by
  intro h
  have hdeg := numerator_natDegree K h2
  rw [h, natDegree_zero] at hdeg
  omega

theorem jZero_X_eq :
    jZero (RatFunc.X : RatFunc K) =
      algebraMap K[X] (RatFunc K) (numerator K) /
        algebraMap K[X] (RatFunc K) (denominator K) := by
  simp [numerator, denominator, jZero, map_ofNat, RatFunc.algebraMap_X]

theorem transcendental_jZero_X (h2 : (2 : K) ≠ 0) :
    Transcendental K (jZero (RatFunc.X : RatFunc K)) := by
  rw [jZero_X_eq]
  apply RatFunc.transcendental_div_of_natDegree_lt _ _ (denominator_monic K).ne_zero
  rw [denominator_natDegree, numerator_natDegree K h2]
  decide

theorem finrank_jZero_X_le (h2 : (2 : K) ≠ 0) :
    Module.finrank K⟮jZero (RatFunc.X : RatFunc K)⟯ (RatFunc K) ≤ 6 := by
  rw [jZero_X_eq]
  have h := RatFunc.finrank_div_le_max_natDegree (numerator K) (denominator K)
    (numerator_ne_zero K h2) (denominator_monic K).ne_zero
  simpa [numerator_natDegree K h2, denominator_natDegree] using h

theorem finite_jZero_X (h2 : (2 : K) ≠ 0) :
    FiniteDimensional K⟮jZero (RatFunc.X : RatFunc K)⟯ (RatFunc K) := by
  apply Module.finite_of_finrank_pos
  rw [RatFunc.finrank_eq_max_natDegree]
  by_contra h
  have hnum : (jZero (RatFunc.X : RatFunc K)).num.natDegree = 0 := by omega
  have hden : (jZero (RatFunc.X : RatFunc K)).denom.natDegree = 0 := by omega
  obtain ⟨c, hc⟩ := (RatFunc.eq_C_iff (jZero (RatFunc.X : RatFunc K))).mpr ⟨hnum, hden⟩
  apply transcendental_jZero_X K h2
  rw [hc]
  exact isAlgebraic_algebraMap c

theorem X_sub_one_ne_zero : (RatFunc.X : RatFunc K) - 1 ≠ 0 := by
  have h : (Polynomial.X - 1 : K[X]) ≠ 0 := (monic_X_sub_C (1 : K)).ne_zero
  simpa using RatFunc.algebraMap_ne_zero (K := K) h

theorem fourValue_model :
    fourValue (jZero (RatFunc.X : RatFunc K)) (jTwo (RatFunc.X : RatFunc K)) = 0 :=
  fourValue_jZero_jTwo _ RatFunc.X_ne_zero (X_sub_one_ne_zero K)

end ModularCurve.LevelFour
#print axioms ModularCurve.LevelFour.transcendental_jZero_X
#print axioms ModularCurve.LevelFour.finrank_jZero_X_le
