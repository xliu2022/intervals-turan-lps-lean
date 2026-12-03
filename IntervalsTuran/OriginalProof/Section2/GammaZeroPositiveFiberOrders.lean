/- Actual positive j-fibre multiplicities when the level is divisible by four.
The explicit level-four model maps into the original q-expansion field. -/
module
public import IntervalsTuran.OriginalProof.Section2.ModularLevelFourInclusion
public import IntervalsTuran.OriginalProof.Section2.ModularLevelFourRationalOrders
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option synthInstance.maxHeartbeats 50000
noncomputable section
open IntermediateField
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace ModularCurve.LevelFour
variable (K : Type*) [Field K] [IsAlgClosed K]

theorem three_dvd_ord_of_four_le (h2 : (2 : K) ≠ 0)
    (E : IntermediateField K (LaurentSeries K))
    (hE : modularFunctionFieldFullC K 4 ≤ E)
    (j : E) (hj : (j : LaurentSeries K) = jqModC K)
    (P : Place K E) (hpos : 0 < P.ord j) : (3 : ℤ) ∣ P.ord j := by
  obtain ⟨ι, hι⟩ := exists_model_map K h2 E hE j hj
  rw [← hι] at hpos ⊢
  apply Place.dvd_ord_map_of_dvd_ord_pos ι P _ 3 hpos
  intro w hw
  exact three_dvd_ord_jZero_of_pos K h2 w hw

theorem two_dvd_ord_sub_of_four_le (h2 : (2 : K) ≠ 0)
    (E : IntermediateField K (LaurentSeries K))
    (hE : modularFunctionFieldFullC K 4 ≤ E)
    (j : E) (hj : (j : LaurentSeries K) = jqModC K)
    (P : Place K E) (hpos : 0 < P.ord (j - algebraMap K E 1728)) :
    (2 : ℤ) ∣ P.ord (j - algebraMap K E 1728) := by
  obtain ⟨ι, hι⟩ := exists_model_map K h2 E hE j hj
  have hιc : ι (jZero (RatFunc.X : RatFunc K) - 1728) = j - algebraMap K E 1728 := by
    simp only [map_sub, map_ofNat, hι]
  rw [← hιc] at hpos ⊢
  apply Place.dvd_ord_map_of_dvd_ord_pos ι P _ 2 hpos
  intro w hw
  exact two_dvd_ord_jZero_sub_1728_of_pos K h2 w hw

variable (N : ℕ) [NeZero N] (h4N : 4 ∣ N)
include h4N
local notation "FF" => qExpFunctionFieldC K (CongruenceSubgroup.Gamma0 N)

theorem gammaZero_three_dvd_ord_j (h2 : (2 : K) ≠ 0)
    (j : FF) (hj : (j : LaurentSeries K) = jqModC K)
    (P : Place K FF) (hpos : 0 < P.ord j) : (3 : ℤ) ∣ P.ord j :=
  three_dvd_ord_of_four_le K h2 _
    ((full_degeneracyC_le K h4N).trans (GammaZeroReductionDegree.full_le_qExp K N))
    j hj P hpos

theorem gammaZero_two_dvd_ord_j_sub (h2 : (2 : K) ≠ 0)
    (j : FF) (hj : (j : LaurentSeries K) = jqModC K)
    (P : Place K FF) (hpos : 0 < P.ord (j - algebraMap K FF 1728)) :
    (2 : ℤ) ∣ P.ord (j - algebraMap K FF 1728) :=
  two_dvd_ord_sub_of_four_le K h2 _
    ((full_degeneracyC_le K h4N).trans (GammaZeroReductionDegree.full_le_qExp K N))
    j hj P hpos

theorem gammaZero_three_le_ord_j (h2 : (2 : K) ≠ 0)
    (j : FF) (hj : (j : LaurentSeries K) = jqModC K)
    (P : Place K FF) (hpos : 0 < P.ord j) : 3 ≤ P.ord j :=
  Int.le_of_dvd hpos (gammaZero_three_dvd_ord_j K N h4N h2 j hj P hpos)

theorem gammaZero_two_le_ord_j_sub (h2 : (2 : K) ≠ 0)
    (j : FF) (hj : (j : LaurentSeries K) = jqModC K)
    (P : Place K FF) (hpos : 0 < P.ord (j - algebraMap K FF 1728)) :
    2 ≤ P.ord (j - algebraMap K FF 1728) :=
  Int.le_of_dvd hpos (gammaZero_two_dvd_ord_j_sub K N h4N h2 j hj P hpos)

end ModularCurve.LevelFour
#print axioms ModularCurve.LevelFour.gammaZero_three_dvd_ord_j
#print axioms ModularCurve.LevelFour.gammaZero_two_dvd_ord_j_sub
