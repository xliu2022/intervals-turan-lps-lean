/-
A smooth proper pointed model of the actual residual modular function field.
The function field and its places are the carriers used by the Picard
Frobenius, so the point is available to the relative Picard construction.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionResidualCurve
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 800000
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped MatrixGroups
namespace ModularCurve.ResidualCurve

variable (A : ValuationSubring (AlgebraicClosure ℚ)) (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ)
local notation "k" => IsLocalRing.ResidueField A
local notation "F" => xHFunctionFieldC k M H
local instance residualModelAlgebra : Algebra k F := (xHFunctionFieldC k M H).toSubalgebra.algebra

/-- A specified place of the residual modular field becomes a rational point
of a smooth proper integral curve with this same function field. -/
theorem gammaH_exists_curveModel_point_of_place
    (v : IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place k F) :
    letI : IsAlgClosed k := ValuationSubring.isAlgClosed_residueField A
    ∃ (C : _root_.AlgebraicCurve.CurveModel k F)
      (s : {s : Spec (CommRingCat.of k) ⟶ C.C // s ≫ C.toBase = 𝟙 _}),
      C.pointEquivPlace s = v := by
  letI : IsAlgClosed k := ValuationSubring.isAlgClosed_residueField A
  obtain ⟨C⟩ := _root_.AlgebraicCurve.CurveModel.nonempty_of_perfectField k F
    (gammaH_finite_transcendental A M H)
  exact ⟨C, C.pointEquivPlace.symm v, C.pointEquivPlace.apply_symm_apply v⟩

/-- In particular the construction needs no chosen place as an input. -/
theorem gammaH_exists_pointed_curveModel :
    ∃ C : _root_.AlgebraicCurve.CurveModel k F,
      Nonempty {s : Spec (CommRingCat.of k) ⟶ C.C // s ≫ C.toBase = 𝟙 _} := by
  obtain ⟨v⟩ := gammaH_nonempty_place A M H
  obtain ⟨C, s, _⟩ := gammaH_exists_curveModel_point_of_place A M H v
  exact ⟨C, ⟨s⟩⟩

end ModularCurve.ResidualCurve

#print axioms ModularCurve.ResidualCurve.gammaH_exists_curveModel_point_of_place
#print axioms ModularCurve.ResidualCurve.gammaH_exists_pointed_curveModel
