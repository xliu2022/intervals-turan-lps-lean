/-
The two standard geometric inputs suffice at the residual coefficient field.
The place above 137, pointed curve, point-group comparison, Frobenius count
and final graph conclusions are all supplied by the project.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSFromPicardModels
public import IntervalsTuran.OriginalProof.Section2.GammaHPicardFromGeometricTheorems

@[expose] public section

set_option autoImplicit false
noncomputable section
open ModularCurve.ResidualCurve
namespace IntervalsTuran.OriginalProof.Section2.LPS

local instance : Fact (Nat.Prime 137) := ⟨by decide⟩
local instance (q : ℕ) [Fact q.Prime] : NeZero ((4 * q) ^ 2) := ⟨localCuspLevel_ne_zero q⟩

/-- The curve Picard representability and degree theorems give the fixed-137
spectral bound and generation. The two geometric conclusions are packaged
in `CurvePicardExistenceAndDegree`. -/
theorem cayley_spectral_and_generation_of_curve_picard_existence_and_degree
    (q : ℕ) [Fact q.Prime] (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q)
    (geometry : ∀ A : ValuationSubring (AlgebraicClosure ℚ), A.LiesOverPrime 137 →
      CurvePicardExistenceAndDegree (IsLocalRing.ResidueField A)) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ :=
  cayley_spectral_and_generation_of_picard_model q hq hq4 D
    (exists_place_picardPresentation_of_existence_and_degree ((4*q)^2) ⊤ 137 geometry)

end IntervalsTuran.OriginalProof.Section2.LPS
#print axioms IntervalsTuran.OriginalProof.Section2.LPS.cayley_spectral_and_generation_of_curve_picard_existence_and_degree
