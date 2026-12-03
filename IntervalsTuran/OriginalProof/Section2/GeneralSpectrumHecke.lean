module

public import IntervalsTuran.OriginalProof.Section2.LPSFromCurvePicardExistenceAndDegree
public import IntervalsTuran.OriginalProof.Section2.CurvePicardExistenceAndDegreeOverClosedField

/-! The weight-two bound at an arbitrary good prime for levels divisible by four. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.GeneralLPS

open ModularCurve.ResidualCurve

/-- The genuine Hecke operator on the full weight-two cusp space has all
real eigenvalues in the Ramanujan interval. The geometric hypotheses of
the reduction are discharged by the Picard and degree theorems. -/
theorem weightTwoHeckeBound (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hp : 5 ≤ p) (hcop : p.Coprime M) (hfour : 4 ∣ M) :
    LPS.CuspHeckeEigenvalueBound M p hcop := by
  apply LPS.cuspHeckeEigenvalueBound_of_geometric_kernel_counts M p hp hcop hfour
  apply LPS.geometric_kernel_counts_of_picard_model
  apply exists_place_picardPresentation_of_existence_and_degree M ⊤ p
  intro A _
  letI : IsAlgClosed (IsLocalRing.ResidueField A) := ValuationSubring.isAlgClosed_residueField A
  intro C c hproper hsmooth hintegral s
  exact @curvePicardExistenceAndDegree_of_abelian_endomorphism_degrees
    (IsLocalRing.ResidueField A) _ _
    (@abelianEndomorphismDegreeLaws_of_isAlgClosed (IsLocalRing.ResidueField A) _ _)
    C c hproper hsmooth hintegral s

end IntervalsTuran.OriginalProof.Section2.GeneralLPS

#print axioms IntervalsTuran.OriginalProof.Section2.GeneralLPS.weightTwoHeckeBound
