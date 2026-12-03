/- The actual pole divisor and its degree for arbitrary parameters, including inseparable ones. -/
module
public import IntervalsTuran.OriginalProof.Section2.PoleDivisorDegree
public import IntervalsTuran.OriginalProof.Section2.RegularProlongationIntegralClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped IntermediateField
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]

theorem exists_poleDivisor_of_transcendental
    (x : F) (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F] :
    ∃ D : Divisor K F, ∀ P, D P = max 0 (-P.ord x) := by
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  obtain ⟨D, hD, -⟩ := RegularProlongation.CbPrime.exists_poleDivisor
    (K := K) (x := x) (fun h => hx (h ▸ isAlgebraic_zero))
  exact ⟨D, hD⟩

theorem degree_poleDivisor_eq_finrank_adjoin_of_isAlgClosed_of_transcendental
    (x : F) (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]
    (D : Divisor K F) (hD : ∀ P, D P = max 0 (-P.ord x)) :
    D.degree = (Module.finrank K⟮x⟯ F : ℤ) := by
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  haveI : Nonempty (Place K F) := exists_place_of_perfectField_of_transcendental hx inferInstance
  haveI : FiniteDimensional K (LSpace (0 : Divisor K F)) := finiteDimensional_lSpace _
  exact Divisor.degree_eq_finrank_adjoin_of_eq_max_neg_ord x hx D hD

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
