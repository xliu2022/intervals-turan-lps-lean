module

public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_SmoothProperCurveBase
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_exists_isAffineOpen_forall_mem_of_finset
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_exists_isAffineOpen_sup_eq_top
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_geometricallyIntegral_of_isAlgClosed
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_bijective_sections
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_TwoAffineOpenCover_bijective_algebraMap_sections_baseChange_of_isReduced
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finrank_cechDiff_baseChange_of_isAlgClosed
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_TwoAffineOpenCover_finrank_ker_cechDiff_baseChange_eq_one

/-! The two-chart computation of the cohomology of a smooth proper curve gives
universal base change for its global regular functions. Effective descent of
rigidified line bundles then gives the Zariski sheaf property of the relative
Picard subfunctor of classes algebraically equivalent to zero. -/

@[expose] public section
noncomputable section

universe u
open CategoryTheory AlgebraicGeometry NeronModelInfra

namespace AlgebraicGeometry.RelPicard

/-- Zariski descent for the algebraic-equivalence-zero relative Picard functor of a
pointed smooth proper integral curve over an algebraically closed field. -/
theorem isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_isAlgClosed
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c) :
    Presieve.IsSheaf (Scheme.zariskiTopology.over (Spec (CommRingCat.of k)))
      (relSubPicPresheaf c ε (algEquivZeroCut c ε)) := by
  letI : GeometricallyIntegral c := geometricallyIntegral_of_isAlgClosed c
  obtain ⟨U, V, hU, hV, hUV, htop⟩ := AlgebraicCurve.exists_isAffineOpen_sup_eq_top c
    (AlgebraicCurve.exists_isAffineOpen_forall_mem_of_finset c)
  let cover : C.TwoAffineOpenCover := ⟨U, V, hU, hV, htop, hUV⟩
  obtain ⟨h₀, h₁, -⟩ := AlgebraicCurve.finite_H0_H1_structureSheaf_of_isAlgClosed cover c
  apply isSheaf_relSubPicPresheaf_algEquivZeroCut_zariski_of_bijective_sections k c ε
  intro A _ _
  apply cover.bijective_algebraMap_sections_baseChange_of_isReduced c ⟨h₀, h₁⟩ _ A
  intro K _ _
  apply cover.finrank_ker_cechDiff_baseChange_eq_one c _ _ K
  · intros
    infer_instance
  · intro L _ _ _
    exact (cover.finrank_cechDiff_baseChange_of_isAlgClosed c L).1

end AlgebraicGeometry.RelPicard
