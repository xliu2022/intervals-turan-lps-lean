/-
Copyright (c) 2026 Xizhi Liu. Released under the Apache 2.0 license.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelPicardAlgEquivZeroGroupCut
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_exists_abelJacobi_of_representsRelSubPic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_RepresentsRelSubPic_nonempty_poincare_pullbackAlong_mul_iso
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_RepresentsRelSubPic_nonempty_poincare_pullbackAlong_one_iso
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelPicardAbelJacobiFamily

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open scoped CategoryTheory.MonObj
universe u

namespace AlgebraicGeometry.RelPicard

/-- The product of the Abel–Jacobi images of rational points represents the
line bundle of their sum minus the corresponding multiple of the base point. -/
theorem RepresentsRelSubPic.exists_point_poincare_iso_pointsSubBasepoint
    {k : Type u} [Field k] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of k)}
    [IsProper c] [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    {ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c}
    {J : RelativePic0Designation k c} (h : RepresentsRelSubPic c ε (algEquivZeroCut c ε) J)
    (Ps : List (SchemeHomOver (𝟙 (Spec (CommRingCat.of k))) c)) :
    ∃ a : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk J.toBase,
      Nonempty ((h.poincare.pullbackAlong ⟨a.left, Over.w a⟩).L ≅
        pointsSubBasepointModule (a := c) ε Ps) := by
  let hG : RepresentsRelSubPic c ε (algEquivZeroGroupCut c ε).toSubPicCondition J := h
  letI := hG.grpObj
  obtain ⟨aj, _, haj⟩ := exists_abelJacobi_of_representsRelSubPic k c ε J h
  induction Ps with
  | nil =>
      exact ⟨1, RepresentsRelSubPic.nonempty_poincare_pullbackAlong_one_iso hG
        (Over.mk (𝟙 (Spec (CommRingCat.of k))))⟩
  | cons x xs ih =>
      obtain ⟨a, ⟨ia⟩⟩ := ih
      have hx : (x.1 ≫ aj.1) ≫ J.toBase = 𝟙 _ :=
        (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) aj.2).trans x.2)
      let b : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ Over.mk J.toBase :=
        Over.homMk (x.1 ≫ aj.1) hx
      have hbase : RelEffCartierDiv.ofPoint c (𝟙 _ ≫ ε.1)
          ((Category.assoc _ _ _).trans ((congrArg (𝟙 _ ≫ ·) ε.2).trans (Category.comp_id _))) =
          RelEffCartierDiv.ofPoint c ε.1 ε.2 :=
        RelEffCartierDiv.ofPoint_congr c (Category.id_comp _) _ _
      have hb : Nonempty ((h.poincare.pullbackAlong ⟨b.left, Over.w b⟩).L ≅
          pointSubBasepointModule (a := c) x ε) := by
        have hex := haj k (𝟙 _) x
        rw [hbase] at hex
        exact hex
      obtain ⟨ib⟩ := hb
      obtain ⟨im⟩ := RepresentsRelSubPic.nonempty_poincare_pullbackAlong_mul_iso hG b a
      exact ⟨b * a, ⟨im ≪≫ (ib ⊗ᵢ ia)⟩⟩

end AlgebraicGeometry.RelPicard
