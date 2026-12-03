/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptations copyright (c) 2026 Xizhi Liu. Released under Apache 2.0 (LICENSE).
Point normalization proof adapted from P2M/Sol/S_AlgebraicCurve_CurveModel_exists_representsRelSubPic_abelJacobi_of_isAlgClosed.lean,
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_JacJ1Iface
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativeGroupLaw
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_CurveModel
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_IsCurveOver
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RepresentsRelSubPic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelPicardAlgEquivZeroCut
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelPicardAlgEquivZeroGroupCut
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelSubPicGroup
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_SheafOfModules_Monoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_IdealSheafModule
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelEffCartierDiv
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelEffCartierDivOfPoint
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelPicardAbelJacobiFamily
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_DivisorClassGroup
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_exists_abelJacobi_of_representsRelSubPic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_RelPicard_exists_pic0_equiv_points_abelJacobi_of_curveModel
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_geometricallyIntegral_of_isAlgClosed
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_essFiniteType_functionField
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

set_option autoImplicit false

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian AlgebraicCurve"

open scoped CategoryTheory.MonObj

universe u v

namespace CurveModelPicardPointEquivalenceAux

variable {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]

theorem essFiniteType_of_curveModel (M : CurveModel K F) : Algebra.EssFiniteType K F := by
  letI := M.functionFieldAlgebra
  haveI : Algebra.EssFiniteType K M.C.functionField := AlgebraicCurve.essFiniteType_functionField M.toBase
  exact (Algebra.EssFiniteType.iff_of_algEquiv M.ffAlgEquiv).mpr ‹_›

theorem single_sub_single_mem_degZero [IsAlgClosed K] [IsCurveOver K F] (v w : Place K F) :
    Finsupp.single v (1 : ℤ) - Finsupp.single w 1 ∈ Divisor.degZero (K := K) (F := F) := by
  rw [Divisor.mem_degZero, map_sub, Divisor.degree_single, Divisor.degree_single,
    IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed]
  simp

end CurveModelPicardPointEquivalenceAux

open CurveModelPicardPointEquivalenceAux in
theorem AlgebraicCurve.CurveModel.exists_pic0_points_abelJacobi_of_representsRelSubPic
    (K : Type u) [Field K] [IsAlgClosed K] (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (D : RelativePic0Designation K M.toBase)
    (h : RepresentsRelSubPic M.toBase s (algEquivZeroCut M.toBase s) D) :
    ∃ aj : SchemeHomOver M.toBase D.toBase,
      s.1 ≫ aj.1 = D.zeroSection ∧
      (∀ (K' : Type u) [Field K'] (t : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K))
          (x : SchemeHomOver t M.toBase),
        Nonempty ((h.poincare.pullbackAlong
            ⟨x.1 ≫ aj.1, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) aj.2).trans x.2)⟩).L ≅
          (RelEffCartierDiv.ofPoint M.toBase x.1 x.2).lineBundle ⊗
            (RelEffCartierDiv.ofPoint M.toBase (t ≫ s.1)
              ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) s.2).trans (Category.comp_id t)))).idealModule)) ∧
      ∃ pts : Pic0 K F ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) D.toBase,
        (∀ x y : Pic0 K F, pts (x + y) =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h).mul _
            (pts x) (pts y)) ∧
        ∀ x : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _},
          ∃ Dv : Divisor.degZero (K := K) (F := F),
            (Dv : Divisor K F) =
              Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
            (pts (Pic0.mk Dv)).1 = x.1 ≫ aj.1 := by
  haveI : GeometricallyIntegral M.toBase := geometricallyIntegral_of_isAlgClosed M.toBase
  haveI : Algebra.EssFiniteType K F := essFiniteType_of_curveModel M

  obtain ⟨aj, hajs, haj⟩ :=
    AlgebraicGeometry.RelPicard.exists_abelJacobi_of_representsRelSubPic K M.toBase s D h

  obtain ⟨pts, hadd, hnorm, -⟩ :=
    AlgebraicGeometry.RelPicard.exists_pic0_equiv_points_abelJacobi_of_curveModel K M.toBase s D h M
      (Iso.refl M.C) (Category.id_comp _) s (Category.comp_id _)
  refine ⟨aj, hajs, haj,
    pts.trans (schemeHomOverEquivOverHom (𝟙 (Spec (CommRingCat.of K))) D.toBase).symm, ?_, ?_⟩
  ·
    intro x y
    letI := (show RepresentsRelSubPic M.toBase s (algEquivZeroGroupCut M.toBase s).toSubPicCondition D
      from h).grpObj
    simp only [Equiv.trans_apply, schemeHomOverEquivOverHom_symm_apply]
    rw [hadd x y]
    change _ = overHomToSchemeHomOver (schemeHomOverToOverHom (overHomToSchemeHomOver (pts x)) *
      schemeHomOverToOverHom (overHomToSchemeHomOver (pts y)))
    rw [schemeHomOverToOverHom_overHomToSchemeHomOver, schemeHomOverToOverHom_overHomToSchemeHomOver]
  ·
    intro x
    refine ⟨⟨Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1,
      single_sub_single_mem_degZero _ _⟩, rfl, ?_⟩
    set Dv : Divisor.degZero (K := K) (F := F) :=
      ⟨Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1,
        single_sub_single_mem_degZero _ _⟩ with hDv

    have h1 := hnorm [x] Dv (by simp [hDv])

    have h2 := haj K (𝟙 _) ⟨x.1, x.2⟩

    have hx' : RelEffCartierDiv.ofPoint M.toBase (x.1 ≫ (Iso.refl M.C).hom)
          ((Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) (Category.id_comp M.toBase)).trans x.2)) =
        RelEffCartierDiv.ofPoint M.toBase x.1 x.2 :=
      RelEffCartierDiv.ofPoint_congr M.toBase (Category.comp_id _) _ _
    have hs' : RelEffCartierDiv.ofPoint M.toBase (𝟙 _ ≫ s.1)
          ((Category.assoc _ _ _).trans ((congrArg (𝟙 _ ≫ ·) s.2).trans (Category.comp_id _))) =
        RelEffCartierDiv.ofPoint M.toBase s.1 s.2 :=
      RelEffCartierDiv.ofPoint_congr M.toBase (Category.id_comp _) _ _
    have h3 : Nonempty
        (pointsSubBasepointModule (a := M.toBase) s
            ([x].map fun P => (⟨P.1 ≫ (Iso.refl M.C).hom,
              (Category.assoc _ _ _).trans ((congrArg (P.1 ≫ ·) (Category.id_comp M.toBase)).trans P.2)⟩ :
                SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) M.toBase)) ≅
          (RelEffCartierDiv.ofPoint M.toBase x.1 x.2).lineBundle ⊗
            (RelEffCartierDiv.ofPoint M.toBase (𝟙 _ ≫ s.1)
              ((Category.assoc _ _ _).trans ((congrArg (𝟙 _ ≫ ·) s.2).trans (Category.comp_id _)))).idealModule) := by
      simp only [List.map_cons, List.map_nil, pointsSubBasepointModule_cons, pointsSubBasepointModule_nil,
        pointSubBasepointModule]
      rw [hx', hs']
      exact ⟨ρ_ _⟩
    have key := h.ext_of_iso (𝟙 _)
      ⟨(pts (Pic0.mk Dv)).left, Over.w (pts (Pic0.mk Dv))⟩
      ⟨x.1 ≫ aj.1, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) aj.2).trans x.2)⟩
      ⟨h1.some ≪≫ h3.some ≪≫ h2.some.symm⟩
    exact congrArg Subtype.val key

#print axioms AlgebraicCurve.CurveModel.exists_pic0_points_abelJacobi_of_representsRelSubPic
