/-
Copyright 2026 Anthropic, PBC. Apache-2.0.
Source P2M/Sol/S_AlgebraicGeometry_SmoothProperCurve_exists_forall_le_exists_section_invModule_disjoint_of_twoAffineOpenCover.lean at 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_TwoAffineOpenCover
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_SmoothProperCurveFiniteMapData
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesSectionZeroScheme
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_IdealSheafModule
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_RelCartier
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_CurveModel
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_AdelicIndex
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_SmoothProperCurve_exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_SmoothProperCurve_surjective_unit_app_top_invModule_pow_ker
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_SmoothProperCurve_exists_section_pullback_invModule_pow_ker_notMem_support_of_twoAffineOpenCover
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_IsInvertible_comap_zeroSchemeIdeal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_isInvertible_invModule
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_IsInvertible_pow
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Hom_isInvertible_ker_of_comp_eq_id
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

namespace P2MW.S_AlgebraicGeometry_SmoothProperCurve_exists_forall_le_exists_section_invModule_disjoint_of_twoAffineOpenCover
attribute [-instance] AlgebraicGeometry.OModulePresheaf.isScalarTower AlgebraicGeometry.Scheme.OrderedAffineCover.instLinearOrder AlgebraicGeometry.OModulePresheaf.module AlgebraicGeometry.Scheme.OrderedAffineCover.instFintype AlgebraicGeometry.Scheme.OrderedAffineCover.instFintypeIdx AlgebraicGeometry.OModulePresheaf.addCommGroup AlgebraicGeometry.Scheme.OrderedAffineCover.instDecidableEqIdx AlgebraicGeometry.OModulePresheaf.moduleSections AlgebraicGeometry.OModulePresheaf.instSubsingletonObjZero AlgebraicGeometry.OModulePresheaf.Leray.relAltC_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltd_modΓ AlgebraicGeometry.OModulePresheaf.Leray.relAltC_modΓ AlgebraicGeometry.OModulePresheaf.Leray.biC_abGrp AlgebraicGeometry.OModulePresheaf.Leray.relAltH_modΓ AlgebraicGeometry.OModulePresheaf.Leray.ker_relAltd_smul AlgebraicGeometry.OModulePresheaf.Leray.relAltH_scalarTower AlgebraicGeometry.OModulePresheaf.Leray.relAltH_smul AlgebraicGeometry.OModulePresheaf.Leray.biC_module AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instDecidableEqIdx AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintype AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instLinearOrder AlgebraicGeometry.Scheme.OrderedAffineCoverOf.instFintypeIdx DoubleComplex.instModuleE₂I DoubleComplex.Bounded.modR DoubleComplex.instModuleE₂II DoubleComplex.instAddCommGroupE₂II DoubleComplex.Bounded.abGrp DoubleComplex.instAddCommGroupE₂I AlgebraicGeometry.ChowDatum.hι_closed AlgebraicGeometry.ChowDatumProj.hιN_closed AlgebraicGeometry.ChowDatumProj.hp_proper AlgebraicGeometry.ChowDatum.hp_isoU AlgebraicGeometry.ChowDatum.hp_proper AlgebraicGeometry.ProjSpace.algebraAway AlgebraicGeometry.ProjSpace.instIsProperProdOverπ AlgebraicGeometry.ChowDatumProj.hp_isoU AlgebraicGeometry.ProjSpace.isProper_π AlgebraicGeometry.ProjSpace.finiteType_mvPolynomial ProjSpaceCech.GradedModule.H.module ProjSpaceCech.GradedModule.H.addCommGroup
attribute [-simp] AlgebraicGeometry.Scheme.OrderedAffineCover.mk.injEq AlgebraicGeometry.OModulePresheaf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.mk.injEq AlgebraicGeometry.OModulePresheaf.prod_obj AlgebraicGeometry.OModulePresheaf.restrOpen_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.injEq AlgebraicGeometry.OModulePresheaf.pushforward_obj AlgebraicGeometry.OModulePresheaf.im_obj AlgebraicGeometry.OModulePresheaf.pow_obj AlgebraicGeometry.OModulePresheaf.fstHom_app AlgebraicGeometry.OModulePresheaf.ker_obj AlgebraicGeometry.OModulePresheaf.coker_obj AlgebraicGeometry.OModulePresheaf.DevissageStep.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCover.preimage_U AlgebraicGeometry.OModulePresheaf.sndHom_app AlgebraicGeometry.OModulePresheaf.Hom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.id_app AlgebraicGeometry.OModulePresheaf.AffHom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffHom.comp_app AlgebraicGeometry.OModulePresheaf.AffSES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.kerMap_coe AlgebraicGeometry.OModulePresheaf.AffHom.id_app AlgebraicGeometry.OModulePresheaf.Hom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.toAffHom_app AlgebraicGeometry.OModulePresheaf.SES.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.AffHom.mk.sizeOf_spec AlgebraicGeometry.OModulePresheaf.Hom.comp_app AlgebraicGeometry.OModulePresheaf.SES.mk.injEq AlgebraicGeometry.OModulePresheaf.AffHom.mk.injEq AlgebraicGeometry.OModulePresheaf.Hom.appSections_apply AlgebraicGeometry.OModulePresheaf.AffSES.mk.injEq AlgebraicGeometry.OModulePresheaf.Leray.restrictToPreimage_U AlgebraicGeometry.Scheme.OrderedAffineCover.toCoverOf_U AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.sizeOf_spec AlgebraicGeometry.Scheme.OrderedAffineCoverOf.mk.injEq AlgebraicGeometry.Scheme.OrderedAffineCover.restrict_U DoubleComplex.Bounded.mk.injEq DoubleComplex.Bounded.mk.sizeOf_spec DoubleComplex.Convergence.mk.injEq
attribute [-simp] DoubleComplex.Convergence.mk.sizeOf_spec DoubleComplex.SubQuot.mk.sizeOf_spec DoubleComplex.SubQuot.mk.injEq AlgebraicGeometry.ChowDatumProj.mk.sizeOf_spec AlgebraicGeometry.ChowDatum.mk.sizeOf_spec AlgebraicGeometry.ChowDatumProj.mk.injEq AlgebraicGeometry.ChowDatum.mk.injEq ProjSpaceCech.GradedModule.mk.injEq ProjSpaceCech.GradedModule.mk.sizeOf_spec ProjSpaceCech.GradedModule.Frac.mk.sizeOf_spec ProjSpaceCech.GradedModule.Presentation.mk.injEq ProjSpaceCech.GradedModule.Frac.mk.injEq ProjSpaceCech.GradedModule.Presentation.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.shift_toLinearMap ProjSpaceCech.GradedModule.Hom.mk.sizeOf_spec ProjSpaceCech.GradedModule.Hom.mk.injEq AlgebraicCurve.coe_cechH0Equiv_apply AlgebraicCurve.cechH1ToH1_mk AlgebraicCurve.lSpaceOn_univ AlgebraicCurve.lSpaceOn_empty AlgebraicCurve.Place.congrEquiv_symm_apply AlgebraicCurve.RationalFunctionField.heightOneSpectrumOfIrreducible_asIdeal AlgebraicCurve.Place.congrRingEquiv_toValuationSubring AlgebraicCurve.Place.congrEquiv_apply AlgebraicCurve.Place.coe_comapSymmRingEquiv_apply AlgebraicCurve.RationalFunctionField.deg_placeOfPoint AlgebraicCurve.Divisor.mapRestrict_single AlgebraicCurve.Divisor.pushforward_single AlgebraicCurve.Place.coe_restrictInclusion AlgebraicCurve.Place.mem_fiber AlgebraicCurve.Place.restrict_toValuationSubring AlgebraicCurve.Divisor.degree_pushforward AlgebraicCurve.Place.restrictResidueMap_residue AlgebraicCurve.Pic0.coe_pushforwardDegZeroHom AlgebraicCurve.Pic0.coe_pullbackDegZeroHom AlgebraicCurve.Place.placeOfPrime_toValuationSubring AlgebraicCurve.Place.mem_fiberOver AlgebraicCurve.Place.fiberEquiv_symm_apply AlgebraicCurve.Place.fiberEquiv_apply AlgebraicCurve.Place.centerHeightOneSpectrum_asIdeal

set_option autoImplicit false

universe u

open scoped TensorProduct
p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry P2MW.S_AlgebraicGeometry_SmoothProperCurve_exists_forall_le_exists_section_invModule_disjoint_of_twoAffineOpenCover.AlgebraicGeometry AlgebraicGeometry.SmoothProperCurve P2MW.S_AlgebraicGeometry_SmoothProperCurve_exists_forall_le_exists_section_invModule_disjoint_of_twoAffineOpenCover.AlgebraicGeometry.SmoothProperCurve NeronModelInfra"

p2m_open "CategoryTheory.MonoidalCategory"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Scheme.Modules.Hom.app_smul Surjective Scheme.IdealSheafData.support_comap SmoothOfRelativeDimension Scheme.Modules.pushforward IsProper Scheme.Modules.pullback Scheme.Hom GeometricallyIntegral Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Spec Scheme Scheme.Modules.pullbackPushforwardAdjunction Scheme.Modules Scheme.IdealSheafData Scheme.TwoAffineOpenCover Scheme.TwoAffineOpenCover.specMap Scheme.Modules.toUnitSection Scheme.Modules.ofUnitSection Scheme.Modules.ofUnitSection_toUnitSection Scheme.Modules.ofUnitSection_injective Scheme.Modules.ofUnitSection_map Scheme.Modules.ofUnitSection_smul Scheme.Modules.zeroSchemeIdeal Scheme.Modules.pullbackSection Scheme.Modules.pullbackSection_def Scheme.Modules.IsInvertible Scheme.Modules.pullbackUnitIso SmoothProperCurve.exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover SmoothProperCurve.surjective_unit_app_top_invModule_pow_ker SmoothProperCurve.exists_section_pullback_invModule_pow_ker_notMem_support_of_twoAffineOpenCover Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal Scheme.Hom.isInvertible_ker_of_comp_eq_id"
namespace SmoothProperCurve
p2m_export "AlgebraicGeometry.SmoothProperCurve" "exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover specMap surjective_unit_app_top_invModule_pow_ker exists_section_pullback_invModule_pow_ker_notMem_support_of_twoAffineOpenCover"
namespace LiftSectionAux
p2m_open "AlgebraicGeometry.SmoothProperCurve AlgebraicGeometry"

variable {X Y : Scheme.{u}}

lemma app_map {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (i : V ⟶ U) (x : Γ(M, U)) :
    φ.app V (M.presheaf.map i.op x) = N.presheaf.map i.op (φ.app U x) := by
  simpa using ConcreteCategory.congr_hom (φ.mapPresheaf.naturality i.op) x

lemma hom_ext_of_app_top {N : X.Modules} {f g : 𝟙_ X.Modules ⟶ N}
    (h : f.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) = g.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1)) :
    f = g := by
  apply Scheme.Modules.hom_ext
  intro U
  ext x
  have hx : x = (Scheme.Modules.ofUnitSection U x) •
      (𝟙_ X.Modules).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op (Scheme.Modules.toUnitSection ⊤ 1) := by
    apply Scheme.Modules.ofUnitSection_injective
    rw [Scheme.Modules.ofUnitSection_smul, Scheme.Modules.ofUnitSection_map,
      Scheme.Modules.ofUnitSection_toUnitSection, map_one, mul_one]
  rw [hx, Scheme.Modules.Hom.app_smul, Scheme.Modules.Hom.app_smul, app_map, app_map, h]

lemma exists_hom_app_top_eq {N : X.Modules} (s₀ : Γ(N, ⊤)) :
    ∃ s : 𝟙_ X.Modules ⟶ N, s.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1) = s₀ := by
  let σ : N.val.sections := PresheafOfModules.sectionsMk
    (fun U => N.presheaf.map (homOfLE (le_top : U.unop ≤ ⊤)).op s₀)
    (by
      intro U V f
      change N.presheaf.map f (N.presheaf.map _ s₀) = _
      rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
      exact congrFun (congrArg (fun j => ⇑(ConcreteCategory.hom (N.presheaf.map j)))
        (Subsingleton.elim _ _)) s₀)
  refine ⟨(SheafOfModules.unitHomEquiv N).symm σ, ?_⟩
  have h := SheafOfModules.unitHomEquiv_apply_coe N ((SheafOfModules.unitHomEquiv N).symm σ)
    (Opposite.op ⊤)
  rw [Equiv.apply_symm_apply] at h
  have h' : σ.val (Opposite.op ⊤) = s₀ := by
    change N.presheaf.map _ s₀ = s₀
    have : (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ := Subsingleton.elim _ _
    rw [this, N.presheaf.map_id]
    rfl
  change ((SheafOfModules.unitHomEquiv N).symm σ).val.app (Opposite.op ⊤) (1 : Γ(X, ⊤)) = s₀
  exact h.symm.trans h'

lemma exists_pullbackSection_eq (F : X ⟶ Y) (M : Y.Modules)
    (hsurj : Function.Surjective
      (((Scheme.Modules.pullbackPushforwardAdjunction F).unit.app M).app ⊤).hom)
    (t' : 𝟙_ X.Modules ⟶ (Scheme.Modules.pullback F).obj M) :
    ∃ s : 𝟙_ Y.Modules ⟶ M, Scheme.Modules.pullbackSection F s = t' := by
  set adj := Scheme.Modules.pullbackPushforwardAdjunction F with hadj
  let t : (Scheme.Modules.pullback F).obj (𝟙_ Y.Modules) ⟶ (Scheme.Modules.pullback F).obj M :=
    (Scheme.Modules.pullbackUnitIso F).hom ≫ t'
  let tflat : 𝟙_ Y.Modules ⟶ (Scheme.Modules.pushforward F).obj ((Scheme.Modules.pullback F).obj M) :=
    adj.homEquiv _ _ t
  obtain ⟨s₀, hs₀⟩ := hsurj (tflat.app ⊤ (Scheme.Modules.toUnitSection ⊤ 1))
  obtain ⟨s, hs⟩ := exists_hom_app_top_eq (N := M) s₀
  refine ⟨s, ?_⟩
  have h1 : s ≫ adj.unit.app M = tflat := by
    apply hom_ext_of_app_top
    rw [Scheme.Modules.Hom.comp_app, CategoryTheory.ConcreteCategory.comp_apply, hs]
    exact hs₀
  have h2 : adj.homEquiv _ _ ((Scheme.Modules.pullback F).map s) = s ≫ adj.unit.app M := by
    rw [Adjunction.homEquiv_apply]
    exact (adj.unit.naturality s).symm
  have h3 : (Scheme.Modules.pullback F).map s = t := (adj.homEquiv _ _).injective (h2.trans h1)
  rw [Scheme.Modules.pullbackSection_def]
  exact (congrArg (fun φ => (Scheme.Modules.pullbackUnitIso F).inv ≫ φ) h3).trans (by simp [t])

end AlgebraicGeometry.SmoothProperCurve.LiftSectionAux

open AlgebraicGeometry.SmoothProperCurve.LiftSectionAux in
theorem solution
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of R)) [IsProper c]
    [SmoothOfRelativeDimension 1 c] [GeometricallyIntegral c]
    (ε : SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c) (𝒱 : C.TwoAffineOpenCover) :
    ∃ m₁ : ℕ, ∀ m : ℕ, m₁ ≤ m →
      ∃ s : 𝟙_ C.Modules ⟶ (ε.1.ker ^ m).invModule,
        ∀ x ∈ Set.range ε.1.base, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
  classical
  obtain ⟨g, hg⟩ :=
    AlgebraicGeometry.SmoothProperCurve.exists_genus_forall_geometricFibre_riemannRoch_imp_eq_of_twoAffineOpenCover
      R c 𝒱
  refine ⟨2 * g + 1, fun m hm => ?_⟩

  let k : Type u := IsLocalRing.ResidueField R
  let M : C.Modules := (ε.1.ker ^ m).invModule
  let F := pullback.fst c (Scheme.TwoAffineOpenCover.specMap R k)

  obtain ⟨sbar, hsbar⟩ :=
    AlgebraicGeometry.SmoothProperCurve.exists_section_pullback_invModule_pow_ker_notMem_support_of_twoAffineOpenCover
      R c ε g hg m (by omega) (by omega) 𝒱 k

  have hA : Function.Surjective (algebraMap R k) := IsLocalRing.residue_surjective
  have hsurj :=
    AlgebraicGeometry.SmoothProperCurve.surjective_unit_app_top_invModule_pow_ker R c ε g hg m (by omega) 𝒱 k hA
  obtain ⟨s, hs⟩ := exists_pullbackSection_eq F M hsurj sbar
  refine ⟨s, ?_⟩

  have hker : ε.1.ker.IsInvertible := Scheme.Hom.isInvertible_ker_of_comp_eq_id (p := c) ε.1 ε.2
  have hM : Scheme.Modules.IsInvertible M := (hker.pow m).isInvertible_invModule

  let z : Spec (CommRingCat.of k) ⟶ pullback c (Scheme.TwoAffineOpenCover.specMap R k) :=
    pullback.lift (Scheme.TwoAffineOpenCover.specMap R k ≫ ε.1) (𝟙 _)
      (by rw [Category.assoc, ε.2, Category.id_comp, Category.comp_id])
  have hz := hsbar z (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have hzF : z ≫ F = Scheme.TwoAffineOpenCover.specMap R k ≫ ε.1 := pullback.lift_fst _ _ _
  have hFz : F.base (z.base (IsLocalRing.closedPoint k)) = ε.1.base (IsLocalRing.closedPoint R) := by
    change (z ≫ F).base (IsLocalRing.closedPoint k) = _
    rw [hzF]
    change ε.1.base ((Scheme.TwoAffineOpenCover.specMap R k).base (IsLocalRing.closedPoint k)) = _
    congr 1
    haveI : IsLocalHom (algebraMap R k) := inferInstanceAs (IsLocalHom (IsLocalRing.residue R))
    exact IsLocalRing.comap_closedPoint (algebraMap R k)

  have hx₀ : ε.1.base (IsLocalRing.closedPoint R) ∉ (Scheme.Modules.zeroSchemeIdeal s).support := by
    intro hmem
    apply hz
    rw [← hs, ← Scheme.Modules.IsInvertible.comap_zeroSchemeIdeal F hM s,
      Scheme.IdealSheafData.support_comap]
    show F.base (z.base (IsLocalRing.closedPoint k)) ∈ ((Scheme.Modules.zeroSchemeIdeal s).support : Set C)
    rw [hFz]
    exact hmem

  rintro x ⟨p, rfl⟩ hx
  apply hx₀
  have hsp : ε.1.base p ⤳ ε.1.base (IsLocalRing.closedPoint R) :=
    (IsLocalRing.specializes_closedPoint p).map ε.1.base.hom.continuous
  exact hsp.mem_closed (Scheme.Modules.zeroSchemeIdeal s).support.isClosed hx
