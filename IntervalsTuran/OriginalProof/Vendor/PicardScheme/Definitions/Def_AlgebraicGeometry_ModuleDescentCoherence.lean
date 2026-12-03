/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModuleOpenRestrictionPullHom
public import Mathlib.Tactic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 100000
set_option synthInstance.maxHeartbeats 20000

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover

set_option autoImplicit false
set_option maxHeartbeats 100000

universe v v' u

p2m_open "CategoryTheory P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.CategoryTheory CategoryTheory.Limits AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry Opposite TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Scheme.opensRange_homOfLE IsOpenImmersion.lift Scheme.Modules.pseudofunctor Surjective Scheme.Opens.range_ι Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme.Hom.image_preimage_le Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app IsOpenImmersion Scheme.homOfLE_homOfLE Scheme.Modules.pullbackCongr Scheme.Modules Scheme.Opens Scheme.homOfLE_ι Scheme.Opens.ι_preimage_self IsOpenImmersion.lift_fac Scheme.Modules.pullbackComp"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext opensRange_homOfLE forget Modules.pseudofunctor Hom.id_app Opens.range_ι Hom mk Γ Modules.Hom.comp_app Hom.app Modules.Hom Hom.image_preimage_eq_opensRange_inf Hom.image_preimage_le Modules.Hom.id_app Modules.Hom.app restrictFunctor homOfLE_homOfLE Hom.comp_app Modules.pullbackCongr Modules Opens homOfLE_ι Hom.opensFunctor grothendieckTopology Opens.ι_preimage_self restrict PresheafOfModules Modules.pullbackComp evaluation"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext pushforwardCongr Hom.app_smul pseudofunctor pushforward pushforwardComp pullback presheaf restrictAdjunction_unit_app_app Hom.comp_app pushforwardComp_hom_app_app Hom pushforward_map_app restrictFunctorCongr restrictFunctor Hom.id_app Hom.app restrictFunctorIsoPullback restrictFunctorComp_hom_app_app restrict_map restrictFunctorComp_inv_app_app restrictAdjunction restrictFunctorCongr_hom_app_app pullbackCongr isSheaf Hom.isIso_iff_isIso_app pullbackPushforwardAdjunction restrictFunctorComp restrict conjugateEquiv_pullbackComp_inv map_smul pushforwardCongr_hom_app_app restrictAdjunction_counit_app_app pullbackComp"
namespace HomZar
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

p2m_export "P2MW.ModuleOpenRestriction.AlgebraicGeometry.Scheme.Modules.HomZar" "presheaf_map_eq app_naturality D3_LA D3_RA D3_core restrictFunctorIsoPullback_comp_hom_app Mdl Mdl_keyMC Mdl_keyMC_inv Mdl_mapComp'_hom_app Mdl_mapComp'_inv_app pullHom_eq restrictFunctorCongr_rfl_hom_app restrictFunctorCongr_rfl_inv_app CRUX_LA CRUX_RA restrictFunctorIsoPullback_conj_pullHom toRestrict toRestrict_injective toRestrict_map toRestrict_pullHom"

end AlgebraicGeometry.Scheme.Modules.HomZar

namespace CategoryTheory
p2m_export "CategoryTheory" "Cat Category unit_conjugateEquiv Sieve.generate_le_iff eqToIso cancel_epi ConcreteCategory.congr_hom Category.comp_id Pseudofunctor.DescentData.exists_equivalence_of_sieve_eq isoMk Bicategory Iso.eq_comp_inv NatTrans inclusion Pseudofunctor.LocallyDiscreteOpToCat.pullHom Iso.hom_inv_id_app Functor.comp_obj hom_comp eqToIso.hom Pseudofunctor.DescentData.isoMk Injective Functor Pseudofunctor inv Functor.comp_map Functor.map_id Iso.app_inv Iso.inv eqToHom_trans_assoc Iso.app_hom over Presieve.ofArrows Presheaf.IsSheaf evaluation Sieve.ofArrows Functor.mapIso_hom Functor.map_comp Iso.trans_inv LocallyDiscrete Pseudofunctor.mapComp'_eq_mapComp isIso_iff_bijective IsIso eqToIso_refl Adjunction.homEquiv_unit eqToHom_app Sheaf Functor.essSurj_of_iso Functor.essSurj_comp Iso.hom_inv_id_app_assoc Iso.symm_hom Iso.ext Iso.inv_hom_id_app_assoc Iso.inv_hom_id_app isIso_of_reflects_iso Functor.id_obj Functor.mapIso_inv Category.id_comp Iso.trans_hom eqToHom_refl ConcreteCategory.comp_apply Functor.essSurj_of_comp_fully_faithful comp_apply NatTrans.id_app Bicategory.Adj Pseudofunctor.DescentData Sieve Adjunction.homEquiv_leftAdjointUniq_hom_app Presieve Bicategory.Adj.forget₁ Adjunction.comp_unit_app Adjunction.unit_leftAdjointUniq_hom_app cancel_mono ConcreteCategory homOfLE Iso Adjunction eqToHom Presieve.ofArrows.mk Iso.refl_hom forget Pseudofunctor.DescentData.iso_hom asIso Category.assoc"
namespace Pseudofunctor
p2m_export "CategoryTheory.Pseudofunctor" "DescentData.exists_equivalence_of_sieve_eq LocallyDiscreteOpToCat.pullHom DescentData.isoMk mapComp' id mapComp'_eq_mapComp mapComp comp mk DescentData toDescentData mapComp'_hom_naturality DescentData.iso_hom"
namespace LocallyDiscreteOpToCat
p2m_export "CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat" "pullHom"
p2m_open "CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat CategoryTheory.Pseudofunctor CategoryTheory"

variable {C : Type*} [Category C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

set_option backward.isDefEq.respectTransparency false in
theorem pullHom_comp' ⦃X₁ X₂ X₃ : C⦄ ⦃M₁ : F.obj (.mk (op X₁))⦄ ⦃M₂ : F.obj (.mk (op X₂))⦄ ⦃M₃ : F.obj (.mk (op X₃))⦄
    ⦃Y : C⦄ ⦃f₁ : Y ⟶ X₁⦄ ⦃f₂ : Y ⟶ X₂⦄ ⦃f₃ : Y ⟶ X₃⦄
    (a : (F.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (F.map f₂.op.toLoc).toFunctor.obj M₂)
    (b : (F.map f₂.op.toLoc).toFunctor.obj M₂ ⟶ (F.map f₃.op.toLoc).toFunctor.obj M₃)
    ⦃Y' : C⦄ (g : Y' ⟶ Y) (gf₁ : Y' ⟶ X₁) (gf₂ : Y' ⟶ X₂) (gf₃ : Y' ⟶ X₃)
    (h₁ : g ≫ f₁ = gf₁) (h₂ : g ≫ f₂ = gf₂) (h₃ : g ≫ f₃ = gf₃) :
    pullHom (a ≫ b) g gf₁ gf₃ h₁ h₃ = pullHom a g gf₁ gf₂ h₁ h₂ ≫ pullHom b g gf₂ gf₃ h₂ h₃ := by
  simp [pullHom, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
theorem map_map_eq_pullHom ⦃X Y : C⦄ (f : Y ⟶ X) ⦃M N : F.obj (.mk (op X))⦄ (ψ : M ⟶ N) ⦃Y' : C⦄
    (g : Y' ⟶ Y) (gf : Y' ⟶ X) (hgf : g ≫ f = gf) :
    (F.map gf.op.toLoc).toFunctor.map ψ = pullHom ((F.map f.op.toLoc).toFunctor.map ψ) g gf gf hgf hgf := by
  dsimp only [pullHom]
  rw [← Category.assoc, ← F.mapComp'_hom_naturality f.op.toLoc g.op.toLoc gf.op.toLoc (by rw [← hgf]; rfl) ψ,
    Category.assoc]
  simp

end CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext Scheme.opensRange_homOfLE IsOpenImmersion.lift Scheme.Modules.pseudofunctor Surjective Scheme.Opens.range_ι Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme.Hom.image_preimage_le Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app IsOpenImmersion Scheme.homOfLE_homOfLE Scheme.Modules.pullbackCongr Scheme.Modules Scheme.Opens Scheme.homOfLE_ι Scheme.Opens.ι_preimage_self IsOpenImmersion.lift_fac Scheme.Modules.pullbackComp"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext opensRange_homOfLE forget Modules.pseudofunctor Hom.id_app Opens.range_ι Hom mk Γ Modules.Hom.comp_app Hom.app Modules.Hom Hom.image_preimage_eq_opensRange_inf Hom.image_preimage_le Modules.Hom.id_app Modules.Hom.app restrictFunctor homOfLE_homOfLE Hom.comp_app Modules.pullbackCongr Modules Opens homOfLE_ι Hom.opensFunctor grothendieckTopology Opens.ι_preimage_self restrict PresheafOfModules Modules.pullbackComp evaluation"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext pushforwardCongr Hom.app_smul pseudofunctor pushforward pushforwardComp pullback presheaf restrictAdjunction_unit_app_app Hom.comp_app pushforwardComp_hom_app_app Hom pushforward_map_app restrictFunctorCongr restrictFunctor Hom.id_app Hom.app restrictFunctorIsoPullback restrictFunctorComp_hom_app_app restrict_map restrictFunctorComp_inv_app_app restrictAdjunction restrictFunctorCongr_hom_app_app pullbackCongr isSheaf Hom.isIso_iff_isIso_app pullbackPushforwardAdjunction restrictFunctorComp restrict conjugateEquiv_pullbackComp_inv map_smul pushforwardCongr_hom_app_app restrictAdjunction_counit_app_app pullbackComp"
namespace ObjGlue
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

noncomputable abbrev MOD : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  (Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

theorem keyMC {a b d : LocallyDiscrete Scheme.{u}ᵒᵖ} (u' : a ⟶ b) (v' : b ⟶ d) (M : MOD.obj a) :
    (MOD.mapComp' u' v' (u' ≫ v') rfl).hom.toNatTrans.app M = (MOD.mapComp u' v').hom.toNatTrans.app M := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]

theorem mapComp'_hom_app_eq {X X' Z : Scheme.{u}} (f : X ⟶ X') (g : X' ⟶ Z) (L : Z.Modules) (fg : X ⟶ Z) (h : f ≫ g = fg) :
    (MOD.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← h]; rfl)).hom.toNatTrans.app L =
    (Scheme.Modules.pullbackCongr h.symm).hom.app L ≫ (Scheme.Modules.pullbackComp f g).inv.app L := by
  subst h
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact keyMC g.op.toLoc f.op.toLoc L

set_option maxHeartbeats 100000 in

theorem crux_MOD {Z' Z X₁ X₂ : Scheme.{u}} (e : Z' ⟶ Z) (f₁ : Z ⟶ X₁) (f₂ : Z ⟶ X₂)
    (gf₁ : Z' ⟶ X₁) (gf₂ : Z' ⟶ X₂) [IsOpenImmersion e] [IsOpenImmersion f₁] [IsOpenImmersion f₂]
    [IsOpenImmersion gf₁] [IsOpenImmersion gf₂] (h₁ : e ≫ f₁ = gf₁) (h₂ : e ≫ f₂ = gf₂)
    (M₁ : X₁.Modules) (M₂ : X₂.Modules)
    (φ : (MOD.map f₁.op.toLoc).toFunctor.obj M₁ ⟶ (MOD.map f₂.op.toLoc).toFunctor.obj M₂) :
    (restrictFunctorIsoPullback gf₁).hom.app M₁ ≫
        Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := MOD) φ e gf₁ gf₂ h₁ h₂ ≫
        (restrictFunctorIsoPullback gf₂).inv.app M₂ =
      (restrictFunctorCongr h₁.symm).hom.app M₁ ≫ (restrictFunctorComp e f₁).hom.app M₁ ≫
        (restrictFunctor e).map ((restrictFunctorIsoPullback f₁).hom.app M₁ ≫ φ ≫
          (restrictFunctorIsoPullback f₂).inv.app M₂) ≫
        (restrictFunctorComp e f₂).inv.app M₂ ≫ (restrictFunctorCongr h₂).hom.app M₂ :=
  HomZar.restrictFunctorIsoPullback_conj_pullHom e f₁ f₂ gf₁ gf₂ h₁ h₂ M₁ M₂ φ

end ObjGlue
end Modules
end Scheme
end AlgebraicGeometry
end P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover
#print axioms P2MW.S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.AlgebraicGeometry.Scheme.Modules.ObjGlue.crux_MOD
