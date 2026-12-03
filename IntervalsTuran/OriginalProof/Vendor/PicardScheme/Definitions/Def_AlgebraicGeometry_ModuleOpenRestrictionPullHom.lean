/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned common source: P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_toDescentData_map_bijective_of_openCover.lean
Identical body also occurs in S_AlgebraicGeometry_Scheme_Modules_toDescentData_essSurj_of_openCover.
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModuleOpenRestrictionComposition
public import Mathlib.Tactic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

namespace P2MW.ModuleOpenRestriction

set_option autoImplicit false

universe v u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry P2MW.ModuleOpenRestriction.AlgebraicGeometry Opposite TopologicalSpace"

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Modules.hom_ext IsOpenImmersion.lift Scheme.Modules.Hom.app_smul Scheme.Modules.pseudofunctor Scheme.Opens.range_ι Scheme.Hom Scheme.Modules.Hom.comp_app Scheme.Modules.Hom Scheme.Hom.image_preimage_eq_opensRange_inf Scheme.Hom.comp_image Scheme.Hom.image_top_eq_opensRange Scheme Scheme.Modules.Hom.id_app Scheme.Modules.Hom.app IsOpenImmersion Scheme.Modules.pullbackCongr Scheme.Opens.ι_apply Scheme.Modules Scheme.Opens Scheme.Hom.coe_image IsOpenImmersion.lift_fac Scheme.Modules.map_smul Scheme.Opens.opensRange_ι Scheme.Hom.comp_apply Scheme.Modules.pullbackComp"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "Modules.hom_ext Modules.Hom.app_smul Modules.pseudofunctor Hom.id_app Opens.range_ι Hom mk Γ Modules.Hom.comp_app Hom.app Modules.Hom Hom.image_preimage_eq_opensRange_inf Hom.comp_image Hom.image_top_eq_opensRange Modules.Hom.id_app Modules.Hom.app restrictFunctor Hom.comp_app Modules.pullbackCongr Opens.ι_apply Modules Opens Hom.coe_image Modules.map_smul Opens.opensRange_ι restrict Hom.comp_apply PresheafOfModules Modules.pullbackComp"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "hom_ext Hom.app_smul pseudofunctor pushforward pushforwardComp pullback presheaf Hom.comp_app Hom restrictFunctorCongr restrictFunctor Hom.id_app Hom.app restrictFunctorIsoPullback restrictFunctorComp_hom_app_app restrictAdjunction pullbackCongr isSheaf pullbackPushforwardAdjunction restrictFunctorComp restrict conjugateEquiv_pullbackComp_inv map_smul pullbackComp"
namespace HomZar
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"



noncomputable abbrev Mdl : Pseudofunctor (LocallyDiscrete Scheme.{u}ᵒᵖ) Cat :=
  (AlgebraicGeometry.Scheme.Modules.pseudofunctor.{u}).comp Bicategory.Adj.forget₁

theorem Mdl_keyMC {a b d : LocallyDiscrete Scheme.{u}ᵒᵖ} (u' : a ⟶ b) (v' : b ⟶ d) (M : Mdl.obj a) :
    (Mdl.mapComp' u' v' (u' ≫ v') rfl).hom.toNatTrans.app M = (Mdl.mapComp u' v').hom.toNatTrans.app M := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]

theorem Mdl_keyMC_inv {a b d : LocallyDiscrete Scheme.{u}ᵒᵖ} (u' : a ⟶ b) (v' : b ⟶ d) (M : Mdl.obj a) :
    (Mdl.mapComp' u' v' (u' ≫ v') rfl).inv.toNatTrans.app M = (Mdl.mapComp u' v').inv.toNatTrans.app M := by
  rw [Pseudofunctor.mapComp'_eq_mapComp]

theorem Mdl_mapComp'_hom_app {X₀ X₁ Y : Scheme.{u}} (f : X₀ ⟶ X₁) (g : X₁ ⟶ Y) (L : Y.Modules)
    (fg : X₀ ⟶ Y) (hfg : f ≫ g = fg) :
    (Mdl.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← hfg]; rfl)).hom.toNatTrans.app L =
    (Scheme.Modules.pullbackCongr hfg.symm).hom.app L ≫ (Scheme.Modules.pullbackComp f g).inv.app L := by
  subst hfg
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  exact Mdl_keyMC g.op.toLoc f.op.toLoc L

theorem Mdl_mapComp'_inv_app {X₀ X₁ Y : Scheme.{u}} (f : X₀ ⟶ X₁) (g : X₁ ⟶ Y) (L : Y.Modules)
    (fg : X₀ ⟶ Y) (hfg : f ≫ g = fg) :
    (Mdl.mapComp' g.op.toLoc f.op.toLoc fg.op.toLoc (by rw [← hfg]; rfl)).inv.toNatTrans.app L =
    (Scheme.Modules.pullbackComp f g).hom.app L ≫ (Scheme.Modules.pullbackCongr hfg).hom.app L := by
  subst hfg
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]
  exact Mdl_keyMC_inv g.op.toLoc f.op.toLoc L

theorem pullHom_eq {Z' Z X₁ X₂ : Scheme.{u}} (e : Z' ⟶ Z) (f₁ : Z ⟶ X₁) (f₂ : Z ⟶ X₂)
    (M₁ : X₁.Modules) (M₂ : X₂.Modules) (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂) :
    Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl)
        (X₁ := X₁) (X₂ := X₂) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ e (e ≫ f₁) (e ≫ f₂) rfl rfl =
      (pullbackComp e f₁).inv.app M₁ ≫ (pullback e).map φ ≫ (pullbackComp e f₂).hom.app M₂ := by
  dsimp only [Pseudofunctor.LocallyDiscreteOpToCat.pullHom]
  rw [ Mdl_mapComp'_hom_app e f₁ M₁ (e ≫ f₁) rfl, Mdl_mapComp'_inv_app e f₂ M₂ (e ≫ f₂) rfl]
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp,
    Category.comp_id]
  rfl

theorem restrictFunctorCongr_rfl_hom_app {X' Y : Scheme.{u}} (f : X' ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) :
    (restrictFunctorCongr (rfl : f = f)).hom.app M = 𝟙 _ := by
  apply Scheme.Modules.hom_ext
  intro U
  change M.presheaf.map (eqToHom (rfl : f ''ᵁ U = f ''ᵁ U)).op = _
  simp
  rfl

theorem restrictFunctorCongr_rfl_inv_app {X' Y : Scheme.{u}} (f : X' ⟶ Y) [IsOpenImmersion f] (M : Y.Modules) :
    (restrictFunctorCongr (rfl : f = f)).inv.app M = 𝟙 _ := by
  apply Scheme.Modules.hom_ext
  intro U
  change M.presheaf.map (eqToHom (rfl : f ''ᵁ U = f ''ᵁ U)).op = _
  simp
  rfl

section CruxApp

variable {Z' Z X₁ X₂ : Scheme.{u}} (e : Z' ⟶ Z) (f₁ : Z ⟶ X₁) (f₂ : Z ⟶ X₂)
    [IsOpenImmersion e] [IsOpenImmersion f₁] [IsOpenImmersion f₂]
    (M₁ : X₁.Modules) (M₂ : X₂.Modules) (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂)

set_option maxRecDepth 20000 in
theorem CRUX_LA (U : Z'.Opens) :
    (((restrictFunctorComp e f₁).hom.app M₁ ≫ (restrictFunctor e).map ((restrictFunctorIsoPullback f₁).hom.app M₁) ≫
        (restrictFunctorIsoPullback e).hom.app ((pullback f₁).obj M₁) ≫ (pullbackComp e f₁).hom.app M₁) ≫
      ((pullbackComp e f₁).inv.app M₁ ≫ (pullback e).map φ ≫ (pullbackComp e f₂).hom.app M₂) ≫
      ((pullbackComp e f₂).inv.app M₂ ≫ (restrictFunctorIsoPullback e).inv.app ((pullback f₂).obj M₂) ≫
        (restrictFunctor e).map ((restrictFunctorIsoPullback f₂).inv.app M₂) ≫ (restrictFunctorComp e f₂).inv.app M₂)).app U =
    ((restrictFunctorComp e f₁).hom.app M₁).app U ≫
      ((restrictFunctorIsoPullback f₁).hom.app M₁).app (e ''ᵁ U) ≫
      ((restrictFunctorIsoPullback e).hom.app ((pullback f₁).obj M₁)).app U ≫
      (((pullbackComp e f₁).hom.app M₁).app U ≫ ((pullbackComp e f₁).inv.app M₁).app U) ≫
      ((pullback e).map φ).app U ≫ ((pullbackComp e f₂).hom.app M₂).app U ≫
      ((pullbackComp e f₂).inv.app M₂).app U ≫
      ((restrictFunctorIsoPullback e).inv.app ((pullback f₂).obj M₂)).app U ≫
      ((restrictFunctorIsoPullback f₂).inv.app M₂).app (e ''ᵁ U) ≫
      ((restrictFunctorComp e f₂).inv.app M₂).app U := by
  rfl

theorem CRUX_RA (U : Z'.Opens) :
    ((restrictFunctorComp e f₁).hom.app M₁ ≫
      (restrictFunctor e).map ((restrictFunctorIsoPullback f₁).hom.app M₁ ≫ φ ≫ (restrictFunctorIsoPullback f₂).inv.app M₂) ≫
      (restrictFunctorComp e f₂).inv.app M₂).app U =
    ((restrictFunctorComp e f₁).hom.app M₁).app U ≫
      ((restrictFunctorIsoPullback f₁).hom.app M₁).app (e ''ᵁ U) ≫ φ.app (e ''ᵁ U) ≫
      ((restrictFunctorIsoPullback f₂).inv.app M₂).app (e ''ᵁ U) ≫
      ((restrictFunctorComp e f₂).inv.app M₂).app U := by
  rfl

end CruxApp

theorem restrictFunctorIsoPullback_conj_pullHom {Z' Z X₁ X₂ : Scheme.{u}} (e : Z' ⟶ Z) (f₁ : Z ⟶ X₁) (f₂ : Z ⟶ X₂)
    (gf₁ : Z' ⟶ X₁) (gf₂ : Z' ⟶ X₂) [IsOpenImmersion e] [IsOpenImmersion f₁] [IsOpenImmersion f₂]
    [IsOpenImmersion gf₁] [IsOpenImmersion gf₂] (h₁ : e ≫ f₁ = gf₁) (h₂ : e ≫ f₂ = gf₂)
    (M₁ : X₁.Modules) (M₂ : X₂.Modules) (φ : (pullback f₁).obj M₁ ⟶ (pullback f₂).obj M₂) :
    (restrictFunctorIsoPullback gf₁).hom.app M₁ ≫
      (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl)
        (X₁ := X₁) (X₂ := X₂) (M₁ := M₁) (M₂ := M₂) (f₁ := f₁) (f₂ := f₂) φ e gf₁ gf₂ h₁ h₂ :
        (pullback gf₁).obj M₁ ⟶ (pullback gf₂).obj M₂) ≫
      (restrictFunctorIsoPullback gf₂).inv.app M₂ =
    (restrictFunctorCongr h₁.symm).hom.app M₁ ≫ (restrictFunctorComp e f₁).hom.app M₁ ≫
      (restrictFunctor e).map ((restrictFunctorIsoPullback f₁).hom.app M₁ ≫ φ ≫ (restrictFunctorIsoPullback f₂).inv.app M₂) ≫
      (restrictFunctorComp e f₂).inv.app M₂ ≫ (restrictFunctorCongr h₂).hom.app M₂ := by
  subst h₁ h₂
  rw [pullHom_eq, restrictFunctorCongr_rfl_hom_app, restrictFunctorCongr_rfl_hom_app, Category.id_comp,
    Category.comp_id]

  have D1 := restrictFunctorIsoPullback_comp_hom_app e f₁ M₁
  have D2' : (restrictFunctorIsoPullback (e ≫ f₂)).app M₂ = (restrictFunctorComp e f₂).app M₂ ≪≫
      (restrictFunctor e).mapIso ((restrictFunctorIsoPullback f₂).app M₂) ≪≫
      (restrictFunctorIsoPullback e).app ((pullback f₂).obj M₂) ≪≫ (pullbackComp e f₂).app M₂ :=
    Iso.ext (restrictFunctorIsoPullback_comp_hom_app e f₂ M₂)
  have D2 := congrArg Iso.inv D2'
  simp only [Iso.trans_inv, Functor.mapIso_inv, Iso.app_inv, Iso.app_hom, Category.assoc] at D2
  rw [show (restrictFunctorIsoPullback (e ≫ f₁)).hom.app M₁ = _ from D1,
    show (restrictFunctorIsoPullback (e ≫ f₂)).inv.app M₂ = _ from D2]

  have c3 : (restrictFunctorIsoPullback e).hom.app ((pullback f₁).obj M₁) ≫ (pullback e).map φ ≫
      (restrictFunctorIsoPullback e).inv.app ((pullback f₂).obj M₂) = (restrictFunctor e).map φ := by
    rw [← (restrictFunctorIsoPullback e).hom.naturality_assoc φ, Iso.hom_inv_id_app, Category.comp_id]

  apply Scheme.Modules.hom_ext
  intro U
  refine (CRUX_LA e f₁ f₂ M₁ M₂ φ U).trans ?_
  refine Eq.trans ?_ (CRUX_RA e f₁ f₂ M₁ M₂ φ U).symm
  have c1U : ((pullbackComp e f₁).hom.app M₁).app U ≫ ((pullbackComp e f₁).inv.app M₁).app U = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app]
  have c2U : ((pullbackComp e f₂).hom.app M₂).app U ≫ ((pullbackComp e f₂).inv.app M₂).app U = 𝟙 _ := by
    rw [← Scheme.Modules.Hom.comp_app, Iso.hom_inv_id_app, Scheme.Modules.Hom.id_app]
  have c3U : ((restrictFunctorIsoPullback e).hom.app ((pullback f₁).obj M₁)).app U ≫ ((pullback e).map φ).app U ≫
      ((restrictFunctorIsoPullback e).inv.app ((pullback f₂).obj M₂)).app U = φ.app (e ''ᵁ U) :=
    congrArg (fun ψ => Scheme.Modules.Hom.app ψ U) c3

  refine (congrArg (fun t => ((restrictFunctorComp e f₁).hom.app M₁).app U ≫
      ((restrictFunctorIsoPullback f₁).hom.app M₁).app (e ''ᵁ U) ≫
      ((restrictFunctorIsoPullback e).hom.app ((pullback f₁).obj M₁)).app U ≫ t ≫
      ((pullback e).map φ).app U ≫ ((pullbackComp e f₂).hom.app M₂).app U ≫
      ((pullbackComp e f₂).inv.app M₂).app U ≫
      ((restrictFunctorIsoPullback e).inv.app ((pullback f₂).obj M₂)).app U ≫
      ((restrictFunctorIsoPullback f₂).inv.app M₂).app (e ''ᵁ U) ≫
      ((restrictFunctorComp e f₂).inv.app M₂).app U) c1U).trans ?_

  refine (congrArg (fun t => ((restrictFunctorComp e f₁).hom.app M₁).app U ≫
      ((restrictFunctorIsoPullback f₁).hom.app M₁).app (e ''ᵁ U) ≫
      ((restrictFunctorIsoPullback e).hom.app ((pullback f₁).obj M₁)).app U ≫ 𝟙 _ ≫
      ((pullback e).map φ).app U ≫ t ≫
      ((restrictFunctorIsoPullback e).inv.app ((pullback f₂).obj M₂)).app U ≫
      ((restrictFunctorIsoPullback f₂).inv.app M₂).app (e ''ᵁ U) ≫
      ((restrictFunctorComp e f₂).inv.app M₂).app U) c2U).trans ?_

  refine (congrArg (fun t => ((restrictFunctorComp e f₁).hom.app M₁).app U ≫
      ((restrictFunctorIsoPullback f₁).hom.app M₁).app (e ''ᵁ U) ≫ t ≫
      ((restrictFunctorIsoPullback f₂).inv.app M₂).app (e ''ᵁ U) ≫
      ((restrictFunctorComp e f₂).inv.app M₂).app U) c3U).trans ?_
  rfl

noncomputable def toRestrict {Y : Scheme.{u}} (L₁ L₂ : Y.Modules) {X' : Scheme.{u}} (g : X' ⟶ Y) [IsOpenImmersion g]
    (θ : (pullback g).obj L₁ ⟶ (pullback g).obj L₂) : L₁.restrict g ⟶ L₂.restrict g :=
  (restrictFunctorIsoPullback g).hom.app L₁ ≫ θ ≫ (restrictFunctorIsoPullback g).inv.app L₂

theorem toRestrict_injective {Y : Scheme.{u}} (L₁ L₂ : Y.Modules) {X' : Scheme.{u}} (g : X' ⟶ Y) [IsOpenImmersion g] :
    Function.Injective (toRestrict L₁ L₂ g) := by
  intro θ θ' h
  simpa [toRestrict, cancel_epi, cancel_mono] using h

theorem toRestrict_map {Y : Scheme.{u}} (L₁ L₂ : Y.Modules) {X' : Scheme.{u}} (g : X' ⟶ Y) [IsOpenImmersion g]
    (t : L₁ ⟶ L₂) : toRestrict L₁ L₂ g ((pullback g).map t) = (restrictFunctor g).map t := by
  simp [toRestrict]

theorem toRestrict_pullHom {Y : Scheme.{u}} (L₁ L₂ : Y.Modules) {X₀ X₁ : Scheme.{u}} (h : X₀ ⟶ X₁) (g : X₁ ⟶ Y)
    (k : X₀ ⟶ Y) [IsOpenImmersion h] [IsOpenImmersion g] [IsOpenImmersion k] (hk : h ≫ g = k)
    (θ : (pullback g).obj L₁ ⟶ (pullback g).obj L₂) :
    toRestrict L₁ L₂ k (Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := Mdl)
        (X₁ := Y) (X₂ := Y) (M₁ := L₁) (M₂ := L₂) (f₁ := g) (f₂ := g) θ h k k hk hk) =
      (restrictFunctorCongr hk.symm).hom.app L₁ ≫ (restrictFunctorComp h g).hom.app L₁ ≫
        (restrictFunctor h).map (toRestrict L₁ L₂ g θ) ≫
          (restrictFunctorComp h g).inv.app L₂ ≫ (restrictFunctorCongr hk).hom.app L₂ := by
  simp only [toRestrict, Category.assoc]
  exact restrictFunctorIsoPullback_conj_pullHom h g g k k hk hk L₁ L₂ θ


end AlgebraicGeometry.Scheme.Modules.HomZar
end P2MW.ModuleOpenRestriction

#print axioms P2MW.ModuleOpenRestriction.AlgebraicGeometry.Scheme.Modules.HomZar.toRestrict_pullHom
