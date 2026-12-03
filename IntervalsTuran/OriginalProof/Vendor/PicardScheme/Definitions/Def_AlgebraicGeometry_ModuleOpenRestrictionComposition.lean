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

theorem presheaf_map_eq {Y : Scheme.{u}} (M : Y.Modules) {A B : Y.Opens} (p q : op A ⟶ op B) :
    M.presheaf.map p = M.presheaf.map q := by
  have : p = q := Quiver.Hom.unop_inj (Subsingleton.elim _ _)
  rw [this]

theorem app_naturality {Y : Scheme.{u}} {M N : Y.Modules} (φ : M ⟶ N) {U V : Y.Opens} (i : op U ⟶ op V) :
    M.presheaf.map i ≫ φ.app V = φ.app U ≫ N.presheaf.map i :=
  φ.mapPresheaf.naturality i

section D3

variable {X₀ X₁ Y : Scheme.{u}} (h : X₀ ⟶ X₁) (g : X₁ ⟶ Y) [IsOpenImmersion h] [IsOpenImmersion g] (M : Y.Modules)

theorem D3_LA (W : Y.Opens) :
    (((((restrictAdjunction g).unit.app M ≫ (pushforward g).map ((restrictFunctorIsoPullback g).hom.app M)) ≫
      (pushforward g).map ((restrictAdjunction h).unit.app ((pullback g).obj M) ≫
        (pushforward h).map ((restrictFunctorIsoPullback h).hom.app ((pullback g).obj M)))) ≫
      (pushforwardComp h g).hom.app _) ≫
      (pushforward (h ≫ g)).map ((pullbackComp h g).hom.app M)).app W =
    (((M.presheaf.map (homOfLE (g.image_preimage_le W)).op ≫
      ((restrictFunctorIsoPullback g).hom.app M).app (g ⁻¹ᵁ W)) ≫
      (((pullback g).obj M).presheaf.map (homOfLE (h.image_preimage_le (g ⁻¹ᵁ W))).op ≫
        ((restrictFunctorIsoPullback h).hom.app ((pullback g).obj M)).app (h ⁻¹ᵁ (g ⁻¹ᵁ W)))) ≫
      𝟙 _) ≫
      ((pullbackComp h g).hom.app M).app ((h ≫ g) ⁻¹ᵁ W) := by
  rfl

theorem D3_RA (W : Y.Opens) :
    ((restrictAdjunction (h ≫ g)).unit.app M ≫ (pushforward (h ≫ g)).map
      ((restrictFunctorComp h g).hom.app M ≫ (restrictFunctor h).map ((restrictFunctorIsoPullback g).hom.app M) ≫
        (restrictFunctorIsoPullback h).hom.app ((pullback g).obj M) ≫ (pullbackComp h g).hom.app M)).app W =
    M.presheaf.map (homOfLE ((h ≫ g).image_preimage_le W)).op ≫
      (((restrictFunctorComp h g).hom.app M).app ((h ≫ g) ⁻¹ᵁ W) ≫
        ((restrictFunctorIsoPullback g).hom.app M).app (h ''ᵁ ((h ≫ g) ⁻¹ᵁ W)) ≫
        ((restrictFunctorIsoPullback h).hom.app ((pullback g).obj M)).app ((h ≫ g) ⁻¹ᵁ W) ≫
        ((pullbackComp h g).hom.app M).app ((h ≫ g) ⁻¹ᵁ W)) := by
  rfl

set_option maxHeartbeats 3200000 in

theorem D3_core :
    ((((restrictAdjunction g).unit.app M ≫ (pushforward g).map ((restrictFunctorIsoPullback g).hom.app M)) ≫
      (pushforward g).map ((restrictAdjunction h).unit.app ((pullback g).obj M) ≫
        (pushforward h).map ((restrictFunctorIsoPullback h).hom.app ((pullback g).obj M)))) ≫
      (pushforwardComp h g).hom.app _) ≫
      (pushforward (h ≫ g)).map ((pullbackComp h g).hom.app M) =
    (restrictAdjunction (h ≫ g)).unit.app M ≫ (pushforward (h ≫ g)).map
      ((restrictFunctorComp h g).hom.app M ≫ (restrictFunctor h).map ((restrictFunctorIsoPullback g).hom.app M) ≫
        (restrictFunctorIsoPullback h).hom.app ((pullback g).obj M) ≫ (pullbackComp h g).hom.app M) := by
  apply Scheme.Modules.hom_ext
  intro W
  rw [D3_LA h g M W, D3_RA h g M W]
  have nat : ((restrictFunctorIsoPullback g).hom.app M).app (g ⁻¹ᵁ W) ≫
      ((pullback g).obj M).presheaf.map (homOfLE (h.image_preimage_le (g ⁻¹ᵁ W))).op =
      M.presheaf.map (g.opensFunctor.map (homOfLE (h.image_preimage_le (g ⁻¹ᵁ W)))).op ≫
        ((restrictFunctorIsoPullback g).hom.app M).app (h ''ᵁ h ⁻¹ᵁ g ⁻¹ᵁ W) :=
    (app_naturality ((restrictFunctorIsoPullback g).hom.app M) (homOfLE (h.image_preimage_le (g ⁻¹ᵁ W))).op).symm
  have hrc : ((restrictFunctorComp h g).hom.app M).app ((h ≫ g) ⁻¹ᵁ W) =
      M.presheaf.map (eqToHom (show g ''ᵁ h ''ᵁ (h ≫ g) ⁻¹ᵁ W = (h ≫ g) ''ᵁ (h ≫ g) ⁻¹ᵁ W by simp)).op :=
    restrictFunctorComp_hom_app_app h g M

  have fin : ∀ {B C : Y.Opens} (p : op W ⟶ op B) (q : op B ⟶ op C) {B' : Y.Opens}
      (p'' : op W ⟶ op B') (q'' : op B' ⟶ op C) {Z : Ab} (r : Γ(M, C) ⟶ Z),
      M.presheaf.map p ≫ M.presheaf.map q ≫ r = M.presheaf.map p'' ≫ M.presheaf.map q'' ≫ r := by
    intros B C p q B' p'' q'' Z r
    rw [← Category.assoc, ← Category.assoc (M.presheaf.map p''), ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun t => t ≫ r) (presheaf_map_eq M _ _)
  simp only [Category.assoc, Category.id_comp]
  rw [hrc]

  refine (congrArg (fun t => M.presheaf.map (homOfLE (g.image_preimage_le W)).op ≫ t ≫
      (((restrictFunctorIsoPullback h).hom.app ((pullback g).obj M)).app (h ⁻¹ᵁ (g ⁻¹ᵁ W)) ≫
        ((pullbackComp h g).hom.app M).app ((h ≫ g) ⁻¹ᵁ W))) nat).trans ?_
  exact fin (homOfLE (g.image_preimage_le W)).op
    (g.opensFunctor.map (homOfLE (h.image_preimage_le (g ⁻¹ᵁ W)))).op
    (homOfLE ((h ≫ g).image_preimage_le W)).op
    (eqToHom (show g ''ᵁ h ''ᵁ (h ≫ g) ⁻¹ᵁ W = (h ≫ g) ''ᵁ (h ≫ g) ⁻¹ᵁ W by simp)).op
    (((restrictFunctorIsoPullback g).hom.app M).app (h ''ᵁ h ⁻¹ᵁ g ⁻¹ᵁ W) ≫
      ((restrictFunctorIsoPullback h).hom.app ((pullback g).obj M)).app (h ⁻¹ᵁ (g ⁻¹ᵁ W)) ≫
        ((pullbackComp h g).hom.app M).app ((h ≫ g) ⁻¹ᵁ W))

set_option maxHeartbeats 3200000 in

theorem restrictFunctorIsoPullback_comp_hom_app :
    (restrictFunctorIsoPullback (h ≫ g)).hom.app M =
      (restrictFunctorComp h g).hom.app M ≫ (restrictFunctor h).map ((restrictFunctorIsoPullback g).hom.app M) ≫
        (restrictFunctorIsoPullback h).hom.app ((pullback g).obj M) ≫ (pullbackComp h g).hom.app M := by
  apply ((restrictAdjunction (h ≫ g)).homEquiv _ _).injective
  have e1 : (restrictAdjunction (h ≫ g)).homEquiv _ _ ((restrictFunctorIsoPullback (h ≫ g)).hom.app M) =
      (pullbackPushforwardAdjunction (h ≫ g)).unit.app M :=
    Adjunction.homEquiv_leftAdjointUniq_hom_app _ _ M
  rw [e1, Adjunction.homEquiv_unit]
  have hconj := unit_conjugateEquiv ((pullbackPushforwardAdjunction g).comp (pullbackPushforwardAdjunction h))
    (pullbackPushforwardAdjunction (h ≫ g)) (pullbackComp h g).inv M
  rw [conjugateEquiv_pullbackComp_inv, Adjunction.comp_unit_app] at hconj
  dsimp only [Functor.comp_obj, Functor.id_obj, Functor.comp_map] at hconj
  have key0 := (Iso.eq_comp_inv ((pushforward (h ≫ g)).mapIso ((pullbackComp h g).app M))).mp hconj
  dsimp only [Functor.mapIso_hom, Iso.app_hom, Functor.comp_obj] at key0
  have ug : (pullbackPushforwardAdjunction g).unit.app M =
      (restrictAdjunction g).unit.app M ≫ (pushforward g).map ((restrictFunctorIsoPullback g).hom.app M) :=
    (Adjunction.unit_leftAdjointUniq_hom_app _ _ M).symm
  have uh : (pullbackPushforwardAdjunction h).unit.app ((pullback g).obj M) =
      (restrictAdjunction h).unit.app ((pullback g).obj M) ≫
        (pushforward h).map ((restrictFunctorIsoPullback h).hom.app ((pullback g).obj M)) :=
    (Adjunction.unit_leftAdjointUniq_hom_app _ _ _).symm
  rw [← key0, ug, uh]
  exact D3_core h g M

end D3

end AlgebraicGeometry.Scheme.Modules.HomZar
end P2MW.ModuleOpenRestriction

#print axioms P2MW.ModuleOpenRestriction.AlgebraicGeometry.Scheme.Modules.HomZar.restrictFunctorIsoPullback_comp_hom_app
