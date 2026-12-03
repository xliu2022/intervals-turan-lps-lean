/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_InvertibleSheafDualCore
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 20000
universe u
namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual
p2m_open "CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Limits CategoryTheory.MonoidalCategory.Limits"
open P2MW.InvertibleSheafDualCore.AlgebraicGeometry.Scheme.Modules
open P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual
p2m_reactivate "P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.TrivializationBelow P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual P2MW.InvertibleSheafDualCore.AlgebraicGeometry.Scheme.Modules"
set_option maxHeartbeats 200000

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Scheme.Hom Scheme.Opens.ι_appIso Scheme.Hom.image_preimage_eq_opensRange_inf Scheme Scheme.Modules Scheme.Opens Scheme.Opens.opensRange_ι Scheme.Modules.IsInvertible Scheme.Modules.pullbackUnitIso Scheme.Modules.dual Scheme.Modules.tensorIsoSheafify"
namespace Scheme
p2m_export "AlgebraicGeometry.Scheme" "ringCatSheaf Modules.pullback Hom Γ Opens.ι_appIso Hom.image_preimage_eq_opensRange_inf Modules.restrictFunctor restrictFunctor Modules.pullbackCongr Modules Opens homOfLE_ι grothendieckTopology Opens.opensRange_ι PresheafOfModules Modules.pullbackComp evaluation Modules.IsInvertible Modules.pullbackUnitIso Modules.dual Modules.sheafify Modules.tensorIsoSheafify"
namespace Modules
p2m_export "AlgebraicGeometry.Scheme.Modules" "toPresheaf pushforward pullback presheaf Hom restrictFunctor restrictFunctorIsoPullback pullbackCongr isSheaf map_smul pullbackComp IsInvertible pullbackUnitIso dual sheafify tensorIsoSheafify pullbackTensorUnitObjIso"
p2m_open "AlgebraicGeometry.Scheme.Modules AlgebraicGeometry.Scheme AlgebraicGeometry"

open TopologicalSpace Opposite _root_.P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual

variable {X : Scheme.{u}}

variable (X) in

noncomputable abbrev toPMod : X.Modules ⥤ X.PresheafOfModules :=
  SheafOfModules.toPMod X.sheaf.obj X.ringCatSheaf.property


noncomputable def dualModel (L : X.Modules) : X.Modules where
  val := _root_.P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.dual (R := X.sheaf.obj) ((toPMod X).obj L)
  isSheaf := PresheafOfModules.isSheaf_ihomObj _ _ (SheafOfModules.unit X.ringCatSheaf).isSheaf

noncomputable def dualIsoSheafifyModel (L : X.Modules) :
    Scheme.Modules.dual L ≅ (Modules.sheafify X).obj ((toPMod X).obj (dualModel L)) :=
  Iso.refl _

noncomputable def dualIsoModel (L : X.Modules) : Scheme.Modules.dual L ≅ dualModel L :=
  dualIsoSheafifyModel L ≪≫
    SheafOfModules.sheafifyCounitIso X.sheaf.obj X.ringCatSheaf.property (dualModel L)

noncomputable def _root_.P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.TrivializationBelow.toPMod
    {L : X.Modules} {X₀ : (X.Opens)ᵒᵖ} (D : TrivializationBelow (R := X.sheaf.obj) L.val X₀) :
    TrivializationBelow (R := X.sheaf.obj) ((toPMod X).obj L) X₀ where
  gen f := D.gen f
  compat f g := D.compat f g
  bij f := D.bij f

scoped instance isIso_sheafify_map_ev_model (L : X.Modules) [Fact (Scheme.Modules.IsInvertible L)] :
    IsIso ((Modules.sheafify X).map (_root_.P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.ev (R := X.sheaf.obj) ((toPMod X).obj L))) := by
  have hW : (Opens.grothendieckTopology X).W ((PresheafOfModules.toPresheaf _).map
      (_root_.P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.ev (R := X.sheaf.obj) ((toPMod X).obj L))) :=
    W_ev (R := X.sheaf.obj) ((toPMod X).obj L) (fun V => ⟨trivSieve L V,
      trivSieve_mem L Fact.out V, fun W i hi => by obtain ⟨D⟩ := hi; exact ⟨D.toPMod⟩⟩)
  have h : ((MorphismProperty.isomorphisms _).inverseImage
      (PresheafOfModules.sheafification (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)))
      (_root_.P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.ev (R := X.sheaf.obj) ((toPMod X).obj L)) := by
    rw [← PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms
      (J := Opens.grothendieckTopology X) (R := X.ringCatSheaf) (𝟙 X.ringCatSheaf.obj)]
    exact hW
  exact h

noncomputable def tensorDualModelIso (L : X.Modules) [Fact (Scheme.Modules.IsInvertible L)] :
    L ⊗ dualModel L ≅ 𝟙_ X.Modules :=
  (Scheme.Modules.tensorIsoSheafify L (dualModel L)).symm ≪≫
    asIso ((Modules.sheafify X).map (_root_.P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.ev (R := X.sheaf.obj) ((toPMod X).obj L))) ≪≫
    SheafOfModules.sheafifyUnitIso X.sheaf.obj X.ringCatSheaf.property

noncomputable def tensorDualIso (L : X.Modules) [Fact (Scheme.Modules.IsInvertible L)] :
    L ⊗ Scheme.Modules.dual L ≅ 𝟙_ X.Modules :=
  (Iso.refl L ⊗ᵢ dualIsoModel L) ≪≫ tensorDualModelIso L

theorem isInvertible_dual (L : X.Modules) [Fact (Scheme.Modules.IsInvertible L)] :
    Scheme.Modules.IsInvertible (Scheme.Modules.dual L) := by
  refine ⟨fun x => ?_⟩
  obtain ⟨U, hxU, ⟨eU⟩⟩ := (Fact.out : Scheme.Modules.IsInvertible L).1 x
  refine ⟨U, hxU, ⟨?_⟩⟩
  exact (λ_ _).symm ≪≫ (eU.symm ⊗ᵢ Iso.refl _) ≪≫
    Functor.Monoidal.μIso (Modules.pullback U.ι) L (Scheme.Modules.dual L) ≪≫
    (Modules.pullback U.ι).mapIso (tensorDualIso L) ≪≫
    pullbackTensorUnitObjIso U.ι

end AlgebraicGeometry.Scheme.Modules
p2m_reactivate "P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.TrivializationBelow P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual P2MW.InvertibleSheafDualCore.PresheafOfModules P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry.Scheme P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.TrivializationBelow P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual P2MW.InvertibleSheafDualCore.PresheafOfModules P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry.Scheme P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry.Scheme.Modules"
p2m_reactivate "P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual.TrivializationBelow P2MW.InvertibleSheafDualCore.PresheafOfModules.InvertibleDual P2MW.InvertibleSheafDualCore.PresheafOfModules P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry.Scheme P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry.Scheme.Modules"

open _root_.AlgebraicGeometry _root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules _root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.AlgebraicGeometry.Scheme.Modules in

theorem solution {X : AlgebraicGeometry.Scheme.{u}} {L : X.Modules}
    (hL : AlgebraicGeometry.Scheme.Modules.IsInvertible L) :
    AlgebraicGeometry.Scheme.Modules.IsInvertible (AlgebraicGeometry.Scheme.Modules.dual L) ∧
      Nonempty (L ⊗ AlgebraicGeometry.Scheme.Modules.dual L ≅ 𝟙_ X.Modules) :=
  haveI : Fact (Scheme.Modules.IsInvertible L) := ⟨hL⟩
  ⟨isInvertible_dual L, ⟨tensorDualIso L⟩⟩

#print axioms P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_dual.solution
