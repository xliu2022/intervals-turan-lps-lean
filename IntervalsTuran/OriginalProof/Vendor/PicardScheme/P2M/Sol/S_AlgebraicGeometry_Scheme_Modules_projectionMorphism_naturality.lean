/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_projectionMorphism_naturality.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_SheafOfModules_Monoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesPullbackMonoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesProjectionMorphism
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
p2m_native_aliases

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_projectionMorphism_naturality

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    {Z X : Scheme.{u}} (i : Z ⟶ X) {F F' : X.Modules} (φ : F ⟶ F') :
    Scheme.Modules.projectionMorphism i F ≫
        (Scheme.Modules.pushforward i).map ((Scheme.Modules.pullback i).map φ) =
      ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules) ◁ φ) ≫ Scheme.Modules.projectionMorphism i F' := by

  have hmate : Scheme.Modules.projectionMorphismMate i F ≫ (Scheme.Modules.pullback i).map φ =
      (Scheme.Modules.pullback i).map ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules) ◁ φ) ≫
        Scheme.Modules.projectionMorphismMate i F' := by
    rw [Scheme.Modules.projectionMorphismMate_def, Scheme.Modules.projectionMorphismMate_def,
      Functor.Monoidal.μIso_inv, Functor.Monoidal.μIso_inv]
    simp only [Category.assoc]

    have s1 : ∀ {M M' : Z.Modules} (ψ : M ⟶ M') (W : Z.Modules) (c : W ⟶ 𝟙_ Z.Modules),
        c ▷ M ≫ (λ_ M).hom ≫ ψ = W ◁ ψ ≫ c ▷ M' ≫ (λ_ M').hom := by
      intro M M' ψ W c
      exact ((MonoidalCategory.whisker_exchange_assoc c ψ (λ_ M').hom).symm ▸
        congrArg (fun t => c ▷ M ≫ t) (MonoidalCategory.leftUnitor_naturality ψ).symm :)
    exact (congrArg (fun t => Functor.OplaxMonoidal.δ (Scheme.Modules.pullback i) _ _ ≫ t) (s1 _ _ _)).trans
      (Functor.OplaxMonoidal.δ_natural_right_assoc (Scheme.Modules.pullback i) _ φ _)

  have e1 := Adjunction.homEquiv_naturality_right (Scheme.Modules.pullbackPushforwardAdjunction i)
    (Scheme.Modules.projectionMorphismMate i F) ((Scheme.Modules.pullback i).map φ)
  have e2 := Adjunction.homEquiv_naturality_left (Scheme.Modules.pullbackPushforwardAdjunction i)
    ((Scheme.Modules.pushforward i).obj (𝟙_ Z.Modules) ◁ φ) (Scheme.Modules.projectionMorphismMate i F')
  exact e1.symm.trans ((congrArg _ hmate).trans e2)
