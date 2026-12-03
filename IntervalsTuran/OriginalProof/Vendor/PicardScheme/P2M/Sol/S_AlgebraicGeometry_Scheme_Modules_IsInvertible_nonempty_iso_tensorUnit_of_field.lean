/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_field.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativePicardFunctor
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_SheafOfModules_Monoidal
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_IsInvertible_nonempty_iso_tensorUnit_of_field

set_option autoImplicit false

universe u

p2m_open "CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry"

theorem solution
    (k : Type u) [Field k] (L : (Spec (CommRingCat.of k)).Modules) (hL : Scheme.Modules.IsInvertible L) :
    Nonempty (L ≅ 𝟙_ (Spec (CommRingCat.of k)).Modules) := by
  obtain ⟨U, hxU, ⟨e⟩⟩ := hL.exists_trivialization (IsLocalRing.closedPoint k)
  have hrange : Set.range (𝟙 (Spec (CommRingCat.of k)) : Spec (CommRingCat.of k) ⟶ _).base ⊆
      Set.range U.ι.base := by
    rintro y -
    rw [Scheme.Opens.range_ι]
    have : y = IsLocalRing.closedPoint k := Subsingleton.elim _ _
    rw [this]; exact hxU
  let g : Spec (CommRingCat.of k) ⟶ U := IsOpenImmersion.lift U.ι (𝟙 _) hrange
  have hg : g ≫ U.ι = 𝟙 _ := IsOpenImmersion.lift_fac _ _ _
  exact ⟨(Scheme.Modules.pullbackId _).symm.app L ≪≫
    (Scheme.Modules.pullbackCongr hg.symm).app L ≪≫
    ((Scheme.Modules.pullbackComp g U.ι).app L).symm ≪≫
    (Scheme.Modules.pullback g).mapIso e ≪≫
    Scheme.Modules.pullbackUnitIso g⟩
