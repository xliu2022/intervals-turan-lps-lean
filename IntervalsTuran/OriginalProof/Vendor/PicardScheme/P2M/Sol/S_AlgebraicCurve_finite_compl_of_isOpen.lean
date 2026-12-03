/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicCurve_finite_compl_of_isOpen.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.NoetherianSpace
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_isClosed_singleton_of_ne_genericPoint
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

namespace P2MW.S_AlgebraicCurve_finite_compl_of_isOpen

universe u

open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

theorem solution
    {K : Type u} [Field K] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of K))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c] [QuasiCompact c]
    (U : C.Opens) (hU : (U : Set C).Nonempty) :
    ((U : Set C)ᶜ).Finite := by
  classical

  haveI : CompactSpace C := QuasiCompact.compactSpace_of_compactSpace c
  haveI : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  haveI : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian c
  haveI : IsNoetherian C := ⟨⟩

  have hη : genericPoint C ∈ U :=
    ((genericPoint_spec C).mem_open_set_iff U.isOpen).mpr (by simpa using hU)
  have hcl : ∀ x ∈ (U : Set C)ᶜ, IsClosed ({x} : Set C) := fun x hx =>
    AlgebraicCurve.isClosed_singleton_of_ne_genericPoint c x (by rintro rfl; exact hx hη)

  obtain ⟨S, hSfin, hSclosed, hSirr, hSU⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible U.isOpen.isClosed_compl
  rw [hSU]
  refine hSfin.sUnion fun t ht => ?_

  have hgen := (hSirr t ht).isGenericPoint_genericPoint (hSclosed t ht)
  set w := (hSirr t ht).genericPoint
  have hwU : w ∈ (U : Set C)ᶜ := by
    rw [hSU]; exact Set.mem_sUnion_of_mem hgen.mem ht
  have ht1 : t = {w} := by
    rw [← hgen.def, (hcl w hwU).closure_eq]
  rw [ht1]
  exact Set.finite_singleton w
