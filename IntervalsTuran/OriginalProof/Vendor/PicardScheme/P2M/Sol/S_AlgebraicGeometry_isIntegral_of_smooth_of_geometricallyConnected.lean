/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptations copyright (c) 2026 Xizhi Liu. Released under Apache 2.0, see LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_isIntegral_of_smooth_of_geometricallyConnected.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Smooth_isRegularLocalRing_stalk
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_IsRegularLocalRing_isDomain
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
namespace P2MW.S_AlgebraicGeometry_isIntegral_of_smooth_of_geometricallyConnected
attribute [-simp] RegularLocalRingQuotientAscent.dualNumberFst_apply

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem solution
    (k : Type u) [Field k] [IsAlgClosed k] {X : Scheme.{u}} (t : X ⟶ Spec (CommRingCat.of k))
    (hsm : Smooth t) (hgc : GeometricallyConnected t)
    (e : Spec (CommRingCat.of k) ⟶ X) (he : e ≫ t = 𝟙 _) :
    IsIntegral X := by
  haveI := hsm
  haveI := hgc
  haveI : LocallyOfFiniteType t := inferInstance
  haveI : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian t
  haveI : ConnectedSpace X := by
    exact GeometricallyConnected.connectedSpace_of_subsingleton t
  exact AlgebraicGeometry.isIntegral_of_isLocallyNoetherian_of_connectedSpace_of_forall_isDomain_stalk X
    fun x => by
      haveI := AlgebraicGeometry.Smooth.isRegularLocalRing_stalk (f := t) x
      exact IsRegularLocalRing.isDomain _

#print axioms P2MW.S_AlgebraicGeometry_isIntegral_of_smooth_of_geometricallyConnected.solution
