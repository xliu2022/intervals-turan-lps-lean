/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.RingTheory.Unramified.LocalStructure
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_JacJ1Iface
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra

universe u

namespace IntervalsTuran.OriginalProof.Vendor.PicardScheme.FieldNsmul

theorem locallyQuasiFinite_of_formallyUnramified {X Y : Scheme.{u}} (g : X ⟶ Y)
    [FormallyUnramified g] [LocallyOfFiniteType g] : LocallyQuasiFinite g := by
  rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
  intro U V e
  have h₁ : RingHom.FormallyUnramified (g.appLE U V e).hom :=
    HasRingHomProperty.appLE (P := @FormallyUnramified) g inferInstance U V e
  have h₂ : RingHom.FiniteType (g.appLE U V e).hom :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) g inferInstance U V e
  algebraize [(g.appLE U V e).hom]
  show Algebra.QuasiFinite _ _
  infer_instance

theorem isFinite_schemeNsmul_of_isUnit {K : Type u} [Field K] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of K)} (L : GoodReductionJacobian.RelativeGroupLaw K f)
    (hA : GoodReductionJacobian.AbelianSchemePropertyBundle K f)
    (hc : L.IsCommutative) (n : ℕ) (hn : IsUnit (n : K)) :
    IsFinite (L.schemeNsmul n) := by
  haveI : IsProper f := hA.proper
  haveI : IsProper (L.schemeNsmul n ≫ f) := by
    rw [L.schemeNsmul_over]
    infer_instance
  haveI : IsProper (L.schemeNsmul n) := IsProper.of_comp _ f
  haveI : FormallyUnramified (L.schemeNsmul n) :=
    L.formallyUnramified_schemeNsmul_of_isUnit_of_isLocalRing (fun t x y => hc t x y) n hn
  haveI : LocallyQuasiFinite (L.schemeNsmul n) :=
    locallyQuasiFinite_of_formallyUnramified _
  exact IsFinite.of_isProper_of_locallyQuasiFinite _

end IntervalsTuran.OriginalProof.Vendor.PicardScheme.FieldNsmul

#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.FieldNsmul.locallyQuasiFinite_of_formallyUnramified
#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.FieldNsmul.isFinite_schemeNsmul_of_isUnit
