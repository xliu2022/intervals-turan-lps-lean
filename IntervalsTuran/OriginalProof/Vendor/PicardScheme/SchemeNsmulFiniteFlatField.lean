/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.SchemeNsmulFiniteField
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_AbelianSchemePropertyBundle_flat_of_isFinite

@[expose] public section

open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u

namespace IntervalsTuran.OriginalProof.Vendor.PicardScheme.FieldNsmul

theorem isFinite_and_flat_schemeNsmul_of_isUnit {K : Type u} [Field K] {A : Scheme.{u}}
    {f : A ⟶ Spec (CommRingCat.of K)} (L : RelativeGroupLaw K f)
    (hA : AbelianSchemePropertyBundle K f) (hc : L.IsCommutative)
    (n : ℕ) (hn : IsUnit (n : K)) :
    IsFinite (L.nsmul f n RelativeGroupLaw.idPoint).1 ∧
      Flat (L.nsmul f n RelativeGroupLaw.idPoint).1 := by
  haveI : IsFinite (L.schemeNsmul n) := isFinite_schemeNsmul_of_isUnit L hA hc n hn
  haveI : IsFinite (L.nsmul f n RelativeGroupLaw.idPoint).1 := ‹IsFinite (L.schemeNsmul n)›
  exact ⟨inferInstance, AbelianSchemePropertyBundle.flat_of_isFinite K hA
    (L.nsmul f n RelativeGroupLaw.idPoint)⟩

end IntervalsTuran.OriginalProof.Vendor.PicardScheme.FieldNsmul

#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.FieldNsmul.isFinite_and_flat_schemeNsmul_of_isUnit
