/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete source, statements and adaptations are retained in adapter-v0.21.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceAffineChart
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure

/-! # An integral affine chart for a separating transcendental parameter

The chart is the literal integral closure of K[t] inside the original field.
Its rings, fraction field and valuation-ring inclusions retain their original
scalar maps. Only the one chart needed for global differential support is used.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.TranscendentalIntegralChart

open AlgebraicCurve IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem isPrincipalIdealRing_adjoin {t : F} (ht : Transcendental K t) :
    IsPrincipalIdealRing (Algebra.adjoin K ({t} : Set F)) :=
  IsPrincipalIdealRing.of_surjective
    (Polynomial.algEquivOfTranscendental K t ht).toRingHom
    (Polynomial.algEquivOfTranscendental K t ht).surjective

@[reducible] def chart (K : Type*) {F : Type*} [Field K] [Field F] [Algebra K F]
    (t : F) : Subalgebra K F :=
  (integralClosure (Algebra.adjoin K ({t} : Set F)) F).restrictScalars K

theorem adjoin_le_chart (t : F) : Algebra.adjoin K ({t} : Set F) ≤ chart K t := by
  intro x hx
  show x ∈ integralClosure (Algebra.adjoin K ({t} : Set F)) F
  rw [mem_integralClosure_iff]
  exact isIntegral_algebraMap (R := Algebra.adjoin K ({t} : Set F)) (A := F)
    (x := ⟨x, hx⟩)

theorem chart_subset_valuationSubring_of_mem (v : Place K F) {t : F}
    (ht : t ∈ v.toValuationSubring) :
    (chart K t : Set F) ⊆ (v.toValuationSubring : Set F) := by
  let O : Subalgebra K F :=
    { v.toValuationSubring.toSubring with algebraMap_mem' := v.algebraMap_mem' }
  have hB : Algebra.adjoin K ({t} : Set F) ≤ O :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr ht)
  letI : Algebra (Algebra.adjoin K ({t} : Set F)) v.toValuationSubring :=
    v.modelAlgebra _ hB
  haveI : IsScalarTower (Algebra.adjoin K ({t} : Set F)) v.toValuationSubring F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  intro x hx
  have hint : IsIntegral (Algebra.adjoin K ({t} : Set F)) x := hx
  have hintO : IsIntegral v.toValuationSubring x :=
    hint.tower_top (A := v.toValuationSubring)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hintO
  exact hy ▸ y.2

theorem isDedekindDomain_chart {t : F} (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F] :
    IsDedekindDomain (chart K t) := by
  haveI := isPrincipalIdealRing_adjoin ht
  haveI : IsDedekindDomain (Algebra.adjoin K ({t} : Set F)) := inferInstance
  exact integralClosure.isDedekindDomain (Algebra.adjoin K ({t} : Set F)) K⟮t⟯ F

theorem isFractionRing_chart (t : F) [FiniteDimensional K⟮t⟯ F] :
    IsFractionRing (chart K t) F :=
  integralClosure.isFractionRing_of_finite_extension
    (A := Algebra.adjoin K ({t} : Set F)) K⟮t⟯ F

theorem moduleFinite_chart {t : F} (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F] :
    letI : Algebra (Algebra.adjoin K ({t} : Set F)) (chart K t) :=
      (Subalgebra.inclusion (adjoin_le_chart t)).toRingHom.toAlgebra
    Module.Finite (Algebra.adjoin K ({t} : Set F)) (chart K t) := by
  haveI := isPrincipalIdealRing_adjoin ht
  haveI : IsDedekindDomain (Algebra.adjoin K ({t} : Set F)) := inferInstance
  exact IsIntegralClosure.finite (A := Algebra.adjoin K ({t} : Set F))
    (K := K⟮t⟯) (L := F) (integralClosure (Algebra.adjoin K ({t} : Set F)) F)

end IntervalsTuran.OriginalProof.Section2.TranscendentalIntegralChart
