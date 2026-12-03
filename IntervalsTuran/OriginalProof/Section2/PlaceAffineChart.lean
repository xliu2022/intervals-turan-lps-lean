/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected affine-chart interfaces from TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a. The existing PlaceCenter
and LocalDifferential localization dictionary supply the proofs.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceLocalDifferentialAux

/-! # The original place on an affine Dedekind chart

The chart inclusion and center are identified with the already checked
generic center dictionary. Localization and center uniqueness preserve the
original valuation subring, field embedding and constant-field algebra.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IsDedekindDomain IsLocalRing

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable (v : Place K F) (A : Subalgebra K F)
variable (hA : (A : Set F) ⊆ (v.toValuationSubring : Set F))

@[reducible] def modelInclusion : A →+* v.toValuationSubring :=
  Subring.inclusion (show A.toSubring ≤ v.toValuationSubring.toSubring from hA)

@[simp] theorem coe_modelInclusion (a : A) :
    ((v.modelInclusion A hA a : v.toValuationSubring) : F) = (a : F) := rfl

@[reducible] def modelAlgebra : Algebra A v.toValuationSubring :=
  (v.modelInclusion A hA).toAlgebra

@[reducible] def centerIdeal : Ideal A :=
  letI := v.modelAlgebra A hA
  (IsLocalRing.maximalIdeal v.toValuationSubring).comap
    (algebraMap A v.toValuationSubring)

scoped instance centerIdeal_isPrime : (v.centerIdeal A hA).IsPrime :=
  letI := v.modelAlgebra A hA
  Ideal.comap_isPrime _ _

theorem centerIdeal_eq_center :
    v.centerIdeal A hA = center A v (fun a => hA a.property) := rfl

theorem modelAlgebra_isScalarTower :
    letI := v.modelAlgebra A hA
    IsScalarTower K A v.toValuationSubring := by
  letI := v.modelAlgebra A hA
  refine IsScalarTower.of_algebraMap_eq fun c => ?_
  apply Subtype.ext
  rfl

theorem centerIdeal_ne_bot_of_isFractionRing [IsDedekindDomain A] [IsFractionRing A F] :
    v.centerIdeal A hA ≠ ⊥ := by
  rw [centerIdeal_eq_center]
  exact center_ne_bot v (fun a => hA a.property)

theorem isLocalization_centerIdeal_of_isDedekindDomain
    [IsDedekindDomain A] [IsFractionRing A F] :
    letI := v.modelAlgebra A hA
    IsLocalization.AtPrime v.toValuationSubring (v.centerIdeal A hA) := by
  letI := v.modelAlgebra A hA
  exact LocalDifferential.isLocalization_valuationSubring v
    (centerHeightOneSpectrum A v (fun a => hA a.property))
    (fun _ => rfl) (toValuationSubring_eq_of_forall_mem v (fun a => hA a.property))
    (fun hr => mem_center_iff_ord_pos v (fun a => hA a.property) hr)

theorem eq_of_centerIdeal_eq (T : Subalgebra K F)
    [IsDedekindDomain T] [IsFractionRing T F]
    {v₁ v₂ : Place K F} (h₁ : (T : Set F) ⊆ (v₁.toValuationSubring : Set F))
    (h₂ : (T : Set F) ⊆ (v₂.toValuationSubring : Set F))
    (hP : v₁.centerIdeal T h₁ = v₂.centerIdeal T h₂) : v₁ = v₂ := by
  have hc : centerHeightOneSpectrum T v₁ (fun a => h₁ a.property) =
      centerHeightOneSpectrum T v₂ (fun a => h₂ a.property) := by
    apply HeightOneSpectrum.ext
    exact hP
  have heq : v₁.toValuationSubring = v₂.toValuationSubring := by
    rw [toValuationSubring_eq_of_forall_mem v₁ (fun a : T => h₁ a.property),
      toValuationSubring_eq_of_forall_mem v₂ (fun a : T => h₂ a.property), hc]
  cases v₁
  cases v₂
  cases heq
  rfl

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
