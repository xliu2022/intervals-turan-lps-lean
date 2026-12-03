/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriods.ParabolicPlusMinus
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Adjoining minus one preserves the actual parabolic-character module

Restriction along the actual subgroup inclusion is linear. The proved unique
extension of parabolic characters makes restriction bijective, giving a linear
equivalence and equality of both cardinal ranks and natural-number finranks.

The target may have additive torsion. No finite-index, finite-dimensionality,
freeness or characteristic-zero hypothesis is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace ModularCurve.Period

open scoped MatrixGroups

variable (R : Type*) [Semiring R] (Γ : Subgroup SL(2, ℤ))
  (A : Type*) [AddCommGroup A] [Module R A]

/-- Restrict an actual parabolic character across the inclusion into the
subgroup obtained by adjoining minus one. -/
def restrictSupZpowersNegOne :
    parabolicHoms R (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) A →ₗ[R]
      parabolicHoms R Γ A where
  toFun φ := ⟨φ.1.comp (Subgroup.inclusion le_sup_left).toAdditive, by
    intro γ hγ
    exact φ.2 ⟨γ, Subgroup.mem_sup_left γ.2⟩ hγ⟩
  map_add' φ ψ := by
    apply Subtype.ext
    exact AddMonoidHom.ext fun _ => rfl
  map_smul' r φ := by
    apply Subtype.ext
    exact AddMonoidHom.ext fun _ => rfl

@[simp] theorem restrictSupZpowersNegOne_apply
    (φ : parabolicHoms R (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) A) (γ : Γ) :
    (restrictSupZpowersNegOne R Γ A φ).1 (Additive.ofMul γ) =
      φ.1 (Additive.ofMul ⟨(γ : SL(2, ℤ)), Subgroup.mem_sup_left γ.2⟩) := rfl

/-- Unique extension supplies both injectivity and surjectivity of restriction. -/
theorem restrictSupZpowersNegOne_bijective :
    Function.Bijective (restrictSupZpowersNegOne R Γ A) := by
  constructor
  · intro φ χ h
    let ψ := restrictSupZpowersNegOne R Γ A φ
    obtain ⟨η, _, hη⟩ :=
      existsUnique_isParabolicHom_sup_zpowers_neg_one_apply_eq Γ A ψ.1 ψ.2
    apply Subtype.ext
    apply (hη φ.1 ⟨φ.2, fun _ => rfl⟩).trans
    apply (hη χ.1 ⟨χ.2, ?_⟩).symm
    intro γ
    exact (congrArg (fun f : parabolicHoms R Γ A => f.1 (Additive.ofMul γ)) h).symm
  · intro ψ
    obtain ⟨φ, ⟨hφ, hφψ⟩, _⟩ :=
      existsUnique_isParabolicHom_sup_zpowers_neg_one_apply_eq Γ A ψ.1 ψ.2
    refine ⟨⟨φ, hφ⟩, ?_⟩
    apply Subtype.ext
    exact AddMonoidHom.ext fun γ => hφψ (Additive.toMul γ)

/-- The actual restriction equivalence. Its inverse is the unique parabolic
extension, including when the target has additive torsion. -/
def parabolicHomsSupZpowersNegOneEquiv :
    parabolicHoms R (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) A ≃ₗ[R]
      parabolicHoms R Γ A :=
  LinearEquiv.ofBijective (restrictSupZpowersNegOne R Γ A)
    (restrictSupZpowersNegOne_bijective R Γ A)

@[simp] theorem parabolicHomsSupZpowersNegOneEquiv_apply
    (φ : parabolicHoms R (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) A) (γ : Γ) :
    (parabolicHomsSupZpowersNegOneEquiv R Γ A φ).1 (Additive.ofMul γ) =
      φ.1 (Additive.ofMul ⟨(γ : SL(2, ℤ)), Subgroup.mem_sup_left γ.2⟩) := rfl

@[simp] theorem parabolicHomsSupZpowersNegOneEquiv_symm_apply
    (ψ : parabolicHoms R Γ A) (γ : Γ) :
    ((parabolicHomsSupZpowersNegOneEquiv R Γ A).symm ψ).1
        (Additive.ofMul ⟨(γ : SL(2, ℤ)), Subgroup.mem_sup_left γ.2⟩) =
      ψ.1 (Additive.ofMul γ) := by
  exact congrArg (fun f : parabolicHoms R Γ A => f.1 (Additive.ofMul γ))
    ((parabolicHomsSupZpowersNegOneEquiv R Γ A).apply_symm_apply ψ)

/-- Equality of actual cardinal ranks, without a finiteness hypothesis. -/
theorem rank_parabolicHoms_sup_zpowers_neg_one :
    Module.rank R (parabolicHoms R (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) A) =
      Module.rank R (parabolicHoms R Γ A) :=
  (parabolicHomsSupZpowersNegOneEquiv R Γ A).rank_eq

/-- Equality of actual finranks, in particular for integer, real or rational
parabolic characters. No finite-dimensionality is supplied by the caller. -/
theorem finrank_parabolicHoms_sup_zpowers_neg_one :
    Module.finrank R (parabolicHoms R (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))) A) =
      Module.finrank R (parabolicHoms R Γ A) :=
  (parabolicHomsSupZpowersNegOneEquiv R Γ A).finrank_eq

end ModularCurve.Period
