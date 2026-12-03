/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under the Apache License, Version 2.0; see LICENSE.

Source: TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. Complete source and exact
patch are retained in external-audit/adapter-v0.13/fixed-field-lift/.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Fixed simple subfields and lifted algebra automorphisms

An endomorphism fixing a generator fixes its simple intermediate field; a
finite extension over that field makes the endomorphism integral. An action
fixing an intermediate field lifts to algebra automorphisms over that field,
and the kernel controls precisely when a power of a lifted element is one.

This module supplies the general field-theoretic lift. It does not construct
the action on the actual level-N modular function field.
-/

@[expose] public section

set_option autoImplicit false

open scoped IntermediateField

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FixedFieldLift

section Orbit

variable {L : Type*} [Field L] [Algebra ℂ L]

theorem apply_eq_self_of_mem_adjoin (ψ : L →ₐ[ℂ] L) (t : L) (hψ : ψ t = t) {x : L}
    (hx : x ∈ ℂ⟮t⟯) : ψ x = x := by
  let S : IntermediateField ℂ L := (AlgHom.equalizer ψ (AlgHom.id ℂ L)).toIntermediateField
    (fun y hy => by
      rw [AlgHom.mem_equalizer] at hy ⊢
      simp only [AlgHom.coe_id, id_eq] at hy ⊢
      rw [map_inv₀, hy])
  have hle : ℂ⟮t⟯ ≤ S := by
    rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    change t ∈ AlgHom.equalizer ψ (AlgHom.id ℂ L)
    rw [AlgHom.mem_equalizer]
    simpa using hψ
  have := hle hx
  change x ∈ AlgHom.equalizer ψ (AlgHom.id ℂ L) at this
  rw [AlgHom.mem_equalizer] at this
  simpa using this

theorem isIntegral_of_apply_eq (t : L) [FiniteDimensional ℂ⟮t⟯ L] (ψ : L →ₐ[ℂ] L)
    (hψ : ψ t = t) : ψ.toRingHom.IsIntegral := by
  intro y
  have hy : IsIntegral ℂ⟮t⟯ y := IsIntegral.of_finite ℂ⟮t⟯ y
  refine ⟨(minpoly ℂ⟮t⟯ y).map (algebraMap ℂ⟮t⟯ L), (minpoly.monic hy).map _, ?_⟩
  rw [Polynomial.eval₂_map]
  have hcomp : ψ.toRingHom.comp (algebraMap ℂ⟮t⟯ L) = algebraMap ℂ⟮t⟯ L := by
    ext e
    exact apply_eq_self_of_mem_adjoin ψ t hψ e.2
  rw [hcomp]
  exact minpoly.aeval ℂ⟮t⟯ y

theorem adjoin_inv_eq (t : L) : ℂ⟮t⁻¹⟯ = ℂ⟮t⟯ := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    exact IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self ℂ t)
  · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
    have := IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self ℂ t⁻¹)
    rwa [inv_inv] at this

theorem finiteDimensional_congr {E₁ E₂ : IntermediateField ℂ L} (h : E₁ = E₂)
    [FiniteDimensional E₁ L] : FiniteDimensional E₂ L := by subst h; assumption

theorem isGalois_congr {E₁ E₂ : IntermediateField ℂ L} (h : E₁ = E₂) [IsGalois E₁ L] :
    IsGalois E₂ L := by subst h; assumption

theorem finrank_congr {E₁ E₂ : IntermediateField ℂ L} (h : E₁ = E₂) :
    Module.finrank E₁ L = Module.finrank E₂ L := by subst h; rfl

end Orbit

section Lift

variable {L : Type*} [Field L] [Algebra ℂ L]

def liftE (E' : IntermediateField ℂ L) (φ : L ≃ₐ[ℂ] L) (hφ : ∀ x ∈ E', φ x = x) : L ≃ₐ[E'] L :=
  { φ.toRingEquiv with commutes' := fun e => hφ e e.2 }

@[scoped simp]
theorem liftE_apply (E' : IntermediateField ℂ L) (φ : L ≃ₐ[ℂ] L) (hφ : ∀ x ∈ E', φ x = x) (x : L) :
    liftE E' φ hφ x = φ x := rfl

theorem restrictScalars_liftE (E' : IntermediateField ℂ L) (φ : L ≃ₐ[ℂ] L) (hφ : ∀ x ∈ E', φ x = x) :
    (liftE E' φ hφ).restrictScalars ℂ = φ :=
  AlgEquiv.ext fun _ => rfl

def liftHom {Γ : Type*} [Group Γ] (E' : IntermediateField ℂ L) (σ : Γ →* (L ≃ₐ[ℂ] L))
    (hσ : ∀ (γ : Γ), ∀ x ∈ E', σ γ x = x) : Γ →* (L ≃ₐ[E'] L) where
  toFun γ := liftE E' (σ γ) (hσ γ)
  map_one' := by ext x; simp
  map_mul' γ δ := by ext x; simp

theorem restrictScalars_liftHom {Γ : Type*} [Group Γ] (E' : IntermediateField ℂ L)
    (σ : Γ →* (L ≃ₐ[ℂ] L)) (hσ : ∀ (γ : Γ), ∀ x ∈ E', σ γ x = x) (γ : Γ) :
    (liftHom E' σ hσ γ).restrictScalars ℂ = σ γ :=
  restrictScalars_liftE E' (σ γ) (hσ γ)

theorem liftHom_pow_eq_one_iff {Γ : Type*} [Group Γ] (E' : IntermediateField ℂ L)
    (σ : Γ →* (L ≃ₐ[ℂ] L)) (hσ : ∀ (γ : Γ), ∀ x ∈ E', σ γ x = x) (γ : Γ) (n : ℕ) :
    liftHom E' σ hσ γ ^ n = 1 ↔ γ ^ n ∈ σ.ker := by
  rw [← map_pow, MonoidHom.mem_ker]
  constructor
  · intro h
    have := congrArg (AlgEquiv.restrictScalars ℂ) h
    rw [restrictScalars_liftHom] at this
    rw [this]
    ext x
    rfl
  · intro h
    ext x
    change σ (γ ^ n) x = x
    rw [h]
    rfl

end Lift

end IntervalsTuran.OriginalProof.Section2.FixedFieldLift
