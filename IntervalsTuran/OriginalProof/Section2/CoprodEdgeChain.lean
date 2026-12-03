/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The actual free-product edge-chain construction is extracted verbatim from
TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, proof lines 19–177 of
S_Monoid_CoprodI_exists_addMonoidHom_conj_pow_minimalPeriod_eq_of_finsum_eq_zero.
See external-audit/adapter-v0.9/coprod-edge-chain/ for the complete source and patch.
-/
module

public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.CoprodI
public import Mathlib.GroupTheory.SemidirectProduct

/-!
# Edge chains on an actual free product

A semidirect-product section supplies a chain-valued cocycle on the free product
of two groups. Projection to cosets turns its restriction to any subgroup into
an additive homomorphism. The construction and its conjugation formula require
neither finite index nor freeness of the subgroup.
-/

@[expose] public section

set_option autoImplicit false

open Subgroup Monoid Monoid.CoprodI MulAction

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.BassSerreCusp

section EdgeChain

variable {G : Fin 2 → Type*} [∀ i, Group (G i)]

def lTransl (g : CoprodI G) : (CoprodI G →₀ ℤ) →+ (CoprodI G →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (g * ·)

@[scoped simp] theorem lTransl_single (g x : CoprodI G) (n : ℤ) :
    lTransl g (Finsupp.single x n) = Finsupp.single (g * x) n :=
  Finsupp.mapDomain_single

@[scoped simp] theorem lTransl_one_apply (f : CoprodI G →₀ ℤ) : lTransl 1 f = f := by
  show Finsupp.mapDomain (1 * ·) f = f
  rw [show ((1 : CoprodI G) * ·) = id from funext fun x => one_mul x]
  exact Finsupp.mapDomain_id

theorem lTransl_mul_apply (g₁ g₂ : CoprodI G) (f : CoprodI G →₀ ℤ) :
    lTransl (g₁ * g₂) f = lTransl g₁ (lTransl g₂ f) := by
  show Finsupp.mapDomain (g₁ * g₂ * ·) f
      = Finsupp.mapDomain (g₁ * ·) (Finsupp.mapDomain (g₂ * ·) f)
  rw [← Finsupp.mapDomain_comp]
  simp only [Function.comp_def, mul_assoc]

def lTranslAddAut (g : CoprodI G) : AddAut (CoprodI G →₀ ℤ) where
  toFun := lTransl g
  invFun := lTransl g⁻¹
  left_inv f := by rw [← lTransl_mul_apply, inv_mul_cancel, lTransl_one_apply]
  right_inv f := by rw [← lTransl_mul_apply, mul_inv_cancel, lTransl_one_apply]
  map_add' := (lTransl g).map_add

def lTranslMulAut : CoprodI G →* MulAut (Multiplicative (CoprodI G →₀ ℤ)) where
  toFun g := AddEquiv.toMultiplicative (lTranslAddAut g)
  map_one' := MulEquiv.ext fun f => Multiplicative.toAdd.injective
    (lTransl_one_apply (Multiplicative.toAdd f))
  map_mul' g₁ g₂ := MulEquiv.ext fun f => Multiplicative.toAdd.injective
    (lTransl_mul_apply g₁ g₂ (Multiplicative.toAdd f))

@[scoped simp] theorem toAdd_lTranslMulAut (g : CoprodI G)
    (f : Multiplicative (CoprodI G →₀ ℤ)) :
    Multiplicative.toAdd (lTranslMulAut g f) = lTransl g (Multiplicative.toAdd f) := rfl

abbrev ChainCarrier (G : Fin 2 → Type*) [∀ i, Group (G i)] : Type _ :=
  SemidirectProduct (Multiplicative (CoprodI G →₀ ℤ)) (CoprodI G) lTranslMulAut

def factorOneSect : G 1 →* ChainCarrier G where
  toFun a := ⟨Multiplicative.ofAdd
      (Finsupp.single 1 1 - Finsupp.single (CoprodI.of a) 1 : CoprodI G →₀ ℤ),
    CoprodI.of a⟩
  map_one' := by
    refine SemidirectProduct.ext ?_ ?_
    · show Multiplicative.ofAdd (Finsupp.single 1 1 - Finsupp.single (of (1 : G 1)) 1) = 1
      rw [map_one, sub_self]; rfl
    · exact map_one _
  map_mul' a b := by
    refine SemidirectProduct.ext ?_ (map_mul CoprodI.of a b)
    show Multiplicative.ofAdd
        (Finsupp.single 1 1 - Finsupp.single (of (a * b)) 1 : CoprodI G →₀ ℤ) =
      Multiplicative.ofAdd (Finsupp.single 1 1 - Finsupp.single (of a) 1) *
        lTranslMulAut (of a)
          (Multiplicative.ofAdd (Finsupp.single 1 1 - Finsupp.single (of b) 1))
    apply Multiplicative.toAdd.injective
    rw [toAdd_mul, toAdd_lTranslMulAut, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd,
      map_sub, lTransl_single, lTransl_single, mul_one, map_mul,
      sub_add_sub_cancel]

def chainSect : CoprodI G →* ChainCarrier G :=
  CoprodI.lift fun i =>
    match i with
    | 0 => SemidirectProduct.inr.comp CoprodI.of
    | 1 => factorOneSect

@[scoped simp] theorem chainSect_right (g : CoprodI G) : (chainSect g).right = g := by
  have h : SemidirectProduct.rightHom.comp chainSect = MonoidHom.id (CoprodI G) := by
    refine CoprodI.ext_hom _ _ fun i => ?_
    match i with
    | 0 => ext a; rfl
    | 1 => ext a; rfl
  exact DFunLike.congr_fun h g

def edgeChain (g : CoprodI G) : CoprodI G →₀ ℤ :=
  Multiplicative.toAdd (chainSect g).left

@[scoped simp] theorem edgeChain_one : edgeChain (1 : CoprodI G) = 0 := by
  unfold edgeChain; rw [map_one]; rfl

theorem edgeChain_mul (g₁ g₂ : CoprodI G) :
    edgeChain (g₁ * g₂) = edgeChain g₁ + lTransl g₁ (edgeChain g₂) := by
  unfold edgeChain
  rw [map_mul, SemidirectProduct.mul_left, chainSect_right, toAdd_mul, toAdd_lTranslMulAut]

@[scoped simp] theorem edgeChain_of_zero (a : G 0) :
    edgeChain (CoprodI.of a : CoprodI G) = 0 := by
  unfold edgeChain chainSect
  rw [CoprodI.lift_of]
  rfl

@[scoped simp] theorem edgeChain_of_one (a : G 1) :
    edgeChain (CoprodI.of a : CoprodI G)
      = Finsupp.single 1 1 - Finsupp.single (CoprodI.of a) 1 := by
  unfold edgeChain chainSect
  rw [CoprodI.lift_of]
  rfl

theorem edgeChain_inv (g : CoprodI G) :
    edgeChain g⁻¹ = -lTransl g⁻¹ (edgeChain g) := by
  have h := edgeChain_mul g⁻¹ g
  rw [inv_mul_cancel, edgeChain_one, eq_comm, add_eq_zero_iff_eq_neg] at h
  exact h

theorem edgeChain_of_zero_mul_of_one (a : G 0) (b : G 1) :
    edgeChain (CoprodI.of a * CoprodI.of b : CoprodI G)
      = Finsupp.single (CoprodI.of a) 1 - Finsupp.single (CoprodI.of a * CoprodI.of b) 1 := by
  rw [edgeChain_mul, edgeChain_of_zero, edgeChain_of_one, zero_add, map_sub,
    lTransl_single, lTransl_single, mul_one]

variable (H : Subgroup (CoprodI G))

def projChain : (CoprodI G →₀ ℤ) →+ (CoprodI G ⧸ H →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom (fun g => (QuotientGroup.mk g⁻¹ : CoprodI G ⧸ H))

@[scoped simp] theorem projChain_single (g : CoprodI G) (n : ℤ) :
    projChain H (Finsupp.single g n) = Finsupp.single (QuotientGroup.mk g⁻¹) n :=
  Finsupp.mapDomain_single

theorem projChain_lTransl_of_mem (h : CoprodI G) (hh : h ∈ H) (f : CoprodI G →₀ ℤ) :
    projChain H (lTransl h f) = projChain H f := by
  show Finsupp.mapDomain _ (Finsupp.mapDomain _ f) = Finsupp.mapDomain _ f
  rw [← Finsupp.mapDomain_comp]
  congr 1
  ext x
  show (QuotientGroup.mk (h * x)⁻¹ : CoprodI G ⧸ H) = QuotientGroup.mk x⁻¹
  rw [eq_comm, QuotientGroup.eq, mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]
  exact inv_mem hh

def edgeChainHom : Additive H →+ (CoprodI G ⧸ H →₀ ℤ) where
  toFun h := projChain H (edgeChain ((Additive.toMul h : H) : CoprodI G))
  map_zero' := by
    show projChain H (edgeChain ((1 : H) : CoprodI G)) = 0
    rw [OneMemClass.coe_one, edgeChain_one, map_zero]
  map_add' h₁ h₂ := by
    show projChain H (edgeChain ((Additive.toMul h₁ * Additive.toMul h₂ : H) : CoprodI G)) = _
    rw [Subgroup.coe_mul, edgeChain_mul, map_add,
      projChain_lTransl_of_mem H _ (Additive.toMul h₁).2]

theorem edgeChainHom_apply (h : H) :
    edgeChainHom H (Additive.ofMul h) = projChain H (edgeChain (h : CoprodI G)) := rfl

theorem edgeChain_conj_expand (σ η : CoprodI G) :
    edgeChain (σ * η * σ⁻¹)
      = edgeChain σ + lTransl σ (edgeChain η)
        - lTransl (σ * η * σ⁻¹) (edgeChain σ) := by
  rw [edgeChain_mul (σ * η) σ⁻¹, edgeChain_mul σ η, edgeChain_inv, map_neg,
    ← lTransl_mul_apply, sub_eq_add_neg, add_assoc]

theorem edgeChainHom_conj (σ η : CoprodI G) (hmem : σ * η * σ⁻¹ ∈ H) :
    edgeChainHom H (Additive.ofMul ⟨σ * η * σ⁻¹, hmem⟩)
      = projChain H (lTransl σ (edgeChain η)) := by
  rw [edgeChainHom_apply]
  show projChain H (edgeChain (σ * η * σ⁻¹)) = projChain H (lTransl σ (edgeChain η))
  rw [edgeChain_conj_expand, map_sub, map_add,
    projChain_lTransl_of_mem H _ hmem, add_sub_cancel_left]

end EdgeChain

end IntervalsTuran.OriginalProof.Section2.BassSerreCusp
