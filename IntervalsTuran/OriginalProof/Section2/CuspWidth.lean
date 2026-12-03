/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The actual cusp, width and generator construction is extracted verbatim from
TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, proof lines 59–160 of
S_ModularCurve_six_mul_level_mul_finrank_parabolicHoms_Gamma_add_eq.
See external-audit/adapter-v0.8/cusp-width/ for the complete source and patch.
-/
module

public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.Tactic.Abel

/-!
# Actual cusp widths and their generators

Cusps are the orbits of powers of the actual modular translation on the coset
space. Width is its minimal period. The divisibility criterion and character
values of cusp generators are proved independently of any rank or geometry
input. Only the finite cusp-type instance requires finite index.
-/

@[expose] public section

set_option autoImplicit false

open scoped MatrixGroups

namespace IntervalsTuran.OriginalProof.Section2.CuspWidth

open MulAction Function

section General

variable (Γ : Subgroup SL(2, ℤ))

abbrev Cusp : Type := orbitRel.Quotient (Subgroup.zpowers ModularGroup.T) (SL(2, ℤ) ⧸ Γ)

noncomputable scoped instance instFintypeCusp [Γ.FiniteIndex] : Fintype (Cusp Γ) := Fintype.ofFinite _

noncomputable def width (x : SL(2, ℤ) ⧸ Γ) : ℕ := minimalPeriod (ModularGroup.T • ·) x

theorem conj_zpow_mem_iff (g : SL(2, ℤ)) (n : ℤ) :
    g⁻¹ * ModularGroup.T ^ n * g ∈ Γ ↔ (width Γ (g : SL(2, ℤ) ⧸ Γ) : ℤ) ∣ n := by
  rw [mul_assoc, ← QuotientGroup.eq, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, eq_comm,
    zpow_smul_eq_iff_minimalPeriod_dvd]
  rfl

noncomputable def gen (g : SL(2, ℤ)) : SL(2, ℤ) :=
  g⁻¹ * ModularGroup.T ^ ((width Γ (g : SL(2, ℤ) ⧸ Γ) : ℕ) : ℤ) * g

theorem gen_mem (g : SL(2, ℤ)) : gen Γ g ∈ Γ :=
  (conj_zpow_mem_iff Γ g (width Γ (g : SL(2, ℤ) ⧸ Γ))).mpr (dvd_refl _)

noncomputable def genΓ (g : SL(2, ℤ)) : Γ := ⟨gen Γ g, gen_mem Γ g⟩

variable {Γ}

theorem conj_conj (g γ₀ : SL(2, ℤ)) (n m : ℤ) :
    (ModularGroup.T ^ n * g * γ₀)⁻¹ * ModularGroup.T ^ m * (ModularGroup.T ^ n * g * γ₀) =
      γ₀⁻¹ * (g⁻¹ * ModularGroup.T ^ m * g) * γ₀ := by
  have hc : ModularGroup.T ^ m * ModularGroup.T ^ n = ModularGroup.T ^ n * ModularGroup.T ^ m :=
    zpow_mul_comm _ _ _
  simp only [mul_inv_rev, mul_assoc]
  rw [← mul_assoc (ModularGroup.T ^ m) (ModularGroup.T ^ n), hc, mul_assoc (ModularGroup.T ^ n),
    inv_mul_cancel_left]

theorem exists_of_mem_orbit {g g' : SL(2, ℤ)}
    (h : (g' : SL(2, ℤ) ⧸ Γ) ∈ orbit (Subgroup.zpowers ModularGroup.T) (g : SL(2, ℤ) ⧸ Γ)) :
    ∃ (n : ℤ) (γ₀ : SL(2, ℤ)), γ₀ ∈ Γ ∧ g' = ModularGroup.T ^ n * g * γ₀ := by
  obtain ⟨⟨k, hk⟩, hk'⟩ := h
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hk
  refine ⟨n, (ModularGroup.T ^ n * g)⁻¹ * g', ?_, by rw [mul_inv_cancel_left]⟩
  rw [← QuotientGroup.eq]
  change ModularGroup.T ^ n • (g : SL(2, ℤ) ⧸ Γ) = g' at hk'
  rw [MulAction.Quotient.smul_coe, smul_eq_mul] at hk'
  exact hk'

theorem width_eq_of_mem_orbit {g g' : SL(2, ℤ)}
    (h : (g' : SL(2, ℤ) ⧸ Γ) ∈ orbit (Subgroup.zpowers ModularGroup.T) (g : SL(2, ℤ) ⧸ Γ)) :
    width Γ (g' : SL(2, ℤ) ⧸ Γ) = width Γ (g : SL(2, ℤ) ⧸ Γ) := by
  obtain ⟨n, γ₀, hγ₀, rfl⟩ := exists_of_mem_orbit h
  have key : ∀ m : ℤ, (ModularGroup.T ^ n * g * γ₀)⁻¹ * ModularGroup.T ^ m *
      (ModularGroup.T ^ n * g * γ₀) ∈ Γ ↔ g⁻¹ * ModularGroup.T ^ m * g ∈ Γ := by
    intro m
    rw [conj_conj, Subgroup.mul_mem_cancel_right _ hγ₀,
      Subgroup.mul_mem_cancel_left _ (Γ.inv_mem hγ₀)]
  apply Nat.dvd_antisymm
  · have := (conj_zpow_mem_iff Γ (ModularGroup.T ^ n * g * γ₀) (width Γ (g : SL(2, ℤ) ⧸ Γ))).mp
      ((key _).mpr ((conj_zpow_mem_iff Γ g _).mpr (dvd_refl _)))
    exact Int.natCast_dvd_natCast.mp this
  · have := (conj_zpow_mem_iff Γ g
      (width Γ ((ModularGroup.T ^ n * g * γ₀ : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ))).mp
      ((key _).mp ((conj_zpow_mem_iff Γ _ _).mpr (dvd_refl _)))
    exact Int.natCast_dvd_natCast.mp this

variable {A : Type*} [AddCommGroup A] (φ : Additive Γ →+ A)

theorem apply_gen_eq_of_mem_orbit {g g' : SL(2, ℤ)}
    (h : (g' : SL(2, ℤ) ⧸ Γ) ∈ orbit (Subgroup.zpowers ModularGroup.T) (g : SL(2, ℤ) ⧸ Γ)) :
    φ (Additive.ofMul (genΓ Γ g')) = φ (Additive.ofMul (genΓ Γ g)) := by
  have hw := width_eq_of_mem_orbit h
  obtain ⟨n, γ₀, hγ₀, rfl⟩ := exists_of_mem_orbit h
  have hconj : genΓ Γ (ModularGroup.T ^ n * g * γ₀) = ⟨γ₀, hγ₀⟩⁻¹ * genΓ Γ g * ⟨γ₀, hγ₀⟩ := by
    apply Subtype.ext
    simp only [genΓ, gen, Subgroup.coe_mul, Subgroup.coe_inv, hw]
    exact conj_conj g γ₀ n _
  rw [hconj, ofMul_mul, ofMul_mul, ofMul_inv, map_add, map_add, map_neg]
  abel

theorem apply_conj_zpow {g : SL(2, ℤ)} {n : ℤ} (hn : g⁻¹ * ModularGroup.T ^ n * g ∈ Γ) :
    ∃ t : ℤ, φ (Additive.ofMul (⟨_, hn⟩ : Γ)) = t • φ (Additive.ofMul (genΓ Γ g)) := by
  obtain ⟨t, ht⟩ := (conj_zpow_mem_iff Γ g n).mp hn
  refine ⟨t, ?_⟩
  have : (⟨_, hn⟩ : Γ) = genΓ Γ g ^ t := by
    apply Subtype.ext
    simp only [Subgroup.coe_zpow, genΓ, gen]
    rw [ht, zpow_mul]
    have := (conj_zpow (a := g⁻¹)
      (b := ModularGroup.T ^ ((width Γ (g : SL(2, ℤ) ⧸ Γ) : ℕ) : ℤ)) (i := t))
    rw [inv_inv] at this
    exact this.symm
  rw [this, ofMul_zpow, map_zsmul]

variable [Γ.FiniteIndex]

noncomputable def cuspGen (q : Cusp Γ) : Γ :=
  ⟨q.out.out⁻¹ * ModularGroup.T ^ minimalPeriod (ModularGroup.T • ·) q.out * q.out.out,
    QuotientGroup.out_conj_pow_minimalPeriod_mem Γ ModularGroup.T q.out⟩

omit [Γ.FiniteIndex] in
theorem cuspGen_eq (q : Cusp Γ) : cuspGen q = genΓ Γ q.out.out := by
  apply Subtype.ext
  simp only [cuspGen, genΓ, gen, width, QuotientGroup.out_eq', zpow_natCast]

end General

end IntervalsTuran.OriginalProof.Section2.CuspWidth
