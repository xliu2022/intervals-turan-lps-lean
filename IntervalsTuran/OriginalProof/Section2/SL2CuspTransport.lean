/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Source: TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. Complete source, licenses and
an exact patch are retained in external-audit/adapter-v0.11/sl2-cusp-transport/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SL2CoprodProjection
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Actual coset, cusp and minimal-period transport

The actual quotient map intertwines the T and τ actions. For a subgroup
containing −I it is injective, preserves minimal periods and induces an
equivalence of the corresponding orbit quotients, without finite index.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open Matrix MatrixGroups Subgroup MulAction

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.BassSerreCuspSL2

section Main

variable (Γ : Subgroup SL(2, ℤ))

def θ : SL(2, ℤ) ⧸ Γ → Gp ⧸ Hm Γ :=
  Quotient.map' π fun a b h => by
    rw [QuotientGroup.leftRel_apply] at h ⊢
    rw [← map_inv, ← map_mul]
    exact Subgroup.mem_map_of_mem π h

@[scoped simp] theorem θ_mk (g : SL(2, ℤ)) : θ Γ (g : SL(2, ℤ) ⧸ Γ) = ((π g : Gp) : Gp ⧸ Hm Γ) := rfl

theorem θ_injective (hneg : (-1 : SL(2, ℤ)) ∈ Γ) : Function.Injective (θ Γ) := by
  intro x y h
  induction x using QuotientGroup.induction_on with | H a =>
  induction y using QuotientGroup.induction_on with | H b =>
  rw [θ_mk, θ_mk, QuotientGroup.eq, ← map_inv, ← map_mul, ← mem_Γ_iff Γ hneg] at h
  exact QuotientGroup.eq.mpr h

theorem θ_smul (g : SL(2, ℤ)) (x : SL(2, ℤ) ⧸ Γ) : θ Γ (g • x) = π g • θ Γ x := by
  induction x using QuotientGroup.induction_on with | H a =>
  show θ Γ ((g * a : SL(2, ℤ)) : SL(2, ℤ) ⧸ Γ) = ((π g * π a : Gp) : Gp ⧸ Hm Γ)
  rw [θ_mk, map_mul]

theorem θ_T_zpow_smul (n : ℤ) (x : SL(2, ℤ) ⧸ Γ) :
    θ Γ (ModularGroup.T ^ n • x) = τ ^ n • θ Γ x := by
  rw [θ_smul, map_zpow, π_T]

theorem minimalPeriod_eq (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (x : SL(2, ℤ) ⧸ Γ) :
    Function.minimalPeriod (fun y => ModularGroup.T • y) x
      = Function.minimalPeriod (fun y => τ • y) (θ Γ x) := by
  apply Nat.dvd_antisymm
  · rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd]
    apply θ_injective Γ hneg
    rw [← zpow_natCast, θ_T_zpow_smul Γ, zpow_natCast]
    exact (MulAction.pow_smul_eq_iff_minimalPeriod_dvd).mpr dvd_rfl
  · rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, ← zpow_natCast, ← θ_T_zpow_smul Γ,
      zpow_natCast]
    congr 1
    exact (MulAction.pow_smul_eq_iff_minimalPeriod_dvd).mpr dvd_rfl

theorem mem_orbit_iff_θ (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (x y : SL(2, ℤ) ⧸ Γ) :
    x ∈ orbit (zpowers ModularGroup.T) y ↔ θ Γ x ∈ orbit (zpowers τ) (θ Γ y) := by
  constructor
  · rintro ⟨⟨_, n, rfl⟩, rfl⟩
    exact ⟨⟨τ ^ n, n, rfl⟩, (θ_T_zpow_smul Γ n y).symm⟩
  · rintro ⟨⟨_, n, rfl⟩, h⟩
    refine ⟨⟨ModularGroup.T ^ n, n, rfl⟩, θ_injective Γ hneg ?_⟩
    rw [← h]
    exact θ_T_zpow_smul Γ n y

def Θ (hneg : (-1 : SL(2, ℤ)) ∈ Γ) : orbitRel.Quotient (zpowers ModularGroup.T) (SL(2, ℤ) ⧸ Γ)
    ≃ orbitRel.Quotient (zpowers τ) (Gp ⧸ Hm Γ) :=
  Quotient.congr (Equiv.ofBijective (θ Γ)
      ⟨θ_injective Γ hneg, fun y => by
        induction y using QuotientGroup.induction_on with | H k =>
        obtain ⟨g, rfl⟩ := π_surjective k
        exact ⟨(g : SL(2, ℤ) ⧸ Γ), rfl⟩⟩)
    (fun x y => mem_orbit_iff_θ Γ hneg x y)

theorem Θ_mk (hneg : (-1 : SL(2, ℤ)) ∈ Γ) (x : SL(2, ℤ) ⧸ Γ) :
    Θ Γ hneg (Quotient.mk (orbitRel (zpowers ModularGroup.T) _) x)
      = Quotient.mk (orbitRel (zpowers τ) _) (θ Γ x) := rfl

end Main

end IntervalsTuran.OriginalProof.Section2.BassSerreCuspSL2
