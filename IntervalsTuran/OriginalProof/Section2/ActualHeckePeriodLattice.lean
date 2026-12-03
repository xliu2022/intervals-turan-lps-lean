/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The integer-span induction and restriction follow the corresponding steps in
TianyiPeng/fermats-last-theorem at 9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_exists_heckeEquivariant_linearEquiv_tateModule_jH_padicInt_tensor_periodLatticeOf.
The actual generator identity here uses the directly proved representative
permutation and analytic primitive calculation, without a cohomology input.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PeriodIntegralHecke
public import IntervalsTuran.OriginalProof.Section2.HeckePeriodCosets

@[expose] public section

/-!
# The actual Hecke endomorphism of the integral period lattice

The original weight-two operator on `GammaH N ⊤` sends every genuine period
functional to a finite integer sum of genuine period functionals. Its dual
action therefore preserves the original integer period span and restricts to
a canonical integer endomorphism. No lattice stability or supplied integer
operator is assumed.
-/

set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.ActualHeckePeriodLattice

open Module
open scoped MatrixGroups ModularForm UpperHalfPlane

variable (N p : ℕ) [NeZero N] [Fact p.Prime] (hNp : p.Coprime N)

local notation "Γ" => CohCarrier.GammaH N ⊤
local notation "V" => CuspForm Γ 2
local notation "Λ" => ModularCurve.periodLatticeOf Γ
local notation "T" => CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
  (Iff.mp (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)) hNp)

/-- Each transformed period is a sum of exactly the actual p+1 period factors. -/
theorem period_comp_eq_sum (γ : Γ) :
    ∃ δ : Option (Fin p) → Γ,
      (ModularCurve.periodOf Γ γ) ∘ₗ T =
        ∑ i, ModularCurve.periodOf Γ (δ i) := by
  obtain ⟨σ, δ, hfactor⟩ := HeckePeriodCosets.exists_right_factors N p hNp γ
  refine ⟨δ, ?_⟩
  exact PeriodIntegralHecke.periodOf_comp_eq_sum Γ
    (HeckePeriodCosets.representative p) (HeckePeriodCosets.determinant_pos p) T
    (HeckePeriodCosets.heckeTLinH_apply_eq_sum N p hNp) γ σ δ hfactor

/-- The dual Hecke action preserves every generator of the original integral span. -/
theorem period_comp_mem (γ : Γ) : (ModularCurve.periodOf Γ γ) ∘ₗ T ∈ Λ := by
  obtain ⟨δ, hδ⟩ := period_comp_eq_sum N p hNp γ
  rw [hδ]
  exact Submodule.sum_mem _ fun i _ => ModularCurve.periodOf_mem_periodLatticeOf Γ (δ i)

/-- Actual integral period stability, with all arithmetic and analytic inputs supplied. -/
theorem dual_hecke_mem (x : Module.Dual ℂ V) (hx : x ∈ Λ) : (T).dualMap x ∈ Λ := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, rfl⟩ := hx
    exact period_comp_mem N p hNp γ
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul n x _ hx => rw [map_zsmul]; exact Submodule.smul_mem _ n hx

/-- The original dual Hecke operator restricted to the original integral period lattice. -/
def heckeEnd : Module.End ℤ Λ :=
  ((T).dualMap.restrictScalars ℤ).restrict (dual_hecke_mem N p hNp)

/-- Exact compatibility with the original GammaH-top cusp Hecke operator. -/
theorem coe_heckeEnd_apply (x : Λ) :
    ((heckeEnd N p hNp x : Λ) : Module.Dual ℂ V) =
      (x : Module.Dual ℂ V) ∘ₗ T := rfl

/-- The constructed integral endomorphism is determined by this compatibility. -/
theorem heckeEnd_unique (τ : Module.End ℤ Λ)
    (hτ : ∀ x : Λ, ((τ x : Λ) : Module.Dual ℂ V) = (x : Module.Dual ℂ V) ∘ₗ T) :
    τ = heckeEnd N p hNp := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact hτ x

end IntervalsTuran.OriginalProof.Section2.ActualHeckePeriodLattice
