/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ClosedChainPeriods
public import IntervalsTuran.OriginalProof.Vendor.TianyiPeriods.ParabolicPeriods

/-! # Primitive identities for the actual integral periods -/

@[expose] public section
set_option autoImplicit false
open scoped MatrixGroups Topology
open UpperHalfPlane Filter

namespace ModularCurve

theorem periodAlongOf_apply_eq_sub_of_hasDerivAt
    (Γ : Subgroup SL(2, ℤ)) (f : CuspForm Γ 2) {F : ℍ → ℂ}
    (hF : ∀ τ : ℍ, HasDerivAt (F ∘ ofComplex) (f τ) ↑τ) (τ₀ τ₁ : ℍ) :
    periodAlongOf Γ τ₀ τ₁ f = F τ₁ - F τ₀ :=
  ClosedChainLatticeOf.periodAlong_eq_sub Γ f hF τ₀ τ₁

theorem periodAlongOf_smul_sub_periodAlongOf_eq_periodOf
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (γ : Γ) (τ : ℍ) :
    periodAlongOf Γ UpperHalfPlane.I ((γ : SL(2, ℤ)) • τ) -
      periodAlongOf Γ UpperHalfPlane.I τ = periodOf Γ γ := by
  ext f
  obtain ⟨F, hF⟩ := exists_hasEquivariantPrimitiveOf Γ f
  rw [LinearMap.sub_apply,
    periodAlongOf_apply_eq_sub_of_hasDerivAt Γ f hF.1,
    periodAlongOf_apply_eq_sub_of_hasDerivAt Γ f hF.1,
    periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ f hF γ]
  have h1 := hF.2.2.1.sub_eq_period γ τ
  have h2 := hF.2.2.1.sub_eq_period γ UpperHalfPlane.I
  linear_combination h1 - h2

theorem Period.IsEquivariantPrimitive.isParabolicHom_periodHom
    {Γ : Subgroup SL(2, ℤ)} {F : ℍ → ℂ} (hF : Period.IsEquivariantPrimitive Γ F)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ,
      Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) :
    Period.IsParabolicHom Γ hF.periodHom := by
  intro γ hγ
  obtain ⟨ε, δ, n, hε, hγeq⟩ := ModularGroup.exists_eq_conj_T_zpow_of_trace_sq_eq_four
    (γ : SL(2, ℤ)) hγ
  obtain ⟨L, hL⟩ := hcusp δ
  have hmem : ε * (δ * ModularGroup.T ^ n * δ⁻¹) ∈ Γ := by rw [← hγeq]; exact γ.2
  have hγ' : γ = ⟨_, hmem⟩ := Subtype.ext hγeq
  rw [Period.IsEquivariantPrimitive.periodHom_apply, hγ']
  exact P2MW.S_ModularCurve_periodMapOf_mem_parabolicHoms.ModularCurve.PeriodMapParabolicOf.period_eq_zero
    hF δ hL n ε hε hmem

end ModularCurve
