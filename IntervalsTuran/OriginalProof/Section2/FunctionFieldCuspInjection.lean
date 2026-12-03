/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
The cusp-form assembly adapts TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. The finite-dimensionality deduction
uses the separately established actual period-space theorem.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspVanishing
public import IntervalsTuran.OriginalProof.Section2.ActualPeriodSpace

/-! # Actual regular differentials inject into weight-two cusp forms
The same Fricke field, native differentials, and local regularity definition
map to the original cusp space. The actual finite-dimensional cusp space then
proves finite dimensionality of regular differentials without a Riemann--Roch
or genus assumption.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspInjection
open UpperHalfPlane KaehlerDifferential
open LevelNFunctionRing LevelNFunctionField FunctionFieldAnalyticRegular
open scoped Manifold MatrixGroups ModularForm LevelNFunctionField
variable (N : ℕ) [NeZero N]

def toCuspForm (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    CuspForm (CongruenceSubgroup.Gamma N) 2 where
  toFun := Ψ N ω
  slash_action_eq' := by
    intro A hA
    obtain ⟨γ, hγ, rfl⟩ := hA
    obtain ⟨a, b, c, e, ha, hb, hc, he, hb0, he0, hω⟩ :=
      exists_rep_of_mem N (ω : Ω[FunctionField N⁄ℂ]) ω.2
    exact FunctionFieldAnalyticSlash.slash_eq_self N (mdifferentiable_Ψ N ω)
      ha hb hc he hb0 he0 (identity N ω a b c e ha hb hc he hb0 he0 hω) hγ
  holo' := mdifferentiable_Ψ N ω
  zero_at_cusps' := by
    intro cusp hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro δ _
    exact FunctionFieldCuspVanishing.isZeroAtImInfty_slash N δ ω.2 (Ψ N ω)
      (fun a b c e ha hb hc he hb0 he0 hω => identity N ω a b c e ha hb hc he hb0 he0 hω)

@[simp]
theorem coe_toCuspForm (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    ((toCuspForm N ω : CuspForm (CongruenceSubgroup.Gamma N) 2) : ℍ → ℂ) = Ψ N ω := rfl

def Φ : AlgebraicCurve.regularDifferentials ℂ (FunctionField N) →ₗ[ℂ]
    CuspForm (CongruenceSubgroup.Gamma N) 2 where
  toFun := toCuspForm N
  map_add' ω₁ ω₂ := by
    apply DFunLike.ext'
    simp [map_add]
  map_smul' c ω := by
    apply DFunLike.ext'
    simp [map_smul]

theorem Φ_apply (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    Φ N ω = toCuspForm N ω := rfl

theorem Φ_injective : Function.Injective (Φ N) := by
  intro ω₁ ω₂ h
  apply Ψ_injective N
  have := congrArg (fun f : CuspForm (CongruenceSubgroup.Gamma N) 2 => (f : ℍ → ℂ)) h
  simpa only [Φ_apply, coe_toCuspForm] using this

theorem exists_linearMap_regularDifferentials_cuspForm_injective :
    ∃ Φ : AlgebraicCurve.regularDifferentials ℂ (FunctionField N) →ₗ[ℂ]
      CuspForm (CongruenceSubgroup.Gamma N) 2, Function.Injective Φ :=
  ⟨Φ N, Φ_injective N⟩

theorem finiteDimensional_regularDifferentials :
    FiniteDimensional ℂ (AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) := by
  letI := ActualPeriodSpace.cuspFiniteDimensional (CongruenceSubgroup.Gamma N)
  exact Module.Finite.of_injective (Φ N) (Φ_injective N)

theorem finrank_regularDifferentials_le_cuspForm :
    Module.finrank ℂ (AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) ≤
      Module.finrank ℂ (CuspForm (CongruenceSubgroup.Gamma N) 2) := by
  letI := ActualPeriodSpace.cuspFiniteDimensional (CongruenceSubgroup.Gamma N)
  exact LinearMap.finrank_le_finrank_of_injective (Φ_injective N)

end IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspInjection
