/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionThirdKindResidues
public import IntervalsTuran.OriginalProof.Section2.MultiplierUnitarization
public import IntervalsTuran.OriginalProof.Section2.MultiplierTrivialityGammaH
public import IntervalsTuran.OriginalProof.Section2.CuspPeterssonRiesz
public import IntervalsTuran.OriginalProof.Section2.MeromorphicMultiplicativeIntegration

@[expose] public section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open IntervalsTuran.OriginalProof.Section2
open scoped ModularCurve.ComplexPlaceDictionaryOf.ResidueNeZeroAuxH

noncomputable section
open UpperHalfPlane MeasureTheory Filter
open scoped MatrixGroups Topology
namespace ModularCurve.AbelReciprocityThirdKindH
open ModularCurve.MultiplierUnitarization
section Main

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => CohCarrier.GammaH M H
local notation "V" => CuspForm (CohCarrier.GammaH M H) 2

theorem main
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0) :
    ∃ (F : ℍ → ℂ) (χ : CohCarrier.GammaH M H → ℂ) (f : CuspForm (CohCarrier.GammaH M H) 2),
      (∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ)) ∧
      (∀ (γ : CohCarrier.GammaH M H) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ) ∧
      (∀ γ : CohCarrier.GammaH M H, ‖χ γ‖ = 1) ∧
      (∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) ∧
      (∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
        (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ)) ∧
      (∀ γ : CohCarrier.GammaH M H,
        χ γ = Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf (CohCarrier.GammaH M H) γ f).re : ℂ))) ∧
      ∃ Λ ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H), ∀ g : CuspForm (CohCarrier.GammaH M H) 2,
        (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) g +
          Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet
            (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))), UpperHalfPlane.petersson 2 ⇑f ⇑g τ) = Λ g := by
  classical

  obtain ⟨ω, hωΓ, hωcusp, hωres⟩ :=
    ModularCurve.ComplexPlaceDictionaryOf.exists_slashInvariant_residue_eq_of_degree_eq_zero_gammaH M H D c hdeg

  obtain ⟨F₀, χ₀, hF₀, hχ₀, hcusp₀, hord₀⟩ :=
    IntervalsTuran.OriginalProof.Section2.MeromorphicMultiplicativeIntegration.exists_meromorphic_smul_eq_mul_of_slashInvariant_residue
      Γ
      (fun τ => (D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ)) ω hωΓ hωcusp hωres

  haveI : (Γ).FiniteIndex := Subgroup.finiteIndex_of_le (ModularCurve.Gamma1_le_GammaH M H)
  have hΓc : CongruenceSubgroup.IsCongruenceSubgroup Γ :=
    CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (ModularCurve.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)
  obtain ⟨F, χ, hF, hχ, hunit, hcusp, hord⟩ := exists_unitary Γ hΓc _ F₀ χ₀ hF₀ hχ₀ hcusp₀ hord₀

  obtain ⟨f, hf⟩ := ModularCurve.exists_cuspForm_petersson_eq_gammaH M H
    (-(c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ))
  have hf0 : ∀ g : V,
      (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ) g +
        Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet
          (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))),
            UpperHalfPlane.petersson 2 ⇑f ⇑g τ) = 0 := by
    intro g
    rw [hf g, LinearMap.neg_apply, add_neg_cancel]

  have hrec :=
    ModularCurve.ComplexPlaceDictionaryOf.multiplier_eq_exp_of_abelJacobi_add_petersson_eq_zero_gammaH
      M H D c hdeg F χ f hF hχ hunit hcusp hord hf0
  refine ⟨F, χ, f, hF, hχ, hunit, hcusp, hord, hrec, 0, Submodule.zero_mem _, fun g => ?_⟩
  rw [hf0 g, LinearMap.zero_apply]

end Main

end ModularCurve.AbelReciprocityThirdKindH

open scoped MatrixGroups Topology in
open UpperHalfPlane MeasureTheory ModularCurve.AbelReciprocityThirdKindH in
public theorem ModularCurve.ComplexPlaceDictionaryOf.exists_norm_multiplier_eq_one_and_abelJacobi_add_petersson_mem_periodLatticeOf_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0) :
    ∃ (F : ℍ → ℂ) (χ : CohCarrier.GammaH M H → ℂ) (f : CuspForm (CohCarrier.GammaH M H) 2),
      (∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ)) ∧
      (∀ (γ : CohCarrier.GammaH M H) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ) ∧
      (∀ γ : CohCarrier.GammaH M H, ‖χ γ‖ = 1) ∧
      (∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
        Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L)) ∧
      (∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
        (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ)) ∧
      (∀ γ : CohCarrier.GammaH M H,
        χ γ = Complex.exp (2 * Real.pi * Complex.I * ((ModularCurve.periodOf (CohCarrier.GammaH M H) γ f).re : ℂ))) ∧
      ∃ Λ ∈ ModularCurve.periodLatticeOf (CohCarrier.GammaH M H), ∀ g : CuspForm (CohCarrier.GammaH M H) 2,
        (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) g +
          Complex.I * (∫ τ in FLT.Gamma0FundamentalSet.gammaFundamentalSet
            (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))), UpperHalfPlane.petersson 2 ⇑f ⇑g τ) = Λ g :=
  main D c hdeg
