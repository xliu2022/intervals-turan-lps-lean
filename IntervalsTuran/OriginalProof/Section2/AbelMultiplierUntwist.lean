/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.UnitaryAbelMultiplier
public import IntervalsTuran.OriginalProof.Section2.MultiplierUnitarization

@[expose] public section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open IntervalsTuran.OriginalProof.Section2
open scoped ModularCurve.ComplexPlaceDictionaryOf.ResidueNeZeroAuxH

noncomputable section
open scoped MatrixGroups Topology
open UpperHalfPlane Filter
namespace ModularCurve.AbelReciprocityH
open ModularCurve.Period ModularCurve.KbMultiplierExpOf ModularCurve.MultiplierUnitarization
section Main

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ}

local notation "Γ" => CohCarrier.GammaH M H
local notation "V" => CuspForm (CohCarrier.GammaH M H) 2

theorem main (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf Γ UpperHalfPlane.I τ) ∈
      ModularCurve.periodLatticeOf Γ)
    (F : ℍ → ℂ) (χ : Γ → ℂ)
    (hF : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : Γ) (τ : ℍ), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : ℍ => F (σ • τ)) atImInfty (𝓝 L))
    (hord : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
      (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ)) :
    ∃ f : V, ∀ γ : Γ, χ γ * Complex.exp (ModularCurve.periodOf Γ γ f) = 1 := by
  classical
  haveI : (Γ).FiniteIndex := Subgroup.finiteIndex_of_le (ModularCurve.Gamma1_le_GammaH M H)
  have hΓc : CongruenceSubgroup.IsCongruenceSubgroup Γ :=
    CongruenceSubgroup.isCongruenceSubgroup_trans _ _ (ModularCurve.Gamma1_le_GammaH M H)
      (CongruenceSubgroup.Gamma1_is_congruence M)

  obtain ⟨τ₀, hτ₀⟩ := exists_apply_ne_zero hcusp
  have hone : χ 1 = 1 := multiplier_one hχ hτ₀
  have hmul : ∀ γ δ : Γ, χ (γ * δ) = χ γ * χ δ := multiplier_mul hχ hτ₀
  have hne : ∀ γ : Γ, χ γ ≠ 0 := multiplier_ne_zero hχ hτ₀
  have hpar : ∀ γ : Γ, ((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace ^ 2 = 4 → χ γ = 1 :=
    multiplier_eq_one_of_trace_sq hχ hcusp

  let φ : Additive Γ →+ ℝ :=
    { toFun := fun x => Real.log ‖χ (Additive.toMul x)‖
      map_zero' := by
        change Real.log ‖χ 1‖ = 0
        rw [hone, norm_one, Real.log_one]
      map_add' := fun x y => by
        change Real.log ‖χ (Additive.toMul x * Additive.toMul y)‖ = _
        rw [hmul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr (hne _))
          (norm_ne_zero_iff.mpr (hne _))] }
  have hφ : ∀ γ : Γ, φ (Additive.ofMul γ) = Real.log ‖χ γ‖ := fun γ => rfl
  have hφpar : IsParabolicHom Γ φ := fun γ hγ => by
    rw [hφ, hpar γ hγ, norm_one, Real.log_one]

  obtain ⟨f₁, hf₁⟩ := exists_cuspForm_re_period_eq Γ hΓc φ hφpar

  obtain ⟨Φ, hΦ⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ f₁
  have hΦper : ∀ (γ : Γ) (τ : ℍ),
      Φ ((γ : SL(2, ℤ)) • τ) = Φ τ + ModularCurve.periodOf Γ γ f₁ := by
    intro γ τ
    rw [ModularCurve.periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ f₁ hΦ γ]
    have h := hΦ.2.2.1.sub_eq_period γ τ
    have h' : hΦ.2.2.1.period γ = Φ ((γ : SL(2, ℤ)) • UpperHalfPlane.I) - Φ UpperHalfPlane.I :=
      rfl
    rw [h'] at h
    linear_combination h

  have hG : ∀ τ : ℍ, AnalyticAt ℂ (fun z : ℂ => Complex.exp (-Φ (ofComplex z))) (τ : ℂ) := by
    intro τ
    have hdiff : DifferentiableOn ℂ (Φ ∘ ofComplex) {z : ℂ | 0 < z.im} := by
      intro z hz
      exact (hΦ.1 ⟨z, hz⟩).differentiableAt.differentiableWithinAt
    have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have han : AnalyticAt ℂ (Φ ∘ ofComplex) (τ : ℂ) :=
      hdiff.analyticAt (hopen.mem_nhds τ.im_pos)
    exact han.neg.cexp'

  obtain ⟨F₁, hF₁def⟩ : ∃ F₁ : ℍ → ℂ, F₁ = fun τ => F τ * Complex.exp (-Φ τ) := ⟨_, rfl⟩
  obtain ⟨χ₁, hχ₁def⟩ :
      ∃ χ₁ : Γ → ℂ, χ₁ = fun γ => χ γ * Complex.exp (-ModularCurve.periodOf Γ γ f₁) := ⟨_, rfl⟩
  have hprod : (fun z : ℂ => F₁ (ofComplex z)) =
      (fun z : ℂ => F (ofComplex z)) * fun z : ℂ => Complex.exp (-Φ (ofComplex z)) := by
    rw [hF₁def]; rfl
  have hF₁ : ∀ τ : ℍ, MeromorphicAt (fun z : ℂ => F₁ (ofComplex z)) (τ : ℂ) := fun τ => by
    rw [hprod]
    exact (hF τ).mul (hG τ).meromorphicAt
  have hord₁ : ∀ τ : ℍ, meromorphicOrderAt (fun z : ℂ => F₁ (ofComplex z)) (τ : ℂ) =
      (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ) := by
    intro τ
    have h0 : analyticOrderAt (fun z : ℂ => Complex.exp (-Φ (ofComplex z))) (τ : ℂ) = 0 :=
      (hG τ).analyticOrderAt_eq_zero.mpr (Complex.exp_ne_zero _)
    rw [hprod, meromorphicOrderAt_mul (hF τ) (hG τ).meromorphicAt, hord τ,
      (hG τ).meromorphicOrderAt_eq, h0, ENat.map_zero, Nat.cast_zero, WithTop.coe_zero,
      add_zero]
  have hχ₁ : ∀ (γ : Γ) (τ : ℍ), F₁ ((γ : SL(2, ℤ)) • τ) = χ₁ γ * F₁ τ := by
    intro γ τ
    rw [hF₁def, hχ₁def]
    dsimp only
    rw [hχ γ τ, hΦper γ τ, neg_add, Complex.exp_add]
    ring
  have hunit₁ : ∀ γ : Γ, ‖χ₁ γ‖ = 1 := by
    intro γ
    rw [hχ₁def]
    dsimp only
    rw [norm_mul, Complex.norm_exp, Complex.neg_re, hf₁ γ, hφ, Real.exp_neg,
      Real.exp_log (norm_pos_iff.mpr (hne γ)), mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hne γ))]
  have hcusp₁ : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Tendsto (fun τ : ℍ => F₁ (σ • τ)) atImInfty (𝓝 L) := by
    intro σ
    obtain ⟨L, hL0, hL⟩ := hcusp σ
    obtain ⟨L', hL'⟩ := hΦ.2.2.2 σ
    refine ⟨L * Complex.exp (-L'), mul_ne_zero hL0 (Complex.exp_ne_zero _), ?_⟩
    rw [hF₁def]
    exact hL.mul hL'.neg.cexp

  have key : ∀ γ : Γ, χ₁ γ = 1 := fun γ =>
    ModularCurve.ComplexPlaceDictionaryOf.multiplier_eq_one_of_norm_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH
      M H D c hdeg hΛ F₁ χ₁ hF₁ hχ₁ hunit₁ hcusp₁ hord₁ γ
  refine ⟨-f₁, fun γ => ?_⟩
  have h := key γ
  rw [hχ₁def] at h
  dsimp only at h
  rwa [map_neg]

end Main

end ModularCurve.AbelReciprocityH

open ModularCurve.AbelReciprocityH in
public theorem ModularCurve.ComplexPlaceDictionaryOf.exists_cuspForm_mul_exp_periodOf_eq_one_of_abelJacobi_mem_periodLatticeOf_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : UpperHalfPlane →₀ ℤ)
    (hdeg : AlgebraicCurve.Divisor.degree (Finsupp.mapDomain D.pt c) = 0)
    (hΛ : (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) UpperHalfPlane.I τ) ∈
      ModularCurve.periodLatticeOf (CohCarrier.GammaH M H))
    (F : UpperHalfPlane → ℂ) (χ : CohCarrier.GammaH M H → ℂ)
    (hF : ∀ τ : UpperHalfPlane, MeromorphicAt (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) (τ : ℂ))
    (hχ : ∀ (γ : CohCarrier.GammaH M H) (τ : UpperHalfPlane), F ((γ : SL(2, ℤ)) • τ) = χ γ * F τ)
    (hcusp : ∀ σ : SL(2, ℤ), ∃ L : ℂ, L ≠ 0 ∧
      Filter.Tendsto (fun τ : UpperHalfPlane => F (σ • τ)) UpperHalfPlane.atImInfty (𝓝 L))
    (hord : ∀ τ : UpperHalfPlane, meromorphicOrderAt (fun z : ℂ => F (UpperHalfPlane.ofComplex z)) (τ : ℂ) =
      (((D.ramification τ : ℤ) * Finsupp.mapDomain D.pt c (D.pt τ) : ℤ) : WithTop ℤ)) :
    ∃ f : CuspForm (CohCarrier.GammaH M H) 2,
      ∀ γ : CohCarrier.GammaH M H,
        χ γ * Complex.exp (ModularCurve.periodOf (CohCarrier.GammaH M H) γ f) = 1 :=
  main D c hdeg hΛ F χ hF hχ hcusp hord
