/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import IntervalsTuran.OriginalProof.Section2.QExpansionThirdKindLocal
public import IntervalsTuran.OriginalProof.Section2.AlgebraicallyClosedNativeRiemannRoch

@[expose] public section
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open IntervalsTuran.OriginalProof.Section2

noncomputable section
open UpperHalfPlane Filter AlgebraicCurve
open scoped MatrixGroups Topology ModularForm
open scoped ModularCurve.ComplexPlaceDictionaryOf.ResidueNeZeroAuxH
namespace ModularCurve.ComplexPlaceDictionaryOf.ResidueNeZeroAuxH
variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

theorem exists_slashInvariant_residue_ne_zero_of_pt_ne_gammaH
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
    {τ₁ τ₂ : ℍ} (hne : D.pt τ₁ ≠ D.pt τ₂) :
    ∃ (ω : ℍ → ℂ) (r : AlgebraicCurve.Place ℂ
        (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) →₀ ℂ),
      (∀ γ ∈ CohCarrier.GammaH M H, ω ∣[(2 : ℤ)] γ = ω) ∧
      (∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
        (ω ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im)) ∧
      r (D.pt τ₁) ≠ 0 ∧
      (∀ P, r P ≠ 0 → P = D.pt τ₁ ∨ P = D.pt τ₂) ∧
      ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) =
          (D.ramification τ : ℂ) * r (D.pt τ) / (z - τ) + g z := by
  classical

  obtain ⟨θ, hθ0, hP, hQ, hrest⟩ :=
    AlgebraicCurve.exists_ordDifferential_eq_neg_one_of_ne_of_isAlgClosed (K := ℂ) (F := CF M H)
      ⟨Xj M H, transcendental_Xj M H, finiteDimensional_adjoin_Xj M H⟩ hne

  let t : CF M H := (D.pt τ₁).uniformizer
  let b := PerfectLocalDifferentials.localBasis (transcendental_Xj M H)
    (D.pt τ₁) t (D.pt τ₁).ord_uniformizer
  have hb : b () = KaehlerDifferential.D ℂ (CF M H) t :=
    PerfectLocalDifferentials.localBasis_apply (transcendental_Xj M H)
      (D.pt τ₁) t (D.pt τ₁).ord_uniformizer
  let a : CF M H := b.repr θ ()
  have ha : θ = a • KaehlerDifferential.D ℂ (CF M H) t := by
    have hrepr : a • b () = θ := by
      simpa only [Fintype.sum_unique] using b.sum_repr θ
    rw [hb] at hrepr
    exact hrepr.symm

  have hord : ∀ τ : ℍ, -1 ≤ (D.pt τ).ordDifferential θ := by
    intro τ
    by_cases h1 : D.pt τ = D.pt τ₁
    · rw [h1, hP]
    by_cases h2 : D.pt τ = D.pt τ₂
    · rw [h2, hQ]
    have := hrest _ h1 h2
    omega

  have loc : ∀ τ : ℍ, ∃ (ρ : ℂ) (g : ℂ → ℂ),
      (D.pt τ).differentialCoeff θ * (D.pt τ).uniformizer - algebraMap ℂ (CF M H) ρ ∈
        (D.pt τ).toValuationSubring.nonunits ∧
      (ρ ≠ 0 ↔ (D.pt τ).ordDifferential θ = -1) ∧
      AnalyticAt ℂ g (τ : ℂ) ∧
      ∀ᶠ z in 𝓝[≠] (τ : ℂ),
        realizeOf (CohCarrier.GammaH M H) (a : LaurentSeries ℂ) (ofComplex z) *
            deriv (fun w : ℂ => realizeOf (CohCarrier.GammaH M H) (t : LaurentSeries ℂ) (ofComplex w)) z =
          (D.ramification τ : ℂ) * ρ / (z - τ) + g z :=
    fun τ => ModularCurve.ComplexPlaceDictionaryOf.exists_realizeOf_mul_deriv_realizeOf_eq_div_add_gammaH M H D
      a t (D.pt τ).uniformizer τ θ ha hθ0 (hord τ) (D.pt τ).ord_uniformizer rfl
  choose ρ g hnu hiff han hloc using loc

  have hρ : ∀ τ τ' : ℍ, D.pt τ = D.pt τ' → ρ τ = ρ τ' := by
    intro τ τ' hpt
    have h1 := hnu τ
    have h2 := hnu τ'
    rw [← hpt] at h2
    exact eq_of_sub_algebraMap_mem_nonunits _ h1 h2

  refine ⟨fun τ : ℍ => realizeOf (CohCarrier.GammaH M H) (a : LaurentSeries ℂ) τ *
      deriv (fun w : ℂ => realizeOf (CohCarrier.GammaH M H) (t : LaurentSeries ℂ) (ofComplex w)) τ,
    Finsupp.single (D.pt τ₁) (ρ τ₁) + Finsupp.single (D.pt τ₂) (ρ τ₂),
    ?_, ?_, ?_, ?_, ?_⟩
  ·
    intro γ hγ
    funext τ
    rw [slash_two_apply, realizeOf_smul M H _ hγ, mul_assoc,
      deriv_comp_ofComplex_smul (fun τ' => realizeOf_smul M H (t : LaurentSeries ℂ) hγ τ')]
  ·
    intro σ
    refine ModularCurve.exists_isBigO_slash_realizeOf_mul_deriv_realizeOf_of_forall_ordDifferential_nonneg
      (CohCarrier.GammaH M H) (hT M H) (xHFunctionField M H) rfl a t (Xj M H) rfl
      (fun v hv => ?_) σ
    have h1 : v ≠ D.pt τ₁ := fun h => hv (h ▸ Xj_mem_pt M H D τ₁)
    have h2 : v ≠ D.pt τ₂ := fun h => hv (h ▸ Xj_mem_pt M H D τ₂)
    simpa [ha] using hrest v h1 h2
  ·
    have h : (Finsupp.single (D.pt τ₁) (ρ τ₁) + Finsupp.single (D.pt τ₂) (ρ τ₂)) (D.pt τ₁) =
        ρ τ₁ := by
      simp [Ne.symm hne]
    rw [h]
    exact (hiff τ₁).mpr hP
  ·
    intro v hv
    by_contra hcon
    push Not at hcon
    apply hv
    simp [Ne.symm hcon.1, Ne.symm hcon.2]
  ·
    intro τ
    refine ⟨g τ, han τ, ?_⟩
    have hval : (Finsupp.single (D.pt τ₁) (ρ τ₁) + Finsupp.single (D.pt τ₂) (ρ τ₂)) (D.pt τ) =
        ρ τ := by
      by_cases h1 : D.pt τ = D.pt τ₁
      · rw [hρ τ τ₁ h1, h1]
        simp [Ne.symm hne]
      by_cases h2 : D.pt τ = D.pt τ₂
      · rw [hρ τ τ₂ h2, h2]
        simp [hne]
      have h0 : ρ τ = 0 := by
        by_contra hρ0
        have := (hiff τ).mp hρ0
        have := hrest _ h1 h2
        omega
      rw [h0]
      simp [Ne.symm h1, Ne.symm h2]
    have him : ∀ᶠ z in 𝓝[≠] (τ : ℂ), 0 < z.im :=
      mem_nhdsWithin_of_mem_nhds (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
    filter_upwards [hloc τ, him] with z hz hzim
    rw [hval, ← hz, ofComplex_apply_of_im_pos hzim]

end ModularCurve.ComplexPlaceDictionaryOf.ResidueNeZeroAuxH

open scoped ModularCurve.ComplexPlaceDictionaryOf.ResidueNeZeroAuxH in
open ModularCurve.ComplexPlaceDictionaryOf.ResidueNeZeroAuxH in
public theorem ModularCurve.ComplexPlaceDictionaryOf.exists_slashInvariant_residue_ne_zero_of_pt_ne_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    {τ₁ τ₂ : ℍ} (hne : D.pt τ₁ ≠ D.pt τ₂) :
    ∃ (ω : ℍ → ℂ) (r : AlgebraicCurve.Place ℂ (ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField M H)) →₀ ℂ),
      (∀ γ ∈ CohCarrier.GammaH M H, ω ∣[(2 : ℤ)] γ = ω) ∧
      (∀ σ : SL(2, ℤ), ∃ δ : ℝ, 0 < δ ∧
        (ω ∣[(2 : ℤ)] σ) =O[atImInfty] fun τ : ℍ => Real.exp (-δ * τ.im)) ∧
      r (D.pt τ₁) ≠ 0 ∧
      (∀ P, r P ≠ 0 → P = D.pt τ₁ ∨ P = D.pt τ₂) ∧
      ∀ τ : ℍ, ∃ g : ℂ → ℂ, AnalyticAt ℂ g (τ : ℂ) ∧
        ∀ᶠ z in 𝓝[≠] (τ : ℂ), ω (ofComplex z) =
          (D.ramification τ : ℂ) * r (D.pt τ) / (z - τ) + g z :=
  ModularCurve.ComplexPlaceDictionaryOf.ResidueNeZeroAuxH.exists_slashInvariant_residue_ne_zero_of_pt_ne_gammaH M H D hne

end
