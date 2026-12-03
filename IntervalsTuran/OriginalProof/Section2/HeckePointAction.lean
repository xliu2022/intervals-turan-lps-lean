/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.HeckePointGeometry
public import IntervalsTuran.OriginalProof.Section2.HeckePointFibers

/-! # Literal Hecke point sums from the original place correspondence

The actual beta fiber is exhausted by analytic points and the exact normalized
ramification equals its coset multiplicity. Pushing forward through alpha gives
the original determinant-prime matrix sum, including ramified coincidences.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve UpperHalfPlane
open scoped MatrixGroups

namespace ModularCurve.HeckePointAction
open HeckePointCosets HeckePointGeometry

section Main

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

omit [NeZero M] in

theorem mul_inv_mem_GammaH (ρ σ : CongruenceSubgroup.Gamma0 M)
    (h : (((ρ : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) = (((σ : SL(2, ℤ)) 1 1 : ℤ) : ZMod M)) :
    (ρ : SL(2, ℤ)) * ((σ : SL(2, ℤ)))⁻¹ ∈ CohCarrier.GammaH M H := by
  rw [CohCarrier.mem_GammaH_iff]
  refine ⟨(ρ * σ⁻¹).2, ?_⟩
  have hu : CohCarrier.gamma0Units M ρ = CohCarrier.gamma0Units M σ :=
    Units.ext (by rw [CohCarrier.val_gamma0Units, CohCarrier.val_gamma0Units]; exact h)
  have : CohCarrier.gamma0Units M ⟨(ρ : SL(2, ℤ)) * ((σ : SL(2, ℤ)))⁻¹, (ρ * σ⁻¹).2⟩ =
      CohCarrier.gamma0Units M (ρ * σ⁻¹) := rfl
  rw [this, map_mul, map_inv, hu, mul_inv_cancel]
  exact one_mem H

theorem divisorHecke_single_of_modularPolynomial
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (ℓ : ℕ) [NeZero ℓ] (hℓ : ℓ.Prime)
    (data : ModularPolynomialData ℓ) (hsymm : EvalSymm data.Φ)
    (τ : UpperHalfPlane) :
    (∀ (hℓM : ¬ ℓ ∣ M) (ρ : CongruenceSubgroup.Gamma0 M), (((ρ : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) = ℓ →
      HeckeCorrespondence.divisorHecke ℂ M H ℓ (Finsupp.single (D.pt τ) 1) =
        ∑ j ∈ Finset.range ℓ, Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ j • τ)) 1 +
          Finsupp.single (D.pt (((Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) : GL (Fin 2) ℝ) *
            ModularForm.heckeDiagMatrix ℓ) • τ)) 1) ∧
    (ℓ ∣ M →
      HeckeCorrespondence.divisorHecke ℂ M H ℓ (Finsupp.single (D.pt τ) 1) =
        ∑ j ∈ Finset.range ℓ, Finsupp.single (D.pt (ModularForm.heckeMatrix ℓ j • τ)) 1) := by
  classical
  haveI : Fact ℓ.Prime := ⟨hℓ⟩
  letI : IsCurveOver ℂ (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))) :=
    HeckeCorrespondence.aux_isCurveOver ℂ M H ℓ

  obtain ⟨D'⟩ := ModularCurve.exists_complexPlaceDictionaryOf
    (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ)) (T_mem_top M H ℓ)
    (xHTopFunctionFieldC ℚ M H (M * ℓ)) rfl
  set β := HeckeCorrespondence.beta ℂ M H ℓ with hβdef
  set α := HeckeCorrespondence.alpha ℂ M H ℓ with hαdef
  set dg := ModularForm.heckeDiagMatrix ℓ with hdg
  set F := Place.fiberAlong β (HeckeCorrespondence.beta_integral ℂ M H ℓ) (D.pt τ) with hF

  have hLHS : HeckeCorrespondence.divisorHecke ℂ M H ℓ (Finsupp.single (D.pt τ) 1) =
      ∑ W ∈ F, Finsupp.single (W.restrictAlong α (HeckeCorrespondence.alpha_integral ℂ M H ℓ)) ((W.ramificationIndexAlong β : ℕ) : ℤ) := by
    simpa only [one_mul] using
      HeckeCorrespondence.divisorHecke_single_fiber M H ℓ (D.pt τ) (1 : ℤ)

  let w' : Option (Fin ℓ) → ℍ := fun i =>
    match i with
    | some j => ModularForm.heckeMatrix ℓ j • τ
    | none => ((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) • (dg • τ)
  have hkey : ∀ i ∈ idxSet M ℓ,
      dg • w' i = ((rep M H ℓ i : CohCarrier.GammaH M H) : SL(2, ℤ)) • τ := by
    intro i hi
    cases i with
    | some j => exact heckeDiag_smul_heckeMatrix ℓ j τ
    | none => exact heckeDiag_smul_gPrime_smul (H := H) ℓ ((none_mem_idxSet M ℓ).mp hi) τ

  have hmain : HeckeCorrespondence.divisorHecke ℂ M H ℓ (Finsupp.single (D.pt τ) 1) =
      ∑ i ∈ idxSet M ℓ, Finsupp.single (D.pt (w' i)) 1 := by
    rw [hLHS]

    have hmaps : ∀ i ∈ idxSet M ℓ, D'.pt (w' i) ∈ F := by
      intro i hi
      rw [hF, Place.mem_fiberAlong, HeckeCorrespondence.restrictAlong_beta M H ℓ D D' (w' i), ← hdg, hkey i hi, D.pt_smul]
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun W hW => ?_

    rw [hF, Place.mem_fiberAlong] at hW
    obtain ⟨w₀, rfl⟩ := HeckePointFibers.exists_pt_eq_of_restrictAlong_beta_of_modularPolynomial M H ℓ D D' data hsymm W τ hW
    have hx : D.pt (dg • w₀) = D.pt τ := by
      rw [← hW]; exact (HeckeCorrespondence.restrictAlong_beta M H ℓ D D' w₀).symm
    obtain ⟨g₀, hg₀mem, hg₀⟩ := sep_bot D τ (dg • w₀) hx.symm

    have hinner : ∀ i ∈ (idxSet M ℓ).filter (fun i => D'.pt (w' i) = D'.pt w₀),
        (Finsupp.single (D.pt (w' i)) 1 : Divisor ℂ (laurentBaseChange ℂ (xHFunctionField M H)))
          = Finsupp.single ((D'.pt w₀).restrictAlong α (HeckeCorrespondence.alpha_integral ℂ M H ℓ)) 1 := by
      intro i hi
      rw [Finset.mem_filter] at hi
      rw [← hi.2, HeckeCorrespondence.restrictAlong_alpha M H ℓ D D' (w' i)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    congr 1

    rw [ramificationIndexAlong_eq_card ℓ D D' w₀ τ ⟨g₀, hg₀mem⟩ hg₀]
    congr 1
    congr 1
    refine Finset.filter_congr fun i hi => ?_
    rw [pt_eq_pt_iff_mem_orbit ℓ D' (w' i) w₀, ← hdg, hkey i hi]
    rfl

  refine ⟨fun hℓM ρ hρ => ?_, fun hℓM => ?_⟩
  · rw [hmain, idxSet, Finset.sum_filter, Fintype.sum_option, Finset.sum_range]
    have hρpt : D.pt (((Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) : GL (Fin 2) ℝ) * dg) • τ) = D.pt (w' none) := by
      show D.pt (((Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) : GL (Fin 2) ℝ) * dg) • τ) =
        D.pt (((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) • (dg • τ))
      have hmem := mul_inv_mem_GammaH M H ρ (gPrime M ℓ) (by rw [hρ, gPrime_apply_11_mod M ℓ hℓM])
      have := D.pt_smul_of_mem hmem (((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) • (dg • τ))
      rw [← this, ← mul_smul, inv_mul_cancel_right, mul_smul]
      rfl
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_or, true_or, if_true,
      if_pos hℓM, hρpt]
    rw [add_comm]
  · rw [hmain, idxSet, Finset.sum_filter, Fintype.sum_option, Finset.sum_range]
    simp only [Option.isSome_none, Option.isSome_some, Bool.false_eq_true, false_or, true_or, if_true,
      if_neg (not_not.mpr hℓM), zero_add]
    rfl

end Main

end ModularCurve.HeckePointAction
