/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/

module

public import IntervalsTuran.OriginalProof.Section2.HeckePointCosets
public import IntervalsTuran.OriginalProof.Section2.HeckeOrbitMultiplicity
public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckePlaces
public import IntervalsTuran.OriginalProof.Section2.QExpansionRamificationEquality

@[expose] public section

/-! # Actual Hecke ramification equals analytic coset multiplicity

Orbit separation, the exact normalized stabilizer formula, and the actual
q-substitution map identify the native ramification index with the number of
analytic representatives in the corresponding orbit.
-/

set_option autoImplicit false
noncomputable section
open IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve HeckeOrbitMultiplicity
open UpperHalfPlane
open scoped MatrixGroups

namespace ModularCurve.HeckePointGeometry
open HeckePointCosets

theorem T_mem_top (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) :
    ModularGroup.T ∈ CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ) :=
  JacobianBaseChange.T_mem_inf M H ℓ

section Levels

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} (ℓ : ℕ) [NeZero ℓ]

local notation "Γ" => CohCarrier.GammaH M H
local notation "Γ'" => (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ))

omit [NeZero M] in
theorem T_mem : ModularGroup.T ∈ Γ := translation_mem_GammaH M H

scoped instance gammaH_finiteIndex : (Γ).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)

scoped instance top_finiteIndex : (Γ').FiniteIndex := by
  haveI : NeZero (M * ℓ) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne ℓ)⟩
  haveI : (CohCarrier.GammaH M H).FiniteIndex := inferInstance
  infer_instance

omit [NeZero M] [NeZero ℓ] in

theorem neg_one_mem_top_iff : (-1 : SL(2, ℤ)) ∈ Γ' ↔ (-1 : SL(2, ℤ)) ∈ Γ := by
  rw [Subgroup.mem_inf]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  rw [CongruenceSubgroup.Gamma0_mem]; simp

theorem pt_eq_pt_iff_of_eq_gammaH {Δ : Subgroup SL(2, ℤ)} {F : IntermediateField ℚ (LaurentSeries ℚ)}
    (N : ℕ) [NeZero N] (K : Subgroup (ZMod N)ˣ) (hΔ : Δ = CohCarrier.GammaH N K)
    (hF : F = xHFunctionField N K) (E : ComplexPlaceDictionaryOf Δ F) (τ τ' : ℍ) :
    E.pt τ = E.pt τ' ↔ ∃ γ ∈ Δ, γ • τ = τ' := by
  subst hΔ hF
  exact ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH N K E τ τ'

theorem sep_bot (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H)) (τ τ' : ℍ) :
    D.pt τ = D.pt τ' → ∃ γ ∈ Γ, γ • τ = τ' :=
  (ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH M H D τ τ').mp

theorem pt_eq_pt_iff_top (D' : ComplexPlaceDictionaryOf Γ' (xHTopFunctionFieldC ℚ M H (M * ℓ))) (τ τ' : ℍ) :
    D'.pt τ = D'.pt τ' ↔ ∃ γ ∈ Γ', γ • τ = τ' := by
  haveI : NeZero (M * ℓ) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne ℓ)⟩
  exact pt_eq_pt_iff_of_eq_gammaH (M * ℓ) (H.comap (ZMod.unitsMap (dvd_mul_right M ℓ)))
    (CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap M ℓ H)
    (ModularCurve.xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap M ℓ H) D' τ τ'

theorem sep_top (D' : ComplexPlaceDictionaryOf Γ' (xHTopFunctionFieldC ℚ M H (M * ℓ))) (τ τ' : ℍ) :
    D'.pt τ = D'.pt τ' → ∃ γ ∈ Γ', γ • τ = τ' :=
  (pt_eq_pt_iff_top ℓ D' τ τ').mp

omit [NeZero M] [NeZero ℓ] in

theorem card_inf_zpowers_mul_ramification (Δ : Subgroup SL(2, ℤ)) [Δ.FiniteIndex]
    (hT : ModularGroup.T ∈ Δ) (F₀ : IntermediateField ℚ (LaurentSeries ℚ))
    (hF : F₀ = qExpFunctionFieldC ℚ Δ) (E : ComplexPlaceDictionaryOf Δ F₀)
    (hsep : ∀ τ τ' : ℍ, E.pt τ = E.pt τ' → ∃ γ ∈ Δ, γ • τ = τ') (τ : ℍ) :
    Nat.card (Δ ⊓ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) * E.ramification τ =
      Nat.card (MulAction.stabilizer Δ τ) := by
  have h1 := ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer Δ hT F₀ hF E hsep τ
  have h2 := OrbitStabilizerIndex.card_stabilizer_negOne_sup_mul_card_inf_zpowers_negOne Δ τ
  have h3 : 2 * (Nat.card (Δ ⊓ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) * E.ramification τ) =
      2 * Nat.card (MulAction.stabilizer Δ τ) := by
    rw [mul_left_comm, h1, mul_comm, h2]
  omega

omit [NeZero M] [NeZero ℓ] in
theorem card_inf_zpowers_pos (Δ : Subgroup SL(2, ℤ)) :
    0 < Nat.card (Δ ⊓ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) := by
  have hfin : ((Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) : Set SL(2, ℤ)).Finite :=
    IsOfFinOrder.finite_zpowers (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, by simp⟩)
  haveI : Finite (Δ ⊓ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) :=
    (hfin.subset (fun x hx => (Subgroup.mem_inf.mp hx).2)).to_subtype
  exact Nat.card_pos

omit [NeZero M] [NeZero ℓ] in

theorem top_inf_zpowers_eq :
    Γ' ⊓ Subgroup.zpowers (-1 : SL(2, ℤ)) = Γ ⊓ Subgroup.zpowers (-1 : SL(2, ℤ)) := by
  rw [inf_assoc]
  congr 1
  refine inf_eq_right.mpr (Subgroup.zpowers_le.mpr ?_)
  rw [CongruenceSubgroup.Gamma0_mem]; simp


end Levels

section RamCount2

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Γ" => CohCarrier.GammaH M H
local notation "U" => CohCarrier.GammaHUpper M H ℓ
local notation "Γ'" => (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ))

theorem pt_eq_pt_iff_mem_orbit
    (D' : ComplexPlaceDictionaryOf Γ' (xHTopFunctionFieldC ℚ M H (M * ℓ))) (w w₀ : ℍ) :
    D'.pt w = D'.pt w₀ ↔
      ModularForm.heckeDiagMatrix ℓ • w ∈
        MulAction.orbit U (ModularForm.heckeDiagMatrix ℓ • w₀) := by
  haveI : NeZero ℓ := ⟨hℓ0 ℓ⟩
  have key := pt_eq_pt_iff_top ℓ D' w w₀
  rw [key, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨ε, hε, hεw⟩
    obtain ⟨h, hh⟩ := (up_bijective M H ℓ).2 ⟨ε, hε⟩
    refine ⟨h⁻¹, ?_⟩
    have hε' : (CohCarrier.conjUpperMat ℓ (h : SL(2, ℤ)) (CohCarrier.dvd_of_mem_GammaHUpper M H ℓ h)) • w = w₀ := by
      have := congrArg (fun g : ↥Γ' => (g : SL(2, ℤ))) hh
      simp only [coe_up] at this
      rw [this]; exact hεw
    rw [inv_smul_eq_iff, upper_smul, ← heckeDiag_smul_heckeMatrix_zero ℓ
      (((h : Γ) : SL(2, ℤ)) • (ModularForm.heckeDiagMatrix ℓ • w)),
      ← conjUpperMat_smul ℓ _ (CohCarrier.dvd_of_mem_GammaHUpper M H ℓ h), hε']
  · rintro ⟨h, hh⟩
    refine ⟨(up M H ℓ h⁻¹ : ↥Γ'), (up M H ℓ h⁻¹).2, ?_⟩
    rw [coe_up, conjUpperMat_smul]
    show ModularForm.heckeMatrix ℓ 0 • ((((h⁻¹ : U) : Γ) : SL(2, ℤ)) • (ModularForm.heckeDiagMatrix ℓ • w)) = w₀
    rw [← upper_smul, ← hh, inv_smul_smul, heckeMatrix_zero_smul_heckeDiag]

theorem ramificationIndexAlong_eq_card
    (D : ComplexPlaceDictionaryOf Γ (xHFunctionField M H))
    (D' : ComplexPlaceDictionaryOf Γ' (xHTopFunctionFieldC ℚ M H (M * ℓ)))
    (w₀ τ : ℍ) (g₀ : Γ)
    (hg₀ : g₀ • τ = ModularForm.heckeDiagMatrix ℓ • w₀)
    [DecidablePred fun i => rep M H ℓ i • τ ∈
      MulAction.orbit U (ModularForm.heckeDiagMatrix ℓ • w₀)] :
    haveI : NeZero ℓ := ⟨hℓ0 ℓ⟩
    (D'.pt w₀).ramificationIndexAlong (HeckeCorrespondence.beta ℂ M H ℓ) =
      ((idxSet M ℓ).filter fun i => rep M H ℓ i • τ ∈
        MulAction.orbit U (ModularForm.heckeDiagMatrix ℓ • w₀)).card := by
  haveI : NeZero ℓ := ⟨hℓ0 ℓ⟩
  have hcount := card_stabilizer_eq_card_filter_mul U (rep M H ℓ)
    (idxSet M ℓ) (cover M H ℓ) (disjoint M H ℓ) τ (ModularForm.heckeDiagMatrix ℓ • w₀) g₀ hg₀

  set c : ℕ := Nat.card (Γ ⊓ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) with hc_def
  have hc : 0 < c := card_inf_zpowers_pos Γ
  have hC3x : c * D.ramification (ModularForm.heckeDiagMatrix ℓ • w₀) =
      Nat.card (MulAction.stabilizer Γ (ModularForm.heckeDiagMatrix ℓ • w₀)) :=
    card_inf_zpowers_mul_ramification Γ (T_mem (M := M) (H := H)) _ rfl D (sep_bot D) _
  have hC3w : c * D'.ramification w₀ = Nat.card (MulAction.stabilizer (↥Γ') w₀) := by
    rw [hc_def, ← top_inf_zpowers_eq ℓ]
    exact card_inf_zpowers_mul_ramification Γ' (T_mem_top M H ℓ) _ rfl D' (sep_top ℓ D') w₀
  have htrans := card_stabilizer_up (M := M) (H := H) ℓ w₀
  have hC2 := HeckeCorrespondence.ramification_beta M H ℓ D D' w₀
  have hpos : 0 < c * D'.ramification w₀ := Nat.mul_pos hc (D'.ramification_pos w₀)
  refine (Nat.eq_of_mul_eq_mul_right hpos ?_).symm
  calc ((idxSet M ℓ).filter fun i => rep M H ℓ i • τ ∈
          MulAction.orbit U (ModularForm.heckeDiagMatrix ℓ • w₀)).card * (c * D'.ramification w₀)
      = ((idxSet M ℓ).filter fun i => rep M H ℓ i • τ ∈
          MulAction.orbit U (ModularForm.heckeDiagMatrix ℓ • w₀)).card *
          Nat.card (MulAction.stabilizer U (ModularForm.heckeDiagMatrix ℓ • w₀)) := by rw [hC3w, htrans]
    _ = Nat.card (MulAction.stabilizer Γ (ModularForm.heckeDiagMatrix ℓ • w₀)) := hcount.symm
    _ = c * D.ramification (ModularForm.heckeDiagMatrix ℓ • w₀) := hC3x.symm
    _ = c * (D'.ramification w₀ * (D'.pt w₀).ramificationIndexAlong (HeckeCorrespondence.beta ℂ M H ℓ)) := by
          rw [hC2]
    _ = (D'.pt w₀).ramificationIndexAlong (HeckeCorrespondence.beta ℂ M H ℓ) * (c * D'.ramification w₀) := by
          ring

end RamCount2

end ModularCurve.HeckePointGeometry
