/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Complete fixed upstream source and source hashes are retained under
verification/jacobian-work/source/upstream/P2M/Sol/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionCuspLimits
public import IntervalsTuran.OriginalProof.Section2.QExpansionRamificationEquality
public import IntervalsTuran.OriginalProof.Section2.AnalyticAbelNecessity

/-! # Algebraic principal divisors have original integral periods

The realizing function is supplied by the actual original q-expansion field.
Its zero and pole orders use the proved place dictionary and exact stabilizer
normalization. Its nonzero cusp limits follow from its algebraic divisor.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open IntervalsTuran.OriginalProof.Section2
open UpperHalfPlane Filter
open scoped MatrixGroups Topology ModularForm

namespace ModularCurve.AbelNecessityHAssembly

section GammaH

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

local notation "𝔽" => (laurentBaseChange ℂ (xHFunctionField M H))
local notation "ΓH" => (CohCarrier.GammaH M H)

def jH : laurentBaseChange ℂ (xHFunctionField M H) :=
  ⟨coeffEmb ℂ (jqModC ℚ),
    coeffEmb_mem_laurentBaseChange ℂ
      (intFormRatiosC_subset ℚ (CohCarrier.GammaH M H) (jqModC_mem_intFormRatiosC ℚ (CohCarrier.GammaH M H)))⟩

theorem coe_jH : ((jH M H : 𝔽) : LaurentSeries ℂ) = jqModC ℂ := by
  show coeffEmb ℂ (jqModC ℚ) = _
  exact map_jqModC (algebraMap ℚ ℂ)

variable {M H}

theorem jH_mem_pt (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H)) (τ : ℍ) :
    jH M H ∈ (D.pt τ).toValuationSubring := by
  rw [D.mem_pt_iff τ (jH M H), coe_jH]
  have hT := translation_mem_GammaH M H
  have heq : realizeOf ΓH (jqModC ℂ) = ComplexPlaceDictionaryOf.RamEqCard.jfun := by
    funext z
    have h := ComplexPlaceDictionaryOf.RamEqCard.realizeOf_sub hT (jH M H) (coe_jH M H) 0 z
    simpa only [map_zero, sub_zero, coe_jH] using h
  rw [heq]
  have hcont : Continuous ComplexPlaceDictionaryOf.RamEqCard.jfun :=
    ((ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo'
      ModularForm.discriminant_ne_zero).continuous
  exact hcont.continuousAt.norm.tendsto.isBoundedUnder_le.mono nhdsWithin_le_nhds

theorem ord_eq_zero_of_cuspidal (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H)) (c : ℍ →₀ ℤ)
    {x : 𝔽} (hx : ∀ v, Finsupp.mapDomain D.pt c v = v.ord x)
    (v : AlgebraicCurve.Place ℂ 𝔽) (hv : jH M H ∉ v.toValuationSubring) : v.ord x = 0 := by
  have hvr : v ∉ Set.range D.pt := by
    rintro ⟨τ, rfl⟩
    exact hv (jH_mem_pt D τ)
  rw [← hx v, Finsupp.mapDomain_notin_range _ _ hvr]

theorem mapDomain_apply_eq_sum {α β : Type*} [DecidableEq β] (f : α → β) (c : α →₀ ℤ) (a : α) :
    Finsupp.mapDomain f c (f a) = c.sum fun σ n => if f σ = f a then n else 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  refine Finsupp.sum_congr fun σ _ => ?_
  rw [Finsupp.single_apply]

theorem fibre_iff (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H)) (σ τ : ℍ) :
    D.pt σ = D.pt τ ↔
      Quotient.mk (MulAction.orbitRel ΓH ℍ) σ = Quotient.mk (MulAction.orbitRel ΓH ℍ) τ := by
  rw [ComplexPlaceDictionaryOf.pt_eq_pt_iff_gammaH M H D σ τ, Quotient.eq, MulAction.orbitRel_apply,
    MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨γ, hγ, hγσ⟩
    refine ⟨⟨γ, hγ⟩⁻¹, ?_⟩
    rw [← hγσ]
    show ((⟨γ, hγ⟩⁻¹ : ΓH) : SL(2, ℤ)) • (γ • σ) = σ
    rw [Subgroup.coe_inv, inv_smul_smul]
  · rintro ⟨γ, hγ⟩
    refine ⟨((γ⁻¹ : ΓH) : SL(2, ℤ)), (γ⁻¹).2, ?_⟩
    rw [← hγ]
    show ((γ⁻¹ : ΓH) : SL(2, ℤ)) • ((γ : SL(2, ℤ)) • τ) = τ
    rw [Subgroup.coe_inv, inv_smul_smul]

theorem pushforward_eq (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H)) (c : ℍ →₀ ℤ) (τ : ℍ) :
    Finsupp.mapDomain D.pt c (D.pt τ) =
      Finsupp.mapDomain (Quotient.mk (MulAction.orbitRel ΓH ℍ)) c
        (Quotient.mk (MulAction.orbitRel ΓH ℍ) τ) := by
  classical
  rw [mapDomain_apply_eq_sum, mapDomain_apply_eq_sum]
  refine Finsupp.sum_congr fun σ _ => ?_
  exact if_congr (fibre_iff D σ τ) rfl rfl

theorem ramification_eq (D : ComplexPlaceDictionaryOf ΓH (xHFunctionField M H)) (τ : ℍ) :
    D.ramification τ =
      Nat.card (MulAction.stabilizer
        (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) / 2 := by
  rw [← ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer_gammaH M H D τ,
    Nat.mul_div_cancel_left _ (by norm_num)]

end GammaH

end ModularCurve.AbelNecessityHAssembly

open ModularCurve.AbelNecessityHAssembly in
/-- Abel's necessary condition for a principal divisor in the original field. -/
theorem ModularCurve.ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (ModularCurve.xHFunctionField M H))
    (c : ℍ →₀ ℤ)
    (hc : AlgebraicCurve.Divisor.IsPrincipal (Finsupp.mapDomain D.pt c)) :
    (c.sum fun τ n => n • ModularCurve.periodAlongOf (CohCarrier.GammaH M H) I τ) ∈
      ModularCurve.periodLatticeOf (CohCarrier.GammaH M H) := by
  obtain ⟨x, hx0, hx⟩ := hc
  have hT := translation_mem_GammaH M H
  have : Fact (ModularGroup.T ∈ CohCarrier.GammaH M H) := ⟨hT⟩
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  refine abelJacobi_mem_periodLatticeOf_of_meromorphicOrderAt_eq_card_stabilizer
    (CohCarrier.GammaH M H) c (realizeOf (CohCarrier.GammaH M H) (x : LaurentSeries ℂ))
    (fun τ => ComplexPlaceDictionaryOfExistence.meromorphicAt_realize' x τ)
    (fun γ hγ τ => realizeOf_smul (CohCarrier.GammaH M H) hT (x : LaurentSeries ℂ) ⟨γ, hγ⟩ τ)
    (fun σ => ?_) (fun τ => ?_)
  · exact exists_tendsto_realizeOf_smul_of_forall_ord_eq_zero (CohCarrier.GammaH M H) hT
      (xHFunctionField M H) rfl x hx0 (jH M H) (coe_jH M H)
      (fun v hv => ord_eq_zero_of_cuspidal D c hx v hv) σ
  · rw [D.meromorphicOrderAt_realizeOf τ x hx0, ← hx (D.pt τ),
      AbelNecessityHAssembly.ramification_eq D τ, pushforward_eq D c τ]

/-- The canonical original-field place map sends each actual principal divisor
of analytic points to zero modulo the original period lattice. -/
theorem ModularCurve.complexPlaceDictionaryH_abel_class_eq_zero_of_isPrincipal
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (c : AbelPathMap.degreeZero)
    (hc : AlgebraicCurve.Divisor.IsPrincipal
      (Finsupp.mapDomain (complexPlaceDictionaryH M H).pt (c : ℍ →₀ ℤ))) :
    AbelPathMap.classMap (CohCarrier.GammaH M H) c = 0 := by
  rw [AbelPathMap.classMap_apply, Submodule.Quotient.mk_eq_zero, AbelPathMap.aj_apply]
  exact ComplexPlaceDictionaryOf.abelJacobi_mem_periodLatticeOf_gammaH_of_isPrincipal
    M H (complexPlaceDictionaryH M H) c hc
