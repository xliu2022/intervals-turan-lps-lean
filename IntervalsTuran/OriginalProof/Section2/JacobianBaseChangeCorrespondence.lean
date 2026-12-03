/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/jacobian-work/source/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.JacobianPicardConorm
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveCorrespondence

/-! # Constant-extension compatibility of restriction, ramification and place fibers -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ModularCurve.JacobianBaseChange
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

local notation "Qb" => AlgebraicClosure ℚ
local notation "FQ" F₀:max => laurentBaseChange Qb F₀
local notation "FC" F₀:max => laurentBaseChange ℂ F₀

theorem inertiaDegAlong_eq_one {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F]
    [Algebra K F'] [IsAlgClosed K] [IsCurveOver K F] [IsCurveOver K F']
    (φ : F →ₐ[K] F') (hφ : φ.toRingHom.IsIntegral) (w : Place K F') : w.inertiaDegAlong φ hφ = 1 := by
  letI := algebraAlong φ
  haveI := isScalarTower_along φ
  haveI := isIntegral_along φ hφ
  have h := Place.deg_restrict_mul_inertiaDeg (F := F) w
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, one_mul] at h
  exact h

section Compat

variable {F₀ F₁ : IntermediateField ℚ (LaurentSeries ℚ)}
  [Fact (HFG Qb F₀)] [Fact (HFG ℂ F₀)] [Fact (HFG Qb F₁)] [Fact (HFG ℂ F₁)]

attribute [local instance] algQbC algF algQbFC isScalarTower_Qb_C_FC isScalarTower_Qb_FQ_FC
  isCurveOverQ isCurveOverC

variable (ψQ : FQ F₀ →ₐ[Qb] FQ F₁) (ψC : FC F₀ →ₐ[ℂ] FC F₁)
  (hψQ : ψQ.toRingHom.IsIntegral) (hψC : ψC.toRingHom.IsIntegral)
  (hc : ∀ f, phi F₁ (ψQ f) = ψC (phi F₀ f))

include hψQ hψC hc

theorem restrictAlong_liftPlace (W : Place Qb (FQ F₁)) :
    (liftPlace F₁ W).restrictAlong ψC hψC = liftPlace F₀ (W.restrictAlong ψQ hψQ) := by
  refine liftPlace_unique F₀ ?_
  ext f
  show ψC (phi F₀ f) ∈ (liftPlace F₁ W).toValuationSubring ↔ ψQ f ∈ W.toValuationSubring
  rw [← hc, mem_liftPlace_iff]

theorem ramificationIndexAlong_liftPlace (W : Place Qb (FQ F₁)) :
    (liftPlace F₁ W).ramificationIndexAlong ψC = W.ramificationIndexAlong ψQ := by
  obtain ⟨f, hf⟩ := exists_ord_eq_one (W.restrictAlong ψQ hψQ)
  have hQ := Place.ord_restrictAlong ψQ hψQ W f
  have hC := Place.ord_restrictAlong ψC hψC (liftPlace F₁ W) (phi F₀ f)
  rw [restrictAlong_liftPlace ψQ ψC hψQ hψC hc, ord_liftPlace, hf, mul_one, ← hc, ord_liftPlace,
    hQ, hf, mul_one] at hC
  exact_mod_cast hC.symm

omit hψQ hc in
theorem mem_restrictAlong_C_iff (W' : Place ℂ (FC F₁)) (x : FC F₀) :
    x ∈ (W'.restrictAlong ψC hψC).toValuationSubring ↔ ψC x ∈ W'.toValuationSubring :=
  Iff.rfl

theorem exists_eq_liftPlace_of_restrictAlong {v : Place Qb (FQ F₀)} {W' : Place ℂ (FC F₁)}
    (hW' : W'.restrictAlong ψC hψC = liftPlace F₀ v) : ∃ W, W' = liftPlace F₁ W := by
  obtain ⟨g, hg⟩ := exists_not_mem v
  refine exists_eq_liftPlace F₁ ⟨ψQ g, fun hmem => hg ?_⟩
  rw [hc, ← mem_restrictAlong_C_iff ψC hψC W' (phi F₀ g), hW'] at hmem
  exact (mem_liftPlace_iff F₀ v g).1 hmem

theorem fiberAlong_liftPlace (v : Place Qb (FQ F₀)) :
    Place.fiberAlong ψC hψC (liftPlace F₀ v) =
      (Place.fiberAlong ψQ hψQ v).map ⟨liftPlace F₁, liftPlace_injective F₁⟩ := by
  ext W'
  rw [Place.mem_fiberAlong, Finset.mem_map]
  constructor
  · intro hW'
    obtain ⟨W, rfl⟩ := exists_eq_liftPlace_of_restrictAlong ψQ ψC hψQ hψC hc hW'
    refine ⟨W, ?_, rfl⟩
    rw [Place.mem_fiberAlong]
    apply liftPlace_injective F₀
    rw [← restrictAlong_liftPlace ψQ ψC hψQ hψC hc W]
    exact hW'
  · rintro ⟨W, hW, rfl⟩
    rw [Place.mem_fiberAlong] at hW
    rw [Function.Embedding.coeFn_mk, restrictAlong_liftPlace ψQ ψC hψQ hψC hc, hW]

end Compat

section Correspondence

variable {F₀ F₁ : IntermediateField ℚ (LaurentSeries ℚ)}
  [Fact (HFG Qb F₀)] [Fact (HFG ℂ F₀)] [Fact (HFG Qb F₁)] [Fact (HFG ℂ F₁)]

attribute [local instance] algQbC algF algQbFC isScalarTower_Qb_C_FC isScalarTower_Qb_FQ_FC
  isCurveOverQ isCurveOverC

variable (αQ βQ : FQ F₀ →ₐ[Qb] FQ F₁) (αC βC : FC F₀ →ₐ[ℂ] FC F₁)
  (hαQ : αQ.toRingHom.IsIntegral) (hβQ : βQ.toRingHom.IsIntegral)
  (hαC : αC.toRingHom.IsIntegral) (hβC : βC.toRingHom.IsIntegral)
  (hcα : ∀ f, phi F₁ (αQ f) = αC (phi F₀ f))
  (hcβ : ∀ f, phi F₁ (βQ f) = βC (phi F₀ f))

include hcα hcβ

/-- Divisor pull-push commutes with constant extension for commuting actual
field embeddings. The restriction and ramification identities above also
prove that every place in the relevant fibers is accounted for. -/
theorem conorm_correspondence (D : Divisor Qb (FQ F₀)) :
    conorm F₀ (Divisor.correspondence βQ αQ hβQ hαQ D) =
      Divisor.correspondence βC αC hβC hαC (conorm F₀ D) := by
  induction D using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add D E hD hE => simp only [map_add, hD, hE]
  | single v n =>
    simp only [Divisor.correspondence_apply, conorm_single, Divisor.pullbackAlong_single,
      map_sum, Divisor.pushforwardAlong_single,
      fiberAlong_liftPlace βQ βC hβQ hβC hcβ,
      Finset.sum_map, Function.Embedding.coeFn_mk,
      ramificationIndexAlong_liftPlace βQ βC hβQ hβC hcβ,
      restrictAlong_liftPlace αQ αC hαQ hαC hcα,
      inertiaDegAlong_eq_one, Nat.cast_one, mul_one]


/-- The same compatibility descends to the actual Picard quotients when the
usual fundamental and norm identities supply their correspondence maps. -/
theorem iota_correspondence
    (hFIQ : FundamentalIdentityAlong Qb βQ hβQ)
    (hFIC : FundamentalIdentityAlong ℂ βC hβC)
    (hfinQ : FiniteAlong Qb αQ) (hfinC : FiniteAlong ℂ αC)
    (hNQ : NormFormulaAlong Qb αQ hfinQ)
    (hNC : NormFormulaAlong ℂ αC hfinC)
    (x : Pic0 Qb (FQ F₀)) :
    iota F₀ (Pic0.correspondence βQ αQ hβQ hαQ hFIQ hfinQ hNQ x) =
      Pic0.correspondence βC αC hβC hαC hFIC hfinC hNC (iota F₀ x) := by
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [Pic0.correspondence_mk, iota_mk, iota_mk, Pic0.correspondence_mk]
  refine congrArg Pic0.mk (Subtype.ext ?_)
  simp only [coe_conormDegZero, Pic0.coe_degZeroCorrespondence]
  exact conorm_correspondence αQ βQ αC βC hαQ hβQ hαC hβC hcα hcβ D

end Correspondence

end ModularCurve.JacobianBaseChange
