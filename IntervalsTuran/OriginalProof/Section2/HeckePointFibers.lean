/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckePlaces
public import IntervalsTuran.OriginalProof.Section2.QExpansionRamificationLocal
public import IntervalsTuran.OriginalProof.Section2.QExpansionInteriorPlaceSurjectivity
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialBasic

/-! # The actual Hecke fiber over an interior place is interior

A monic modular relation makes the original j element integral over its
q-substitution. Normal valuation rings then keep every beta fiber over an
analytic place inside the already classified finite-j chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve UpperHalfPlane
open scoped MatrixGroups

namespace ModularCurve.HeckePointFibers

theorem comp_aeval_toRingHom {A B : Type*} [CommRing A] [CommRing B] [Algebra ℤ A]
    [Algebra ℤ B] (f : A →+* B) (y : A) :
    f.comp (Polynomial.aeval (R := ℤ) y).toRingHom =
      (Polynomial.aeval (R := ℤ) (f y)).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a; simp [eq_intCast]
  · simp

theorem aeval_mem_of_mem {A : Type*} [CommRing A] [Algebra ℤ A] {S : Type*} [SetLike S A]
    [SubringClass S A] (s : S) {x : A} (hx : x ∈ s) (p : Polynomial ℤ) :
    Polynomial.aeval x p ∈ s := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [Polynomial.aeval_monomial, eq_intCast]
    exact mul_mem (intCast_mem s a) (pow_mem hx n)

theorem jq_mem_qExpFunctionFieldC (Δ : Subgroup SL(2, ℤ)) : jq ∈ qExpFunctionFieldC ℚ Δ := by
  have h := ModularCurve.jqModC_mem_intFormRatiosC ℚ Δ
  rw [jqModC_rat] at h
  exact intFormRatiosC_subset ℚ Δ h

theorem coeffEmb_jq_eq : coeffEmb ℂ jq = jqModC ℂ := by
  rw [← jqModC_rat]
  exact map_jqModC (algebraMap ℚ ℂ)

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ)

local notation "ΓH" => CohCarrier.GammaH M H
local notation "ΓT" => (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ))

abbrev CF : Type := ↥(laurentBaseChange ℂ (xHFunctionField M H))

abbrev CF' : Type := ↥(laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ)))

def jX : CF M H :=
  ⟨coeffEmb ℂ jq, coeffEmb_mem_laurentBaseChange ℂ (jq_mem_qExpFunctionFieldC (ΓH))⟩

def jX' : CF' M H ℓ :=
  ⟨coeffEmb ℂ jq, coeffEmb_mem_laurentBaseChange ℂ (jq_mem_qExpFunctionFieldC (ΓT))⟩

@[scoped simp] theorem coe_jX : ((jX M H : CF M H) : LaurentSeries ℂ) = coeffEmb ℂ jq := rfl
@[scoped simp] theorem coe_jX' : ((jX' M H ℓ : CF' M H ℓ) : LaurentSeries ℂ) = coeffEmb ℂ jq := rfl



theorem jX_mem_pt (D : ComplexPlaceDictionaryOf (ΓH) (xHFunctionField M H)) (τ : ℍ) :
    jX M H ∈ (D.pt τ).toValuationSubring := by
  have hx : ((jX M H : CF M H) : LaurentSeries ℂ) = jqModC ℂ := coeffEmb_jq_eq
  let c : ℂ := ComplexPlaceDictionaryOf.RamEqCard.jfun τ
  have hne := ComplexPlaceDictionaryOf.RamEqCard.sub_algebraMap_ne_zero (jX M H) hx c
  have hord := ComplexPlaceDictionaryOf.RamEqCard.ord_pos_of_jfun_eq
    (translation_mem_GammaH M H) D (jX M H) hx (σ := τ) rfl
  have hmem : jX M H - algebraMap ℂ (CF M H) c ∈ (D.pt τ).toValuationSubring :=
    ((D.pt τ).mem_iff_ord_nonneg hne).mpr hord.le
  simpa only [sub_add_cancel] using add_mem hmem ((D.pt τ).algebraMap_mem' c)

theorem T_mem_top : ModularGroup.T ∈ (ΓT) := JacobianBaseChange.T_mem_inf M H ℓ

variable [NeZero ℓ]

theorem coe_beta_jX :
    ((HeckeCorrespondence.beta ℂ M H ℓ (jX M H) : CF' M H ℓ) : LaurentSeries ℂ) =
      coeffEmb ℂ (qExpand ℚ ℓ jq) := by
  rw [HeckeCorrespondence.coe_beta, coe_jX, HeckeCorrespondence.coeffEmb_qExpand]

theorem eval_map_Phi_jX [Fact ℓ.Prime] (data : ModularPolynomialData ℓ)
    (hsymm : EvalSymm data.Φ) :
    (data.Φ.map (Polynomial.aeval (R := ℤ) (HeckeCorrespondence.beta ℂ M H ℓ (jX M H))).toRingHom).eval
        (jX' M H ℓ) = 0 := by
  rw [Polynomial.eval_map]
  have hℚ : data.Φ.eval₂ (Polynomial.aeval (R := ℤ) (qExpand ℚ ℓ jq)).toRingHom jq = 0 := by
    rw [← hsymm]; exact data.eval_eq_zero
  have hℂ : data.Φ.eval₂ (Polynomial.aeval (R := ℤ) (coeffEmb ℂ (qExpand ℚ ℓ jq))).toRingHom
      (coeffEmb ℂ jq) = 0 := by
    have := congrArg (coeffEmb ℂ) hℚ
    rwa [Polynomial.hom_eval₂, comp_aeval_toRingHom, map_zero] at this
  set v : CF' M H ℓ →+* LaurentSeries ℂ :=
    (IntermediateField.val (laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ)))).toRingHom
  have hv : Function.Injective v := Subtype.val_injective
  rw [← map_eq_zero_iff v hv, Polynomial.hom_eval₂, comp_aeval_toRingHom]
  have h1 : v (HeckeCorrespondence.beta ℂ M H ℓ (jX M H)) = coeffEmb ℂ (qExpand ℚ ℓ jq) :=
    coe_beta_jX M H ℓ
  have h2 : v (jX' M H ℓ) = coeffEmb ℂ jq := rfl
  rw [h1, h2]
  convert hℂ

theorem exists_pt_eq_of_restrictAlong_beta_of_modularPolynomial [Fact ℓ.Prime]
    (D : ComplexPlaceDictionaryOf (ΓH) (xHFunctionField M H))
    (D' : ComplexPlaceDictionaryOf (ΓT) (xHTopFunctionFieldC ℚ M H (M * ℓ)))
    (data : ModularPolynomialData ℓ) (hsymm : EvalSymm data.Φ)
    (W : Place ℂ (CF' M H ℓ)) (τ : ℍ)
    (hW : W.restrictAlong (HeckeCorrespondence.beta ℂ M H ℓ) (HeckeCorrespondence.beta_integral ℂ M H ℓ) = D.pt τ) :
    ∃ w : ℍ, D'.pt w = W := by
  have hβj : HeckeCorrespondence.beta ℂ M H ℓ (jX M H) ∈ W.toValuationSubring := by
    rw [← HeckeCorrespondence.mem_restrictAlong_iff (HeckeCorrespondence.beta ℂ M H ℓ) (HeckeCorrespondence.beta_integral ℂ M H ℓ), hW]
    exact jX_mem_pt M H D τ
  haveI : Subgroup.FiniteIndex (ΓT) := by
    haveI : (CohCarrier.GammaH M H).FiniteIndex := Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
    haveI : NeZero (M * ℓ) := ⟨mul_ne_zero (NeZero.ne M) (NeZero.ne ℓ)⟩
    infer_instance
  refine ComplexPlaceDictionaryOf.exists_pt_eq_of_mem (ΓT) (T_mem_top M H ℓ)
    (xHTopFunctionFieldC ℚ M H (M * ℓ)) rfl D' W (jX' M H ℓ) (by rw [coe_jX', coeffEmb_jq_eq]) ?_
  refine W.mem_of_eval_monic_eq_zero
    (P := data.Φ.map (Polynomial.aeval (R := ℤ) (HeckeCorrespondence.beta ℂ M H ℓ (jX M H))).toRingHom)
    (data.monic.map _) (fun i => ?_) (eval_map_Phi_jX M H ℓ data hsymm)
  rw [Polynomial.coeff_map]
  exact aeval_mem_of_mem W.toValuationSubring hβj (data.Φ.coeff i)

end ModularCurve.HeckePointFibers
