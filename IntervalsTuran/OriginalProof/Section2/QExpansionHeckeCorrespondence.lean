/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionDegeneracy
public import IntervalsTuran.OriginalProof.Section2.QExpansionBaseChange
public import IntervalsTuran.OriginalProof.Section2.JacobianConstantExtension
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldEmbeddingFinite
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFiniteExtension

@[expose] public section

/-! # Genuine Hecke push-pull on the original q-expansion Picard group

Both embeddings are concrete: α includes Laurent series unchanged, and β
substitutes q^ℓ for q. The modular level-raising theorem proves that β lands
in the auxiliary field. The actual finite-generation theorem proves both
maps finite; characteristic zero gives separability, and the established
degree and norm theorems then supply a genuine endomorphism of Pic⁰.

No totalization by a default map, existence predicate, or proposed Hecke
compatibility is used to define this correspondence.
-/

set_option autoImplicit false
noncomputable section

namespace ModularCurve.HeckeCorrespondence

open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped IntermediateField JacobianBaseChange

variable (K : Type*) [Field K] [Algebra ℚ K]
variable (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ)

local notation "FH" => laurentBaseChange K (xHFunctionField M H)
local notation "FT" => laurentBaseChange K (xHTopFunctionFieldC ℚ M H (M * ℓ))

theorem field_le_aux : FH ≤ FT := by
  apply IntermediateField.adjoin_le_iff.mpr
  rintro y ⟨x, hx, rfl⟩
  exact coeffEmb_mem_laurentBaseChange K (xHFunctionFieldC_le_top ℚ M H (M * ℓ) hx)

/-- The first actual degeneracy embedding is inclusion of Laurent series. -/
def alpha : FH →ₐ[K] FT := IntermediateField.inclusion (field_le_aux K M H ℓ)

@[simp] theorem coe_alpha (x : FH) : (alpha K M H ℓ x : LaurentSeries K) = x :=
  IntermediateField.coe_inclusion _ x

variable [NeZero ℓ]

theorem coeffEmb_qExpand (x : LaurentSeries ℚ) :
    coeffEmb K (qExpand ℚ ℓ x) = qExpand K ℓ (coeffEmb K x) := by
  ext k
  by_cases hk : (ℓ : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    rw [coeffEmb_coeff, qExpand_coeff_mul, qExpand_coeff_mul, coeffEmb_coeff]
  · rw [coeffEmb_coeff, qExpand_coeff_of_not_dvd ℓ _ hk,
      qExpand_coeff_of_not_dvd ℓ _ hk, map_zero]

theorem qExpand_mem_aux {x : LaurentSeries K} (hx : x ∈ FH) : qExpand K ℓ x ∈ FT := by
  rw [mem_laurentBaseChange_iff] at hx
  induction hx using Subfield.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | ⟨z, hz, rfl⟩
    · rw [algebraMap_laurentSeries_eq_single, qExpand_single, mul_zero,
        ← algebraMap_laurentSeries_eq_single]
      exact (laurentBaseChange K _).algebraMap_mem _
    · rw [← coeffEmb_qExpand]
      exact coeffEmb_mem_laurentBaseChange K
        (HeckeDegeneracy.qExpand_mem_xHTopFunctionFieldC ℚ hz)
  | one => simp
  | add x y _ _ hx hy => simpa only [map_add] using add_mem hx hy
  | neg x _ hx => simpa only [map_neg] using neg_mem hx
  | inv x _ hx => simpa only [map_inv₀] using inv_mem hx
  | mul x y _ _ hx hy => simpa only [map_mul] using mul_mem hx hy

/-- The second actual degeneracy embedding substitutes q^ℓ for q. -/
def beta : FH →ₐ[K] FT where
  toFun x := ⟨qExpand K ℓ x, qExpand_mem_aux K M H ℓ x.2⟩
  map_one' := Subtype.ext (map_one (qExpand K ℓ))
  map_mul' x y := Subtype.ext (map_mul (qExpand K ℓ) (x : LaurentSeries K) (y : LaurentSeries K))
  map_zero' := Subtype.ext (map_zero (qExpand K ℓ))
  map_add' x y := Subtype.ext (map_add (qExpand K ℓ) (x : LaurentSeries K) (y : LaurentSeries K))
  commutes' c := Subtype.ext <| by
    change qExpand K ℓ (algebraMap K (LaurentSeries K) c) = algebraMap K (LaurentSeries K) c
    rw [algebraMap_laurentSeries_eq_single, qExpand_single, mul_zero]

@[simp] theorem coe_beta (x : FH) :
    (beta K M H ℓ x : LaurentSeries K) = qExpand K ℓ (x : LaurentSeries K) := rfl

variable [NeZero M]

/-- The proven original function-field finite generation supplies every such
embedding's finiteness, including both genuine degeneracy maps. -/
theorem finite_of_hom (φ : FH →ₐ[K] FT) : FiniteAlong K φ := by
  obtain ⟨x, hx, _⟩ := (JacobianBaseChange.fact_hfg_xH K M H).out
  exact finiteAlong_of_transcendental φ (JacobianBaseChange.fact_hfg_xHTop K M H ℓ).out hx

theorem alpha_finite : FiniteAlong K (alpha K M H ℓ) := finite_of_hom K M H ℓ _

theorem beta_finite : FiniteAlong K (beta K M H ℓ) := finite_of_hom K M H ℓ _

theorem alpha_integral : (alpha K M H ℓ).toRingHom.IsIntegral :=
  integralAlong_of_finiteAlong _ (alpha_finite K M H ℓ)

theorem beta_integral : (beta K M H ℓ).toRingHom.IsIntegral :=
  integralAlong_of_finiteAlong _ (beta_finite K M H ℓ)

variable [CharZero K]

theorem alpha_separable : SeparableAlong K (alpha K M H ℓ) :=
  separableAlong_of_finiteAlong _ (alpha_finite K M H ℓ)

theorem beta_separable : SeparableAlong K (beta K M H ℓ) :=
  separableAlong_of_finiteAlong _ (beta_finite K M H ℓ)

theorem alpha_normFormula : NormFormulaAlong K (alpha K M H ℓ) (alpha_finite K M H ℓ) :=
  normFormulaAlong_of_separableAlong _ (alpha_finite K M H ℓ) (alpha_separable K M H ℓ)

variable [IsAlgClosed K]

/-- The source is the original finite-transcendental q-expansion curve. -/
theorem source_isCurveOver : IsCurveOver K FH :=
  isCurveOver_of_isAlgClosed_of_exists_transcendental
    (JacobianBaseChange.fact_hfg_xH K M H).out

/-- The auxiliary field has its actual discrete-place curve structure. -/
theorem aux_isCurveOver : IsCurveOver K FT :=
  isCurveOver_of_isAlgClosed_of_exists_transcendental
    (JacobianBaseChange.fact_hfg_xHTop K M H ℓ).out

local instance : IsCurveOver K FT := aux_isCurveOver K M H ℓ
local instance : IsCurveOver K FH := source_isCurveOver K M H

/-- Every residue extension in the actual correspondence has degree one over
the algebraically closed constants. -/
theorem inertia_of_hom (φ : FH →ₐ[K] FT) (w : Place K FT) :
    w.inertiaDegAlong φ (integralAlong_of_finiteAlong φ (finite_of_hom K M H ℓ φ)) = 1 := by
  let := algebraAlong φ
  have := isScalarTower_along φ
  have : Module.Finite FH FT := finite_of_hom K M H ℓ φ
  have heq := w.deg_restrict_mul_inertiaDeg (F := FH)
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed (w.restrict FH), one_mul,
    IsCurveOver.deg_eq_one_of_isAlgClosed w] at heq
  exact heq

theorem inertia_alpha (w : Place K FT) :
    w.inertiaDegAlong (alpha K M H ℓ) (alpha_integral K M H ℓ) = 1 :=
  inertia_of_hom K M H ℓ _ w

theorem inertia_beta (w : Place K FT) :
    w.inertiaDegAlong (beta K M H ℓ) (beta_integral K M H ℓ) = 1 :=
  inertia_of_hom K M H ℓ _ w

theorem beta_fundamentalIdentity :
    FundamentalIdentityAlong K (beta K M H ℓ) (beta_integral K M H ℓ) :=
  fundamentalIdentityAlong _ (beta_integral K M H ℓ) (beta_finite K M H ℓ)
    (beta_separable K M H ℓ)

/-- Pull back along q ↦ q^ℓ, then push forward along the actual level inclusion. -/
def divisorHecke : Divisor K FH →+ Divisor K FH :=
  Divisor.correspondence (beta K M H ℓ) (alpha K M H ℓ)
    (beta_integral K M H ℓ) (alpha_integral K M H ℓ)

theorem divisorHecke_degree (D : Divisor K FH) :
    Divisor.degree (divisorHecke K M H ℓ D) =
      (finrankAlong K (beta K M H ℓ) : ℤ) * Divisor.degree D :=
  Divisor.degree_correspondence _ _ _ _ (beta_fundamentalIdentity K M H ℓ) D

theorem divisorHecke_principal {D : Divisor K FH} (hD : D.IsPrincipal) :
    (divisorHecke K M H ℓ D).IsPrincipal :=
  Divisor.correspondence_mem_principal _ _ _ _ (alpha_finite K M H ℓ)
    (alpha_normFormula K M H ℓ) hD

/-- The genuine Hecke correspondence on the original degree-zero Picard quotient. -/
def pic0Hecke : Pic0 K FH →+ Pic0 K FH :=
  Pic0.correspondence (beta K M H ℓ) (alpha K M H ℓ)
    (beta_integral K M H ℓ) (alpha_integral K M H ℓ)
    (beta_fundamentalIdentity K M H ℓ) (alpha_finite K M H ℓ) (alpha_normFormula K M H ℓ)

theorem pic0Hecke_mk (D : Divisor.degZero (K := K) (F := FH)) :
    pic0Hecke K M H ℓ (Pic0.mk D) =
      Pic0.mk (Pic0.degZeroCorrespondence (beta K M H ℓ) (alpha K M H ℓ)
        (beta_integral K M H ℓ) (alpha_integral K M H ℓ)
        (beta_fundamentalIdentity K M H ℓ) D) := rfl

end ModularCurve.HeckeCorrespondence
