/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a,
P2M/Sol/S_ModularCurve_reductionInputsQExpModL_of_finrank_le_of_genusFF_eq.lean.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionReductionDimension
public import IntervalsTuran.OriginalProof.Section2.RegularProlongation

/-! # The actual Gauss residue field from the degree comparison

A dimension argument proves that the image of the original coefficientwise
Gauss reduction is contained in the modular q-expansion field. Combined with
its already proved surjectivity onto that field, this gives the actual
regular prolongation used in the geometric specialization proof.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical
open IntermediateField ModularCurve Polynomial
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace IntervalsTuran.OriginalProof.Section2.QExpDeuring

section Image

variable {L : Type*} [Field L] [Algebra ℚ L] (A : ValuationSubring L)
variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))

local notation "FF" => laurentBaseChange L (qExpFunctionFieldC ℚ Γ)
local notation "kk" => IsLocalRing.ResidueField A
local notation "Fb" => qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ

set_option maxHeartbeats 6400000 in

theorem resHom_mem
    [Module.Finite (IntermediateField.adjoin L {(jF Γ : FF)}) FF]
    [FiniteDimensional (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb]
    (hle : Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF ≤
      Module.finrank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb)
    (f : gaussRing A Γ) : resHom A Γ f ∈ qExpFunctionFieldC kk Γ := by
  set K0 := IntermediateField.adjoin L {(jF Γ : FF)} with hK0
  set K0' := IntermediateField.adjoin kk {(jbar Γ kk : Fb)} with hK0'
  set n := Module.finrank K0' Fb with hn
  let bbar := Module.finBasisOfFinrankEq K0' Fb hn.symm
  have hb : ∀ i, ∃ b : gaussRing A Γ, resHom A Γ b = ((bbar i : Fb) : LaurentSeries kk) :=
    fun i => exists_resHom_eq A Γ (bbar i).2
  choose b hb using hb
  let v : Option (Fin n) → FF := fun o => o.elim (f : FF) (fun i => (b i : FF))
  have hdep : ¬ LinearIndependent K0 v := by
    intro hli
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_option, Fintype.card_fin] at h
    omega
  obtain ⟨g, hg, i₁, hi₁⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun o => (gaussRing A Γ).valuation ((g o : K0) : FF)) Finset.univ_nonempty
  have hgi₀ : ((g i₀ : K0) : FF) ≠ 0 := by
    intro h0
    apply hi₁
    have := hi₀ i₁ (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ZeroMemClass.coe_eq_zero.mp this
  have hvpos : 0 < (gaussRing A Γ).valuation ((g i₀ : K0) : FF) := (Valuation.pos_iff _).mpr hgi₀

  let c : Option (Fin n) → FF := fun o => ((g o : K0) : FF) / ((g i₀ : K0) : FF)
  have hcK : ∀ o, c o ∈ K0 := fun o => div_mem (g o).2 (g i₀).2
  have hcO : ∀ o, c o ∈ gaussRing A Γ := fun o => by
    rw [← (gaussRing A Γ).valuation_le_one_iff]
    show (gaussRing A Γ).valuation (_ / _) ≤ 1
    rw [map_div₀, div_le_one₀ hvpos]
    exact hi₀ o (Finset.mem_univ o)
  have hci₀ : c i₀ = 1 := div_self hgi₀
  have hrel : ∑ o, c o * v o = 0 := by
    have h1 : ∑ o, ((g o : K0) : FF) * v o = 0 := by
      simpa only [IntermediateField.smul_def, smul_eq_mul] using hg
    calc ∑ o, c o * v o = ((g i₀ : K0) : FF)⁻¹ * ∑ o, ((g o : K0) : FF) * v o := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun o _ => by simp only [c]; ring
      _ = 0 := by rw [h1, mul_zero]

  have ht : ∀ o, ∃ t : K0', ((t : Fb) : LaurentSeries kk) = resHom A Γ ⟨c o, hcO o⟩ :=
    fun o => exists_adjoin_coe_eq_resHom A Γ (hcK o) (hcO o)
  choose t ht using ht
  have hti₀ : t i₀ = 1 := by
    have h1 : (⟨c i₀, hcO i₀⟩ : gaussRing A Γ) = 1 := Subtype.ext hci₀
    have h2 : ((t i₀ : Fb) : LaurentSeries kk) = (((1 : K0') : Fb) : LaurentSeries kk) := by
      rw [ht i₀, h1, map_one]; simp
    exact Subtype.ext (Subtype.ext h2)

  let w : Option (Fin n) → gaussRing A Γ := fun o => o.elim f b
  have hvw : ∀ o, v o = (w o : FF) := by rintro (_ | _) <;> rfl
  have hrelO : ∑ o, (⟨c o, hcO o⟩ : gaussRing A Γ) * w o = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [hvw] at hrel
    exact hrel
  have hres : ∑ o, ((t o : Fb) : LaurentSeries kk) * resHom A Γ (w o) = 0 := by
    have := congrArg (resHom A Γ) hrelO
    simpa only [map_sum, map_mul, map_zero, ht] using this
  have hwn : resHom A Γ (w none) = resHom A Γ f := rfl
  have hws : ∀ i, resHom A Γ (w (some i)) = ((bbar i : Fb) : LaurentSeries kk) := fun i => hb i
  rw [Fintype.sum_option, hwn] at hres
  simp only [hws] at hres
  by_cases htn : t none = 0
  · exfalso
    have hsum : ∑ i, ((t (some i) : Fb) : LaurentSeries kk) * ((bbar i : Fb) : LaurentSeries kk) = 0 := by
      simpa only [htn, ZeroMemClass.coe_zero, zero_mul, zero_add] using hres
    have hsum' : (∑ i, t (some i) • bbar i : Fb) = 0 := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      simp only [IntermediateField.smul_def, smul_eq_mul, IntermediateField.coe_mul] at hsum ⊢
      exact hsum
    have hall := Fintype.linearIndependent_iff.mp bbar.linearIndependent (fun i => t (some i)) hsum'
    have : t i₀ = 0 := by
      rcases i₀ with _ | i
      · exact htn
      · exact hall i
    rw [hti₀] at this
    exact one_ne_zero this
  · have htn' : ((t none : Fb) : LaurentSeries kk) ≠ 0 := by
      intro h; apply htn
      exact Subtype.ext (Subtype.ext (by simpa using h))
    have key : resHom A Γ f =
        -(∑ i, ((t (some i) : Fb) : LaurentSeries kk) * ((bbar i : Fb) : LaurentSeries kk)) /
          ((t none : Fb) : LaurentSeries kk) := by
      rw [eq_div_iff htn', eq_neg_iff_add_eq_zero, mul_comm]
      exact hres
    rw [key]
    exact div_mem (neg_mem (sum_mem fun i _ => mul_mem (t (some i) : Fb).2 (bbar i).2)) (t none : Fb).2

end Image

section Assembly

variable {L : Type*} [Field L] [Algebra ℚ L] (A : ValuationSubring L)
variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))

local notation "FF" => laurentBaseChange L (qExpFunctionFieldC ℚ Γ)
local notation "kk" => IsLocalRing.ResidueField A
local notation "Fb" => qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ

theorem coe_smul' (c : L) (f : FF) :
    ((c • f : FF) : LaurentSeries L) = algebraMap L (LaurentSeries L) c * (f : LaurentSeries L) := by
  rw [IntermediateField.coe_smul, Algebra.smul_def]

theorem exists_smul_mem_gaussRing (f : FF) (hf : f ≠ 0) :
    ∃ c : L, ∃ h : c • f ∈ gaussRing A Γ, resHom A Γ ⟨c • f, h⟩ ≠ 0 := by
  obtain ⟨c, hc0, x₀, y₀, hx₀, hy₀, h⟩ := exists_frac_form A Γ f hf
  have key : ((c⁻¹ • f : FF) : LaurentSeries L) * ι A y₀ = ι A x₀ := by
    rw [coe_smul', mul_assoc, h, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  have hmem : c⁻¹ • f ∈ gaussRing A Γ := (mem_gaussRing_iff A Γ _).mpr ⟨x₀, y₀, hy₀, key⟩
  refine ⟨c⁻¹, hmem, ?_⟩
  rw [Ne, resHom_eq A Γ (f := ⟨_, hmem⟩) hy₀ key]
  exact div_ne_zero hx₀ hy₀

theorem ι_mem_gaussRing {y : LaurentSeries A} (hyF : ι A y ∈ FF) : (⟨ι A y, hyF⟩ : FF) ∈ gaussRing A Γ :=
  ⟨y, 1, by simp, by simp⟩

theorem resHom_ι {y : LaurentSeries A} (hyF : ι A y ∈ FF) :
    resHom A Γ ⟨⟨ι A y, hyF⟩, ι_mem_gaussRing A Γ hyF⟩ = ϖ A y := by
  rw [resHom_eq A Γ (x := y) (y := 1) (by simp) (by simp)]; simp

def resF (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC kk Γ) :
    gaussRing A Γ →+* Fb :=
  (resHom A Γ).codRestrict (qExpFunctionFieldC kk Γ) hmem

theorem coe_resF (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC kk Γ) (f : gaussRing A Γ) : ((resF A Γ hmem f : Fb) : LaurentSeries kk) = resHom A Γ f := rfl

theorem resF_ne_zero_iff (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC kk Γ) (f : gaussRing A Γ) : resF A Γ hmem f ≠ 0 ↔ resHom A Γ f ≠ 0 := by
  rw [Ne, Ne, ← coe_resF A Γ hmem f, ZeroMemClass.coe_eq_zero]

theorem resF_surjective (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC kk Γ) : Function.Surjective (resF A Γ hmem) := fun z => by
  obtain ⟨f, hf⟩ := exists_resHom_eq A Γ z.2
  exact ⟨f, Subtype.ext hf⟩

theorem ker_resF (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC kk Γ) : RingHom.ker (resF A Γ hmem) = IsLocalRing.maximalIdeal (gaussRing A Γ) := by
  ext f
  rw [RingHom.mem_ker, ← resHom_eq_zero_iff, ← coe_resF A Γ hmem f, ZeroMemClass.coe_eq_zero]

theorem resF_algebraMap (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC kk Γ) (a : A) (h : algebraMap L FF a ∈ gaussRing A Γ) :
    resF A Γ hmem ⟨algebraMap L FF a, h⟩ = algebraMap kk Fb (IsLocalRing.residue A a) :=
  Subtype.ext (resHom_algebraMap A Γ a h)

theorem exists_smul_mem_resF (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC kk Γ) (f : FF) (hf : f ≠ 0) :
    ∃ c : L, ∃ h : c • f ∈ gaussRing A Γ, resF A Γ hmem ⟨c • f, h⟩ ≠ 0 := by
  obtain ⟨c, h, hne⟩ := exists_smul_mem_gaussRing A Γ f hf
  exact ⟨c, h, (resF_ne_zero_iff A Γ hmem _).mpr hne⟩

theorem resF_jF (hmem : ∀ f : gaussRing A Γ, resHom A Γ f ∈ qExpFunctionFieldC kk Γ) : resF A Γ hmem ⟨jF Γ, jF_mem_gaussRing A Γ⟩ = jbar Γ kk :=
  Subtype.ext (resHom_jF A Γ)

/-- The Gauss residue of an integral Laurent representative lands in the actual
reduced q-expansion field as a consequence of the degree comparison. -/
theorem coeffMap_residue_mem
    [Module.Finite (IntermediateField.adjoin L {(jF Γ : FF)}) FF]
    [FiniteDimensional (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb]
    (hle : Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF ≤
      Module.finrank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb)
    (y : LaurentSeries A) (hy : ι A y ∈ FF) : ϖ A y ∈ Fb := by
  have h := resHom_mem A Γ hle ⟨⟨ι A y, hy⟩, ι_mem_gaussRing A Γ hy⟩
  rwa [resHom_ι A Γ hy] at h

/-- The actual coefficientwise Gauss reduction is a regular prolongation.
Its image condition is proved by the preceding dimension argument. -/
def regularProlongation
    [Module.Finite (IntermediateField.adjoin L {(jF Γ : FF)}) FF]
    [FiniteDimensional (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb]
    (hle : Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF ≤
      Module.finrank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb) :
    RegularProlongation A FF Fb where
  integers := gaussRing A Γ
  residue := resF A Γ (resHom_mem A Γ hle)
  algebraMap_mem_iff := algebraMap_mem_gaussRing_iff A Γ
  residue_surjective := resF_surjective A Γ (resHom_mem A Γ hle)
  ker_residue := ker_resF A Γ (resHom_mem A Γ hle)
  residue_algebraMap := fun a => resF_algebraMap A Γ (resHom_mem A Γ hle) a _
  exists_smul_mem := exists_smul_mem_resF A Γ (resHom_mem A Γ hle)

end Assembly

end IntervalsTuran.OriginalProof.Section2.QExpDeuring

end
