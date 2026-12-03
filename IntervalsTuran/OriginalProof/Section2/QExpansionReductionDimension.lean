/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.

Adapted from TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField.
The actual j-parameter, primitive polynomial lifts, and Deuring dimension
argument are retained. Supplier provenance is archived beside the checks.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionGaussValuation
public import IntervalsTuran.OriginalProof.Section2.IntegralJFunction
public import IntervalsTuran.OriginalProof.Section2.LaurentBaseChangeFiniteGeneration

/-! # Finite one-variable structure of the actual reduced q-expansion field

The genuine j-series has pole coefficient one in the residue field. Lifting
linearly independent residue classes through the actual Gauss ring bounds
the dimension by the characteristic-zero field and proves finite generation.
-/

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open scoped Classical
open IntermediateField ModularCurve Polynomial
namespace IntervalsTuran.OriginalProof.Section2.QExpDeuring

section PolyJ

variable {L : Type*} [Field L] [Algebra ℚ L] (A : ValuationSubring L)
variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))

local notation "FF" => laurentBaseChange L (qExpFunctionFieldC ℚ Γ)
local notation "kk" => IsLocalRing.ResidueField A
local notation "Fb" => qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ

theorem exists_primitive_poly {r : L[X]} (hr : r ≠ 0) :
    ∃ c : L, c ≠ 0 ∧ ∃ r₀ : A[X], r = C c * r₀.map A.subtype ∧ r₀.map (IsLocalRing.residue A) ≠ 0 := by
  have hne : (r.support.image r.coeff).Nonempty := by
    rw [Finset.image_nonempty, Polynomial.nonempty_support_iff]; exact hr
  obtain ⟨c, hcT, hcmax⟩ := Finset.exists_max_image _ A.valuation hne
  obtain ⟨n₀, hn₀, rfl⟩ := Finset.mem_image.mp hcT
  have hc0 : r.coeff n₀ ≠ 0 := Polynomial.mem_support_iff.mp hn₀
  have hvx : ∀ n, A.valuation (r.coeff n) ≤ A.valuation (r.coeff n₀) := fun n => by
    by_cases hn : n ∈ r.support
    · exact hcmax _ (Finset.mem_image_of_mem _ hn)
    · rw [Polynomial.notMem_support_iff.mp hn, map_zero]; exact zero_le'
  have hcA : ∀ n, (r.coeff n₀)⁻¹ * r.coeff n ∈ A := fun n => by
    rw [← A.valuation_le_one_iff, map_mul, map_inv₀]
    have hc' : A.valuation (r.coeff n₀) ≠ 0 := by simpa using hc0
    rw [inv_mul_le_one₀ (zero_lt_iff.mpr hc')]
    exact hvx n
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : A[X], r₀.map A.subtype = C (r.coeff n₀)⁻¹ * r := by
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_C_mul]
    exact ⟨⟨_, hcA n⟩, rfl⟩
  refine ⟨r.coeff n₀, hc0, r₀, ?_, ?_⟩
  · rw [hr₀, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hc0, map_one, one_mul]
  · intro h
    have h1 := congrArg (fun p : (IsLocalRing.ResidueField A)[X] => p.coeff n₀) h
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at h1
    have h2 : (r₀.coeff n₀ : L) = 1 := by
      have := congrArg (fun p : L[X] => p.coeff n₀) hr₀
      simp only [Polynomial.coeff_map, Polynomial.coeff_C_mul, inv_mul_cancel₀ hc0] at this
      exact this
    have h3 : r₀.coeff n₀ = 1 := Subtype.ext (by simpa using h2)
    rw [h3, map_one] at h1
    exact one_ne_zero h1

theorem algebraMap_laurentSeries_A (a : A) : algebraMap A (LaurentSeries A) a = HahnSeries.C a := by
  rw [HahnSeries.algebraMap_apply']
  have h1 : algebraMap A (PowerSeries A) a = PowerSeries.C a := by simp
  rw [h1, HahnSeries.ofPowerSeries_C]

theorem ι_aeval (p : A[X]) : ι A (aeval (jqModC A) p) = aeval (jqModC L) (p.map A.subtype) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map, coeffMap_jqModC]
  congr 1
  refine RingHom.ext fun a => ?_
  change ι A (algebraMap A (LaurentSeries A) a) = algebraMap L (LaurentSeries L) (a : L)
  rw [algebraMap_laurentSeries_A]
  exact ι_C A a

theorem ϖ_aeval (p : A[X]) :
    ϖ A (aeval (jqModC A) p) = aeval (jqModC kk) (p.map (IsLocalRing.residue A)) := by
  rw [aeval_def, aeval_def, hom_eval₂, eval₂_map, coeffMap_jqModC]
  congr 1
  refine RingHom.ext fun a => ?_
  change ϖ A (algebraMap A (LaurentSeries A) a) =
    algebraMap kk (LaurentSeries kk) (IsLocalRing.residue A a)
  rw [algebraMap_laurentSeries_A]
  exact ϖ_C A a

theorem aeval_jqModC_ne_zero {K : Type*} [Field K] {p : K[X]} (hp : p ≠ 0) :
    aeval (jqModC K) p ≠ 0 := fun h =>
  hp ((transcendental_iff.mp (ModularCurve.transcendental_jqModC K)) p h)

theorem jqModC_mem_rat : jqModC ℚ ∈ qExpFunctionFieldC ℚ Γ :=
  intFormRatiosC_subset ℚ Γ (ModularCurve.jqModC_mem_intFormRatiosC ℚ Γ)

theorem jqModC_mem_FF : jqModC L ∈ FF := by
  have h := coeffEmb_mem_laurentBaseChange L (jqModC_mem_rat Γ)
  rwa [coeffEmb, coeffMap_jqModC] at h

def jF : FF := ⟨jqModC L, jqModC_mem_FF Γ⟩

theorem coe_jF : ((jF Γ : FF) : LaurentSeries L) = jqModC L := rfl

theorem coe_jF' : ((jF Γ : FF) : LaurentSeries L) = ι A (jqModC A) := by
  rw [coe_jF, coeffMap_jqModC]

def jbar (K : Type*) [Field K] : qExpFunctionFieldC K Γ :=
  ⟨jqModC K, intFormRatiosC_subset K Γ (ModularCurve.jqModC_mem_intFormRatiosC K Γ)⟩

theorem coe_jbar (K : Type*) [Field K] : ((jbar Γ K : qExpFunctionFieldC K Γ) : LaurentSeries K) = jqModC K :=
  rfl

theorem transcendental_jbar (K : Type*) [Field K] :
    Transcendental K (jbar Γ K : qExpFunctionFieldC K Γ) :=
  fun h => transcendental_jqModC K
    ((isAlgebraic_algHom_iff (qExpFunctionFieldC K Γ).val Subtype.val_injective).mpr h)

theorem transcendental_jF : Transcendental L (jF Γ : FF) :=
  fun h => transcendental_jqModC L
    ((isAlgebraic_algHom_iff (laurentBaseChange L (qExpFunctionFieldC ℚ Γ)).val
      Subtype.val_injective).mpr h)

theorem jF_mem_gaussRing : (jF Γ : FF) ∈ gaussRing A Γ :=
  (mem_gaussRing_iff A Γ _).mpr ⟨jqModC A, 1, by rw [map_one]; exact one_ne_zero,
    by rw [map_one, mul_one, coe_jF']⟩

theorem resHom_jF : resHom A Γ ⟨jF Γ, jF_mem_gaussRing A Γ⟩ = jqModC kk := by
  rw [resHom_eq A Γ (f := ⟨jF Γ, jF_mem_gaussRing A Γ⟩) (x := jqModC A) (y := 1)
    (by rw [map_one]; exact one_ne_zero) (by rw [map_one, mul_one]; exact coe_jF' A Γ),
    map_one, div_one, coeffMap_jqModC]

theorem intSeriesC_ne_zero_rat {K : Type*} [Field K] {p : PowerSeries ℤ} (hp : intSeriesC K p ≠ 0) :
    intSeriesC ℚ p ≠ 0 := by
  intro h0
  apply hp
  have hp0 : p = 0 := by
    ext n
    have h1 := congrArg (fun z : LaurentSeries ℚ => z.coeff (n : ℤ)) h0
    simp only [intSeriesC, HahnSeries.ofPowerSeries_apply_coeff, PowerSeries.coeff_map,
      HahnSeries.coeff_zero, eq_intCast, Int.cast_eq_zero] at h1
    simpa using h1
  rw [hp0, intSeriesC_zero]

theorem exists_resHom_eq {z : LaurentSeries kk} (hz : z ∈ qExpFunctionFieldC kk Γ) :
    ∃ f : gaussRing A Γ, resHom A Γ f = z := by
  let S : Subfield (LaurentSeries kk) :=
    { carrier := Set.range (resHom A Γ)
      mul_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f * g, map_mul _ _ _⟩
      one_mem' := ⟨1, map_one _⟩
      add_mem' := by rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩; exact ⟨f + g, map_add _ _ _⟩
      zero_mem' := ⟨0, map_zero _⟩
      neg_mem' := by rintro _ ⟨f, rfl⟩; exact ⟨-f, map_neg _ _⟩
      inv_mem' := by
        rintro _ ⟨f, rfl⟩
        by_cases h0 : resHom A Γ f = 0
        · exact ⟨0, by rw [h0, inv_zero, map_zero]⟩
        · have hu : IsUnit f := by
            by_contra hu
            exact h0 ((resHom_eq_zero_iff A Γ f).mpr
              ((IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hu)))
          obtain ⟨u, rfl⟩ := hu
          refine ⟨↑u⁻¹, ?_⟩
          exact (inv_eq_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])).symm }
  have hle : Subfield.closure (Set.range (algebraMap kk (LaurentSeries kk)) ∪ intFormRatiosC kk Γ)
      ≤ S := by
    rw [Subfield.closure_le]
    rintro z (⟨t, rfl⟩ | ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩)
    · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective t
      exact ⟨⟨_, (algebraMap_mem_gaussRing_iff A Γ (a : L)).mpr a.2⟩, resHom_algebraMap A Γ a _⟩
    ·
      have hgQ : intSeriesC ℚ pg ≠ 0 := intSeriesC_ne_zero_rat hg0
      have hmem : ι A (intSeriesA A pf) / ι A (intSeriesA A pg) ∈ FF := by
        have h := coeffEmb_mem_laurentBaseChange L (div_mem_qExpFunctionFieldC f g hf hg hgQ)
        rwa [map_div₀, coeffEmb_intSeriesC, coeffEmb_intSeriesC, ← ι_intSeriesA A pf,
          ← ι_intSeriesA A pg] at h
      have hϖg : ϖ A (intSeriesA A pg) ≠ 0 := by rwa [ϖ_intSeriesA]
      have hιg : ι A (intSeriesA A pg) ≠ 0 := by
        rw [Ne, ι_eq_zero_iff]; exact ϖ_ne_zero_ne_zero hϖg
      have hw : ((⟨_, hmem⟩ : FF) : LaurentSeries L) * ι A (intSeriesA A pg) = ι A (intSeriesA A pf) := by
        change ι A (intSeriesA A pf) / ι A (intSeriesA A pg) * ι A (intSeriesA A pg) = _
        rw [div_mul_cancel₀ _ hιg]
      have hO : (⟨_, hmem⟩ : FF) ∈ gaussRing A Γ := (mem_gaussRing_iff A Γ _).mpr ⟨_, _, hϖg, hw⟩
      refine ⟨⟨_, hO⟩, ?_⟩
      rw [resHom_eq A Γ (f := ⟨_, hO⟩) hϖg hw, ϖ_intSeriesA, ϖ_intSeriesA]
  obtain ⟨f, hf⟩ := hle (show z ∈ Subfield.closure _ from hz)
  exact ⟨f, hf⟩

set_option maxHeartbeats 6400000 in

theorem exists_adjoin_coe_eq_resHom {g : FF} (hgK : g ∈ IntermediateField.adjoin L {(jF Γ : FF)})
    (hgO : g ∈ gaussRing A Γ) :
    ∃ t : IntermediateField.adjoin kk {(jbar Γ kk : Fb)},
      (((t : Fb) : LaurentSeries kk)) = resHom A Γ ⟨g, hgO⟩ := by
  rw [mem_adjoin_simple_iff] at hgK
  obtain ⟨r, s, hrs⟩ := hgK
  by_cases hg0 : g = 0
  · refine ⟨0, ?_⟩
    have : (⟨g, hgO⟩ : gaussRing A Γ) = 0 := Subtype.ext hg0
    rw [this, map_zero]; rfl
  have hr0 : r ≠ 0 := by rintro rfl; apply hg0; rw [hrs, map_zero, zero_div]
  have hs0 : s ≠ 0 := by rintro rfl; apply hg0; rw [hrs, map_zero, div_zero]
  obtain ⟨cr, hcr, r₀, hr', hr₀⟩ := exists_primitive_poly A hr0
  obtain ⟨cs, hcs, s₀, hs', hs₀⟩ := exists_primitive_poly A hs0
  obtain ⟨R₀, hR₀def⟩ : ∃ R₀, R₀ = aeval (jqModC A) r₀ := ⟨_, rfl⟩
  obtain ⟨S₀, hS₀def⟩ : ∃ S₀, S₀ = aeval (jqModC A) s₀ := ⟨_, rfl⟩
  have hιR : aeval (jqModC L) (r₀.map A.subtype) = ι A R₀ := by rw [hR₀def, ι_aeval]
  have hιS : aeval (jqModC L) (s₀.map A.subtype) = ι A S₀ := by rw [hS₀def, ι_aeval]
  have hϖR : ϖ A R₀ = aeval (jqModC kk) (r₀.map (IsLocalRing.residue A)) := by rw [hR₀def, ϖ_aeval]
  have hϖS : ϖ A S₀ = aeval (jqModC kk) (s₀.map (IsLocalRing.residue A)) := by rw [hS₀def, ϖ_aeval]
  have hR₀ : ϖ A R₀ ≠ 0 := by rw [hϖR]; exact aeval_jqModC_ne_zero hr₀
  have hS₀ : ϖ A S₀ ≠ 0 := by rw [hϖS]; exact aeval_jqModC_ne_zero hs₀
  have hιS₀ : ι A S₀ ≠ 0 := by rw [Ne, ι_eq_zero_iff]; exact ϖ_ne_zero_ne_zero hS₀
  have hιR₀ : ι A R₀ ≠ 0 := by rw [Ne, ι_eq_zero_iff]; exact ϖ_ne_zero_ne_zero hR₀
  have e0 : ∀ p : L[X], ((aeval (jF Γ) p : FF) : LaurentSeries L) = aeval (jqModC L) p := fun p => by
    rw [← coe_jF (L := L) Γ]
    exact (aeval_algHom_apply (laurentBaseChange L (qExpFunctionFieldC ℚ Γ)).val (jF Γ) p).symm
  have e1 : (g : LaurentSeries L) = aeval (jqModC L) r / aeval (jqModC L) s := by
    rw [hrs, IntermediateField.coe_div, e0, e0]
  have hgcoe : (g : LaurentSeries L) * ι A S₀ = algebraMap L _ (cr / cs) * ι A R₀ := by
    rw [e1, hr', hs', map_mul, map_mul, aeval_C, aeval_C, hιR, hιS, map_div₀]
    have hcs' : algebraMap L (LaurentSeries L) cs ≠ 0 := (_root_.map_ne_zero _).mpr hcs
    field_simp
  by_cases he : cr / cs ∈ A
  · have hw : (g : LaurentSeries L) * ι A S₀ = ι A (HahnSeries.C ⟨cr / cs, he⟩ * R₀) := by
      rw [hgcoe, map_mul, ι_C]
    have e0k : ∀ p : kk[X], ((aeval (jbar Γ kk : Fb) p : Fb) : LaurentSeries kk) = aeval (jqModC kk) p :=
      fun p => (aeval_algHom_apply (qExpFunctionFieldC kk Γ).val (jbar Γ kk) p).symm
    have hmemK : ∀ p : kk[X], aeval (jbar Γ kk : Fb) p ∈ IntermediateField.adjoin kk {(jbar Γ kk : Fb)} :=
      fun p => IntermediateField.algebra_adjoin_le_adjoin kk _ (Polynomial.aeval_mem_adjoin_singleton kk _)
    refine ⟨⟨aeval (jbar Γ kk : Fb) (C (IsLocalRing.residue A ⟨cr / cs, he⟩) * r₀.map (IsLocalRing.residue A)) /
      aeval (jbar Γ kk : Fb) (s₀.map (IsLocalRing.residue A)), div_mem (hmemK _) (hmemK _)⟩, ?_⟩
    change (((aeval (jbar Γ kk : Fb) (C (IsLocalRing.residue A ⟨cr / cs, he⟩) * r₀.map (IsLocalRing.residue A)) /
      aeval (jbar Γ kk : Fb) (s₀.map (IsLocalRing.residue A)) : Fb)) : LaurentSeries kk) = _
    rw [resHom_eq A Γ (f := ⟨g, hgO⟩) hS₀ hw, map_mul (ϖ A), ϖ_C, hϖR, hϖS,
      IntermediateField.coe_div, map_mul, IntermediateField.coe_mul, e0k, e0k, aeval_C]
    rw [e0k]
  · exfalso
    obtain ⟨hei, hem⟩ := exists_inv_mem_maximalIdeal A he
    have he0 : cr / cs ≠ 0 := div_ne_zero hcr hcs
    have hg0' : (g : LaurentSeries L) ≠ 0 := fun h => hg0 (Subtype.ext h)
    obtain ⟨g', hg'⟩ : ∃ g' : FF, (g' : LaurentSeries L) = (g : LaurentSeries L)⁻¹ := ⟨g⁻¹, rfl⟩
    obtain ⟨a, ha, hres0⟩ : ∃ a : A, (a : L) = (cr / cs)⁻¹ ∧ IsLocalRing.residue A a = 0 :=
      ⟨⟨_, hei⟩, rfl, Ideal.Quotient.eq_zero_iff_mem.mpr hem⟩
    have hw : (g' : LaurentSeries L) * ι A R₀ = ι A (HahnSeries.C a * S₀) := by
      rw [hg', map_mul, ι_C, ha]
      have hC : algebraMap L (LaurentSeries L) (cr / cs) ≠ 0 := (_root_.map_ne_zero _).mpr he0
      calc (g : LaurentSeries L)⁻¹ * ι A R₀
          = (g : LaurentSeries L)⁻¹ * (algebraMap L (LaurentSeries L) (cr / cs))⁻¹ *
              ((g : LaurentSeries L) * ι A S₀) := by rw [hgcoe]; field_simp
        _ = algebraMap L (LaurentSeries L) (cr / cs)⁻¹ * ι A S₀ := by
              rw [map_inv₀]; field_simp
    have hinvO : g' ∈ gaussRing A Γ := (mem_gaussRing_iff A Γ _).mpr ⟨_, _, hR₀, hw⟩
    have hϖx : ϖ A (HahnSeries.C a * S₀) = 0 := by
      simp only [map_mul (ϖ A), ϖ_C, hres0, map_zero, zero_mul]
    have hres : resHom A Γ ⟨g', hinvO⟩ = 0 := by
      simp only [resHom_eq A Γ (f := ⟨g', hinvO⟩) hR₀ hw, hϖx, zero_div]
    have h1 : (⟨g, hgO⟩ : gaussRing A Γ) * ⟨g', hinvO⟩ = 1 := by
      apply Subtype.ext; apply Subtype.ext
      change (g : LaurentSeries L) * (g' : LaurentSeries L) = 1
      rw [hg']; exact mul_inv_cancel₀ hg0'
    have h2 : resHom A Γ ⟨g, hgO⟩ * resHom A Γ ⟨g', hinvO⟩ = 1 := by
      rw [← map_mul (resHom A Γ), h1, map_one]
    rw [hres, mul_zero] at h2
    exact zero_ne_one h2

end PolyJ

section Deuring

variable {L : Type*} [Field L] [Algebra ℚ L] (A : ValuationSubring L)
variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ))

local notation "FF" => laurentBaseChange L (qExpFunctionFieldC ℚ Γ)
local notation "kk" => IsLocalRing.ResidueField A
local notation "Fb" => qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ

set_option maxHeartbeats 6400000 in

theorem card_le_finrank_of_linearIndependent
    [Module.Finite (IntermediateField.adjoin L {(jF Γ : FF)}) FF]
    (s : Finset Fb)
    (hli : LinearIndependent (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) (fun i : s => (i : Fb))) :
    s.card ≤ Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF := by
  set K0 := IntermediateField.adjoin L {(jF Γ : FF)} with hK0
  set K0' := IntermediateField.adjoin kk {(jbar Γ kk : Fb)} with hK0'
  by_contra hlt
  push Not at hlt

  have hb : ∀ i : s, ∃ b : gaussRing A Γ, resHom A Γ b = ((i : Fb) : LaurentSeries kk) :=
    fun i => exists_resHom_eq A Γ (i : Fb).2
  choose b hb using hb
  let v : s → FF := fun i => (b i : FF)
  have hdep : ¬ LinearIndependent K0 v := by
    intro hli'
    have h := hli'.fintype_card_le_finrank
    rw [Fintype.card_coe] at h
    omega
  obtain ⟨g, hg, i₁, hi₁⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hne : (Finset.univ : Finset s).Nonempty := ⟨i₁, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun o => (gaussRing A Γ).valuation ((g o : K0) : FF)) hne
  have hgi₀ : ((g i₀ : K0) : FF) ≠ 0 := by
    intro h0
    apply hi₁
    have := hi₀ i₁ (Finset.mem_univ _)
    rw [h0, map_zero, le_zero_iff, Valuation.zero_iff] at this
    exact ZeroMemClass.coe_eq_zero.mp this
  have hvpos : 0 < (gaussRing A Γ).valuation ((g i₀ : K0) : FF) := (Valuation.pos_iff _).mpr hgi₀

  let c : s → FF := fun o => ((g o : K0) : FF) / ((g i₀ : K0) : FF)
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

  have hrelO : ∑ o, (⟨c o, hcO o⟩ : gaussRing A Γ) * b o = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [v] at hrel
    exact hrel
  have hres : ∑ o, ((t o : Fb) : LaurentSeries kk) * ((o : Fb) : LaurentSeries kk) = 0 := by
    have := congrArg (resHom A Γ) hrelO
    simpa only [map_sum, map_mul, map_zero, ht, hb] using this
  have hsum' : (∑ o, t o • ((o : Fb)) : Fb) = 0 := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    simp only [IntermediateField.smul_def, smul_eq_mul, IntermediateField.coe_mul] at hres ⊢
    exact hres
  have hall := Fintype.linearIndependent_iff.mp hli t hsum'
  have : t i₀ = 0 := hall i₀
  rw [hti₀] at this
  exact one_ne_zero this

theorem finiteDimensional_and_finrank_le
    [Module.Finite (IntermediateField.adjoin L {(jF Γ : FF)}) FF] :
    FiniteDimensional (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb ∧
      Module.finrank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb ≤
        Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF := by
  have hrank : Module.rank (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb ≤
      (Module.finrank (IntermediateField.adjoin L {(jF Γ : FF)}) FF : ℕ) :=
    rank_le fun s hs => card_le_finrank_of_linearIndependent A Γ s hs
  have hfin : Module.Finite (IntermediateField.adjoin kk {(jbar Γ kk : Fb)}) Fb :=
    Module.rank_lt_aleph0_iff.mp (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  exact ⟨hfin, Module.finrank_le_of_rank_le hrank⟩

end Deuring

section Exchange

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem finite_adjoin_adjoin {x t : F} (hfin : FiniteDimensional (IntermediateField.adjoin K {x}) F) :
    Module.Finite (IntermediateField.adjoin (IntermediateField.adjoin K {t}) {x}) F := by
  set Kx := IntermediateField.adjoin K {x} with hKx
  set Kt := IntermediateField.adjoin K {t} with hKt
  set E := IntermediateField.adjoin Kt {x} with hE
  obtain ⟨B, hB⟩ := Module.finite_def.mp hfin
  refine Module.finite_def.mpr ⟨B, ?_⟩
  rw [eq_top_iff]
  rintro f -
  have hf : f ∈ Submodule.span Kx (B : Set F) := by rw [hB]; exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul a y _ hy =>
      have haE : (a : F) ∈ E := by
        have hle : Kx ≤ E.restrictScalars K :=
          IntermediateField.adjoin_simple_le_iff.mpr
            ((IntermediateField.mem_restrictScalars K).mpr (IntermediateField.mem_adjoin_simple_self Kt x))
        exact hle a.2
      have : (a • y : F) = (⟨(a : F), haE⟩ : E) • y := rfl
      rw [this]
      exact Submodule.smul_mem _ _ hy

theorem isAlgebraic_of_sum_aeval_mul_pow_eq_zero {x t : F} (ht : Transcendental K t) {n : ℕ}
    (c : Fin n → K[X]) (hrel : ∑ i : Fin n, aeval x (c i) * t ^ (i : ℕ) = 0)
    (hne : ∃ i, aeval x (c i) ≠ 0) :
    IsAlgebraic (IntermediateField.adjoin K {t}) x := by
  set Kt := IntermediateField.adjoin K {t} with hKt
  let th : Kt := ⟨t, IntermediateField.mem_adjoin_simple_self K t⟩
  let q : Kt[X] := ∑ i : Fin n, C (th ^ (i : ℕ)) * (c i).map (algebraMap K Kt)
  refine ⟨q, ?_, ?_⟩
  · intro hq
    obtain ⟨i₁, hi₁⟩ := hne
    have hc : c i₁ ≠ 0 := by rintro h; exact hi₁ (by rw [h, map_zero])
    obtain ⟨m, hm⟩ : ∃ m, (c i₁).coeff m ≠ 0 := by
      by_contra h
      push Not at h
      exact hc (Polynomial.ext fun m => by simpa using h m)
    have hcoeff := congrArg (fun p : Kt[X] => ((p.coeff m : Kt) : F)) hq
    simp only [q, finsetSum_coeff, coeff_C_mul, coeff_map, coeff_zero, ZeroMemClass.coe_zero] at hcoeff
    rw [AddSubmonoidClass.coe_finsetSum] at hcoeff

    have hpoly : aeval t (∑ i : Fin n, C ((c i).coeff m) * X ^ (i : ℕ)) = 0 := by
      rw [map_sum]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans hcoeff
      rw [map_mul, aeval_C, map_pow, aeval_X, IntermediateField.coe_mul, IntermediateField.coe_pow,
        mul_comm]
      rfl
    have hzero := (transcendental_iff.mp ht) _ hpoly
    have hcm := congrArg (fun p : K[X] => p.coeff (i₁ : ℕ)) hzero
    simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcm
    rw [Finset.sum_eq_single i₁ (fun j _ hj => by
        rw [if_neg (fun h => hj (Fin.ext h.symm)), mul_zero]) (fun h => absurd (Finset.mem_univ _) h),
      if_pos rfl, mul_one] at hcm
    exact hm hcm
  · have h1 : (aeval x q : F) = ∑ i : Fin n, aeval x (c i) * t ^ (i : ℕ) := by
      simp only [q, map_sum, map_mul, aeval_C, map_pow]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aeval_map_algebraMap, mul_comm]
      rfl
    rw [h1, hrel]

set_option maxHeartbeats 3200000 in

theorem finiteDimensional_adjoin_of_transcendental {x t : F}
    (hfin : FiniteDimensional (IntermediateField.adjoin K {x}) F) (ht : Transcendental K t) :
    FiniteDimensional (IntermediateField.adjoin K {t}) F := by
  set Kx := IntermediateField.adjoin K {x} with hKx
  set Kt := IntermediateField.adjoin K {t} with hKt
  haveI := hfin

  set d := Module.finrank Kx F with hd
  have hdep : ¬ LinearIndependent Kx (fun i : Fin (d + 1) => t ^ (i : ℕ)) := by
    intro hli
    have h := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at h
    omega
  obtain ⟨g, hg, i₁, hi₁⟩ := Fintype.not_linearIndependent_iff.mp hdep

  have hrs : ∀ i, ∃ r s : K[X], aeval x s ≠ 0 ∧ ((g i : Kx) : F) * aeval x s = aeval x r := by
    intro i
    obtain ⟨r, s, h⟩ := (mem_adjoin_simple_iff K ((g i : Kx) : F)).mp (g i).2
    by_cases hs : aeval x s = 0
    · refine ⟨0, 1, by rw [map_one]; exact one_ne_zero, ?_⟩
      rw [h, hs, div_zero, zero_mul, map_zero]
    · exact ⟨r, s, hs, by rw [h, div_mul_cancel₀ _ hs]⟩
  choose r s hs hgrs using hrs

  let c : Fin (d + 1) → K[X] := fun i => r i * ∏ j ∈ Finset.univ.erase i, s j
  have hD : ∀ i, aeval x (c i) = ((g i : Kx) : F) * ∏ j, aeval x (s j) := by
    intro i
    simp only [c, map_mul, map_prod]
    rw [← Finset.mul_prod_erase Finset.univ (fun j => aeval x (s j)) (Finset.mem_univ i), ← mul_assoc,
      hgrs i]
  have hprod : ∏ j, aeval x (s j) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hs j
  have hrel : ∑ i : Fin (d + 1), aeval x (c i) * t ^ (i : ℕ) = 0 := by
    have h1 : ∑ i : Fin (d + 1), ((g i : Kx) : F) * t ^ (i : ℕ) = 0 := by
      simpa only [IntermediateField.smul_def, smul_eq_mul] using hg
    calc ∑ i : Fin (d + 1), aeval x (c i) * t ^ (i : ℕ)
        = (∏ j, aeval x (s j)) * ∑ i : Fin (d + 1), ((g i : Kx) : F) * t ^ (i : ℕ) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by rw [hD]; ring
      _ = 0 := by rw [h1, mul_zero]
  have hne : ∃ i, aeval x (c i) ≠ 0 := by
    refine ⟨i₁, ?_⟩
    rw [hD]
    exact mul_ne_zero (fun h => hi₁ (Subtype.ext h)) hprod

  have halg : IsAlgebraic Kt x := isAlgebraic_of_sum_aeval_mul_pow_eq_zero ht c hrel hne
  haveI : FiniteDimensional Kt (IntermediateField.adjoin Kt {x}) :=
    IntermediateField.adjoin.finiteDimensional halg.isIntegral
  haveI : Module.Finite (IntermediateField.adjoin Kt {x}) F := finite_adjoin_adjoin hfin
  exact Module.Finite.trans (IntermediateField.adjoin Kt {x}) F

end Exchange

section Finite

variable (L : Type*) [Field L] [Algebra ℚ L]
variable (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex]

local notation "FF" => laurentBaseChange L (qExpFunctionFieldC ℚ Γ)

theorem finite_adjoin_jF (hT : ModularGroup.T ∈ Γ) :
    Module.Finite (IntermediateField.adjoin L {(jF Γ : FF)}) FF := by
  obtain ⟨x, -, hfin⟩ :=
    ModularCurve.JOneES.exists_transcendental_finiteDimensional_laurentBaseChange L Γ hT
  exact finiteDimensional_adjoin_of_transcendental hfin (transcendental_jF Γ)

end Finite


end IntervalsTuran.OriginalProof.Section2.QExpDeuring

open IntervalsTuran.OriginalProof.Section2.QExpDeuring in
theorem ModularCurve.exists_transcendental_finiteDimensional_qExpFunctionFieldC_residueField (L : Type*) [Field L] [Algebra ℚ L] (A : ValuationSubring L)
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex]
    (hT : ModularGroup.T ∈ Γ) :
    ∃ x : ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ,
      (x : LaurentSeries (IsLocalRing.ResidueField A)) =
          ModularCurve.jqModC (IsLocalRing.ResidueField A) ∧
      Transcendental (IsLocalRing.ResidueField A) x ∧
      FiniteDimensional
        (IntermediateField.adjoin (IsLocalRing.ResidueField A)
          ({x} : Set (ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)))
        (ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) ∧
      ∀ (y : ModularCurve.laurentBaseChange L (ModularCurve.qExpFunctionFieldC ℚ Γ)),
        (y : LaurentSeries L) = ModularCurve.jqModC L →
        Module.finrank
            (IntermediateField.adjoin (IsLocalRing.ResidueField A)
              ({x} : Set (ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ)))
            (ModularCurve.qExpFunctionFieldC (IsLocalRing.ResidueField A) Γ) ≤
          Module.finrank
            (IntermediateField.adjoin L
              ({y} : Set (ModularCurve.laurentBaseChange L (ModularCurve.qExpFunctionFieldC ℚ Γ))))
            (ModularCurve.laurentBaseChange L (ModularCurve.qExpFunctionFieldC ℚ Γ)) := by
  haveI := finite_adjoin_jF L Γ hT
  obtain ⟨hfin, hle⟩ := finiteDimensional_and_finrank_le A Γ
  refine ⟨jbar Γ (IsLocalRing.ResidueField A), coe_jbar Γ _, transcendental_jbar Γ _, hfin, ?_⟩
  intro y hy
  obtain rfl : y = jF Γ := Subtype.ext (hy.trans (coe_jF Γ).symm)
  exact hle

