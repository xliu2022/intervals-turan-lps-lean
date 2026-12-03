/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
The retained source is external-audit/selected-source/P2M/Sol/
S_ModularCurve_exists_monic_aeval_qExpFrobeniusPushforwardModL_torsion_eq_zero_norm_root_eq_sqrt.lean.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobenius
public import Mathlib.FieldTheory.IntermediateField.Algebraic

/-! # The q-expansion field under arbitrary coefficient extensions

Every field embedding induces an injective map of the actual q-expansion
fields, whose image generates the target over its constants. In characteristic
p, the constructed relative Frobenius restricts to the p-th-power map on the
prime-field model. No finite-generation or purity premise is introduced.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open Polynomial IntermediateField HahnSeries
open scoped MatrixGroups
namespace ModularCurve

theorem coeffMap_qExpand {R S : Type*} [CommRing R] [CommRing S]
    (φ : R →+* S) (N : ℕ) [NeZero N] (f : LaurentSeries R) :
    coeffMap φ (qExpand R N f) = qExpand S N (coeffMap φ f) := by
  ext k
  by_cases hk : (N : ℤ) ∣ k
  · obtain ⟨m, rfl⟩ := hk
    simp only [coeffMap_coeff, qExpand_coeff_mul]
  · rw [coeffMap_coeff, qExpand_coeff_of_not_dvd N f hk, map_zero,
      qExpand_coeff_of_not_dvd N (coeffMap φ f) hk]

namespace QExpWeilTorsion
section CoeffMap

variable {K₀ K : Type*} [Field K₀] [Field K] (φ : K₀ →+* K) (Γ : Subgroup SL(2, ℤ))

theorem coeffMap_intSeriesC (q : PowerSeries ℤ) : coeffMap φ (intSeriesC K₀ q) = intSeriesC K q := by
  ext k
  rw [coeffMap_coeff]
  rcases lt_or_ge k 0 with hk | hk
  · rw [intSeriesC, intSeriesC, ofPowerSeries_coeff_of_neg _ hk, ofPowerSeries_coeff_of_neg _ hk, map_zero]
  · lift k to ℕ using hk with k
    rw [intSeriesC, intSeriesC, HahnSeries.ofPowerSeries_apply_coeff, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_map, eq_intCast, eq_intCast, map_intCast]

theorem coeffMap_injective' : Function.Injective (coeffMap φ) := by
  intro x y h
  ext n
  have := congrArg (fun z : LaurentSeries K => z.coeff n) h
  simp only [coeffMap_coeff] at this
  exact φ.injective this

include φ in
theorem intSeriesC_ne_zero_iff (q : PowerSeries ℤ) : intSeriesC K q ≠ 0 ↔ intSeriesC K₀ q ≠ 0 := by
  rw [← coeffMap_intSeriesC φ]
  refine ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h ?_⟩
  exact coeffMap_injective' φ (h0.trans (map_zero _).symm)

theorem coeffMap_algebraMap' (c : K₀) :
    coeffMap φ (algebraMap K₀ (LaurentSeries K₀) c) = algebraMap K (LaurentSeries K) (φ c) := by
  rw [algebraMap_laurentSeries_eq_single, coeffMap_single, ← algebraMap_laurentSeries_eq_single]

theorem intFormRatiosC_eq_image :
    intFormRatiosC K Γ = coeffMap φ '' intFormRatiosC K₀ Γ := by
  ext y
  constructor
  · rintro ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩
    refine ⟨intSeriesC K₀ pf / intSeriesC K₀ pg,
      ⟨k, f, g, pf, pg, hf, hg, (intSeriesC_ne_zero_iff φ pg).mp hg0, rfl⟩, ?_⟩
    rw [map_div₀, coeffMap_intSeriesC, coeffMap_intSeriesC]
  · rintro ⟨x, ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩, rfl⟩
    refine ⟨k, f, g, pf, pg, hf, hg, (intSeriesC_ne_zero_iff φ pg).mpr hg0, ?_⟩
    rw [map_div₀, coeffMap_intSeriesC, coeffMap_intSeriesC]

theorem coeffMap_mem {x : LaurentSeries K₀} (hx : x ∈ qExpFunctionFieldC K₀ Γ) :
    coeffMap φ x ∈ qExpFunctionFieldC K Γ := by
  let T : Subfield (LaurentSeries K₀) := (qExpFunctionFieldC K Γ).toSubfield.comap (coeffMap φ)
  have hgen : intFormRatiosC K₀ Γ ⊆ (T : Set (LaurentSeries K₀)) := by
    intro y hy
    change coeffMap φ y ∈ qExpFunctionFieldC K Γ
    apply intFormRatiosC_subset K Γ
    rw [intFormRatiosC_eq_image φ Γ]
    exact ⟨y, hy, rfl⟩
  have hconst : Set.range (algebraMap K₀ (LaurentSeries K₀)) ⊆ (T : Set (LaurentSeries K₀)) := by
    rintro y ⟨c, rfl⟩
    change coeffMap φ (algebraMap K₀ (LaurentSeries K₀) c) ∈ qExpFunctionFieldC K Γ
    rw [coeffMap_algebraMap']
    exact (qExpFunctionFieldC K Γ).algebraMap_mem _
  have hle : (qExpFunctionFieldC K₀ Γ).toSubfield ≤ T := by
    rw [qExpFunctionFieldC, IntermediateField.adjoin_toSubfield]
    exact Subfield.closure_le.mpr (Set.union_subset hconst hgen)
  exact hle hx

def baseChange : qExpFunctionFieldC K₀ Γ →+* qExpFunctionFieldC K Γ where
  toFun y := ⟨coeffMap φ y, coeffMap_mem φ Γ y.2⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ _ _)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ _ _)

@[scoped simp] theorem coe_baseChange (y : qExpFunctionFieldC K₀ Γ) :
    ((baseChange φ Γ y : qExpFunctionFieldC K Γ) : LaurentSeries K) = coeffMap φ y := rfl

theorem adjoin_preimage_eq_top {k L : Type*} [Field k] [Field L] [Algebra k L] (S : Set L) :
    IntermediateField.adjoin k
        (((↑) : IntermediateField.adjoin k S → L) ⁻¹' S) = ⊤ := by
  apply IntermediateField.lift_injective
  rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_preimage_eq_of_subset]
  intro x hx
  exact ⟨⟨x, IntermediateField.subset_adjoin k S hx⟩, rfl⟩

theorem adjoin_range_baseChange_eq_top :
    IntermediateField.adjoin K (Set.range (baseChange φ Γ)) = ⊤ := by
  refine top_le_iff.mp ((adjoin_preimage_eq_top (k := K) (intFormRatiosC K Γ)).ge.trans
    (IntermediateField.adjoin.mono _ _ _ ?_))
  rintro x (hx : (x : LaurentSeries K) ∈ intFormRatiosC K Γ)
  obtain ⟨y, hy, hxy⟩ := (Set.ext_iff.mp (intFormRatiosC_eq_image φ Γ) _).mp hx
  exact ⟨⟨y, intFormRatiosC_subset K₀ Γ hy⟩, Subtype.ext (by rw [coe_baseChange, hxy])⟩

theorem exists_transcendental_generator
    (hF : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x) :
    ∃ x₀ : qExpFunctionFieldC K₀ Γ, Transcendental K₀ (x₀ : LaurentSeries K₀) ∧
      Transcendental K (baseChange φ Γ x₀) := by
  obtain ⟨x, hx⟩ := hF

  have h : ∃ y ∈ intFormRatiosC K Γ, Transcendental K y := by
    by_contra hcon
    have halg : Algebra.IsAlgebraic K (qExpFunctionFieldC K Γ) :=
      (IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic (F := K) (E := LaurentSeries K)
        (S := intFormRatiosC K Γ)).mpr fun y hy => by
        by_contra hy'
        exact hcon ⟨y, hy, hy'⟩
    exact hx (halg.isAlgebraic x)
  obtain ⟨y, hy, hyt⟩ := h
  rw [intFormRatiosC_eq_image φ Γ] at hy
  obtain ⟨y₀, hy₀, rfl⟩ := hy
  refine ⟨⟨y₀, intFormRatiosC_subset K₀ Γ hy₀⟩, ?_, ?_⟩
  ·
    rintro ⟨f, hf0, hf⟩
    apply hyt
    refine ⟨f.map φ, (Polynomial.map_ne_zero_iff φ.injective).mpr hf0, ?_⟩
    have key := congrArg (coeffMap φ) hf
    rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂] at key
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    have hcomp : (coeffMap φ).comp (algebraMap K₀ (LaurentSeries K₀)) =
        (algebraMap K (LaurentSeries K)).comp φ := RingHom.ext fun c => coeffMap_algebraMap' φ c
    rw [← hcomp]
    exact key
  ·
    intro halg
    apply hyt
    have := IntermediateField.isAlgebraic_iff.mp halg
    rwa [coe_baseChange] at this

end CoeffMap

section PrimeField

variable (K : Type*) [Field K] (Γ : Subgroup SL(2, ℤ)) (p : ℕ) [Fact p.Prime] [CharP K p]

abbrev cst : ZMod p →+* K := ZMod.castHom (dvd_refl p) K

theorem frobenius_baseChange (x : qExpFunctionFieldC (ZMod p) Γ) :
    qExpFrobeniusModL K Γ p (baseChange (cst K p) Γ x) = baseChange (cst K p) Γ (x ^ p) := by
  apply Subtype.ext
  rw [coe_qExpFrobeniusModL, coe_baseChange, coe_baseChange, ← ModularCurve.coeffMap_qExpand]
  congr 1
  rw [qExpand_eq_pow_of_coeff_fixed (ZMod p) p (x : LaurentSeries (ZMod p)) (fun k => ZMod.pow_card _)]
  exact (SubmonoidClass.coe_pow x p).symm

end PrimeField

end QExpWeilTorsion
end ModularCurve
