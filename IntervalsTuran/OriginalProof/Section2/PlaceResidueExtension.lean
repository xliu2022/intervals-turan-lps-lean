/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete sources, statements and exact adaptations are retained in
external-audit/adapter-v0.18/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceRestriction
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Finite residue extensions of places

The existing restriction inclusion induces a finite extension of residue
fields whenever the original function-field extension is finite. Constants
then have finite residue degree above any base place of finite residue degree.
Algebraic closedness is used only after this finiteness has been supplied.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace Place

section FiniteExtension

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F']

open IsLocalRing in

theorem linearIndependent_lift (w : Place K F') {ι : Type*} [Fintype ι]
    (x : ι → w.toValuationSubring)
    (hx : LinearIndependent (w.restrict F).ResidueField
      fun i => (residue w.toValuationSubring (x i) : w.ResidueField)) :
    LinearIndependent F fun i => ((x i : w.toValuationSubring) : F') := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i, g i ≠ 0 := not_forall.mp hne
  set O : ValuationSubring F := (w.restrict F).toValuationSubring

  have hne' : (Finset.univ.filter fun i => g i ≠ 0).Nonempty := ⟨i₀, by simpa using hi₀⟩
  obtain ⟨k, hk, hkmax⟩ := Finset.exists_max_image _ (fun i => O.valuation (g i)) hne'
  have hgk : g k ≠ 0 := by simpa using hk

  have hb : ∀ i, g i / g k ∈ O := by
    intro i
    by_cases hi : g i = 0
    · simp [hi]
    · apply O.mem_of_valuation_le_one
      rw [map_div₀]
      have hk0 : (0 : O.ValueGroup) < O.valuation (g k) := by
        rw [zero_lt_iff]; exact (map_ne_zero _).mpr hgk
      exact (div_le_one₀ hk0).mpr (hkmax i (by simpa using hi))
  let b : ι → O := fun i => ⟨g i / g k, hb i⟩

  have hrel : ∑ i, Place.restrictInclusion F w (b i) * x i = 0 := by
    apply Subtype.ext
    have hcoe : ((∑ i, Place.restrictInclusion F w (b i) * x i : w.toValuationSubring) : F') =
        ∑ i, algebraMap F F' (g i / g k) * (x i : F') := by
      rw [AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [MulMemClass.coe_mul, Place.coe_restrictInclusion]
    rw [hcoe]
    have : ∑ i, algebraMap F F' (g i / g k) * (x i : F') =
        algebraMap F F' (g k)⁻¹ * ∑ i, g i • ((x i : w.toValuationSubring) : F') := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, div_eq_inv_mul, map_mul, mul_assoc]
    rw [this, hg, mul_zero]
    rfl

  have hres : ∑ i, (residue O (b i) : (w.restrict F).ResidueField) •
      (residue w.toValuationSubring (x i) : w.ResidueField) = 0 := by
    have h := congrArg (residue w.toValuationSubring) hrel
    rw [map_sum, map_zero] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Algebra.smul_def, Place.algebraMap_residueField_eq, Place.restrictResidueMap_residue,
      map_mul]
  have hk1 := (Fintype.linearIndependent_iff.mp hx) _ hres k

  have hbk : b k = 1 := Subtype.ext (div_self hgk)
  rw [hbk, map_one] at hk1
  exact one_ne_zero hk1

open IsLocalRing in

theorem finite_residueField (w : Place K F') :
    Module.Finite (w.restrict F).ResidueField w.ResidueField := by
  classical
  rw [← Module.rank_lt_aleph0_iff]
  refine lt_of_le_of_lt (rank_le (n := Module.finrank F F') fun s hs => ?_)
    Cardinal.natCast_lt_aleph0

  choose x hx using fun y : s => residue_surjective (R := w.toValuationSubring) (y : w.ResidueField)
  have hs' : LinearIndependent (w.restrict F).ResidueField
      fun i : s => (residue w.toValuationSubring (x i) : w.ResidueField) := by
    simpa only [hx] using hs
  have := linearIndependent_lift (F := F) w x hs'
  simpa [Fintype.card_coe] using this.fintype_card_le_finrank


theorem inertiaDeg_pos_of_finiteDimensional (w : Place K F') : 0 < w.inertiaDeg F := by
  haveI := finite_residueField (F := F) w
  exact Module.finrank_pos

theorem finite_residueField_over_constants (w : Place K F')
    [Module.Finite K (w.restrict F).ResidueField] : Module.Finite K w.ResidueField := by
  letI := finite_residueField (F := F) w
  exact Module.Finite.trans (w.restrict F).ResidueField w.ResidueField

theorem finite_residueField_of_restrict_eq (w : Place K F') {v : Place K F}
    (hv : v.deg ≠ 0) (hw : w.restrict F = v) : Module.Finite K w.ResidueField := by
  have h : (w.restrict F).deg ≠ 0 := by rwa [hw]
  letI : Module.Finite K (w.restrict F).ResidueField :=
    Module.finite_of_finrank_pos (Nat.pos_of_ne_zero h)
  exact finite_residueField_over_constants (F := F) w

theorem deg_ne_zero_of_restrict_eq (w : Place K F') {v : Place K F}
    (hv : v.deg ≠ 0) (hw : w.restrict F = v) : w.deg ≠ 0 := by
  letI := finite_residueField_of_restrict_eq (F := F) w hv hw
  exact ne_of_gt (show 0 < w.deg from Module.finrank_pos)

end FiniteExtension

theorem deg_eq_one_of_isAlgClosed {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] (v : Place K F) (hv : v.deg ≠ 0) : v.deg = 1 := by
  haveI : Module.Finite K v.ResidueField := Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hv)
  have e : K ≃ₗ[K] v.ResidueField :=
    LinearEquiv.ofBijective (Algebra.linearMap K v.ResidueField) (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  unfold Place.deg
  rw [← e.finrank_eq, Module.finrank_self]


section AlgebraicallyClosed

variable {K F F' : Type*} [Field K] [Field F] [Field F'] [Algebra K F] [Algebra K F']
  [Algebra F F'] [IsScalarTower K F F'] [FiniteDimensional F F'] [IsAlgClosed K]

theorem deg_eq_one_of_restrict_eq (w : Place K F') {v : Place K F}
    (hv : v.deg ≠ 0) (hw : w.restrict F = v) : w.deg = 1 :=
  w.deg_eq_one_of_isAlgClosed (w.deg_ne_zero_of_restrict_eq hv hw)

theorem inertiaDeg_eq_one_of_restrict_eq (w : Place K F') {v : Place K F}
    (hv : v.deg ≠ 0) (hw : w.restrict F = v) : w.inertiaDeg F = 1 := by
  have h := w.deg_restrict_mul_inertiaDeg (F := F)
  rw [hw, v.deg_eq_one_of_isAlgClosed hv, one_mul, w.deg_eq_one_of_restrict_eq hv hw] at h
  exact h

end AlgebraicallyClosed

end Place
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
