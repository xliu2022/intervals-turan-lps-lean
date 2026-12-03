/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/arithmetic/upstream/.
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic

/-! # Bounds on roots from their power sums

A Vandermonde inverse separates the distinct roots and their multiplicities.
An exponential bound on all positive power sums bounds each root. The product
identity then upgrades a common upper bound to equality.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.ComplexPowerSumGrowth

open Finset Matrix

theorem norm_le_of_norm_sum_pow_le {ι : Type*} [Fintype ι] (α : ι → ℂ) {R : ℝ} (hR : 0 < R)
    (c : ℝ) (h : ∀ N : ℕ, 1 ≤ N → ‖∑ i, α i ^ N‖ ≤ c * R ^ N) (i₀ : ι) : ‖α i₀‖ ≤ R := by
  classical
  set s : Finset ℂ := Finset.univ.image α with hs_def
  set m : ℕ := s.card with hm_def
  set e : Fin m ≃ {x // x ∈ s} := s.equivFin.symm with he_def
  set β : Fin m → ℂ := fun j => ((e j : {x // x ∈ s}) : ℂ) with hβ_def
  have hβinj : Function.Injective β := by
    intro j j' hjj'
    exact e.injective (Subtype.ext hjj')
  set mult : Fin m → ℕ := fun j => (Finset.univ.filter fun i => α i = β j).card with hmult_def
  have hmult_pos : ∀ j, 0 < mult j := by
    intro j
    have hj : β j ∈ s := (e j).2
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hj
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  have hpow : ∀ N : ℕ, ∑ i, α i ^ N = ∑ j, (mult j : ℂ) * β j ^ N := by
    intro N
    have h1 : ∑ i, α i ^ N =
        ∑ b ∈ s, ((Finset.univ.filter fun i => α i = b).card : ℂ) * b ^ N := by
      have := Finset.sum_comp (s := (Finset.univ : Finset ι)) (fun x : ℂ => x ^ N) α
      rw [this]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [nsmul_eq_mul]
    rw [h1, ← Finset.sum_coe_sort s]
    exact (Fintype.sum_equiv e (fun j => (mult j : ℂ) * β j ^ N)
      (fun x => ((Finset.univ.filter fun i => α i = (x : ℂ)).card : ℂ) * (x : ℂ) ^ N)
      (fun j => rfl)).symm
  set V : Matrix (Fin m) (Fin m) ℂ := Matrix.vandermonde β with hV_def
  have hV : IsUnit V.det := by
    rw [isUnit_iff_ne_zero, hV_def]
    exact (Matrix.det_vandermonde_ne_zero_iff).mpr hβinj
  set u : ℕ → Fin m → ℂ := fun N j => (mult j : ℂ) * β j ^ N with hu_def
  set P : ℕ → Fin m → ℂ := fun N j => ∑ i, α i ^ (N + (j : ℕ)) with hP_def
  have huV : ∀ N, u N ᵥ* V = P N := by
    intro N
    ext j
    simp only [Matrix.vecMul, dotProduct, hV_def, Matrix.vandermonde_apply, hu_def, hP_def]
    rw [hpow]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hu : ∀ N, u N = P N ᵥ* V⁻¹ := by
    intro N
    rw [← huV, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hV, Matrix.vecMul_one]
  set K : Fin m → ℝ := fun j => ∑ l : Fin m, c * R ^ (l : ℕ) * ‖V⁻¹ l j‖ with hK_def
  have hbound : ∀ N : ℕ, 1 ≤ N → ∀ j, (mult j : ℝ) * ‖β j‖ ^ N ≤ K j * R ^ N := by
    intro N hN j
    have hnorm : ‖u N j‖ = (mult j : ℝ) * ‖β j‖ ^ N := by
      simp [hu_def, norm_pow]
    rw [← hnorm, hu N]
    simp only [Matrix.vecMul, dotProduct]
    calc ‖∑ l, P N l * V⁻¹ l j‖
        ≤ ∑ l, ‖P N l * V⁻¹ l j‖ := norm_sum_le _ _
      _ = ∑ l, ‖P N l‖ * ‖V⁻¹ l j‖ := by simp_rw [norm_mul]
      _ ≤ ∑ l : Fin m, (c * R ^ (N + (l : ℕ))) * ‖V⁻¹ l j‖ := by
          gcongr with l _
          exact h _ (by omega)
      _ = K j * R ^ N := by
          rw [hK_def, Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => ?_
          ring
  have hβle : ∀ j, ‖β j‖ ≤ R := by
    intro j
    by_contra hlt
    have hlt : R < ‖β j‖ := not_le.mp hlt
    have hratio : 1 < ‖β j‖ / R := by rwa [one_lt_div hR]
    have htend := tendsto_pow_atTop_atTop_of_one_lt hratio
    obtain ⟨N, hNK, hN1⟩ :=
      ((htend.eventually_gt_atTop (K j)).and (Filter.eventually_ge_atTop 1)).exists
    have hb := hbound N hN1 j
    have hmj : (1 : ℝ) ≤ mult j := by exact_mod_cast hmult_pos j
    have hpowle : ‖β j‖ ^ N ≤ K j * R ^ N := by
      have : ‖β j‖ ^ N ≤ (mult j : ℝ) * ‖β j‖ ^ N :=
        le_mul_of_one_le_left (pow_nonneg (norm_nonneg _) _) hmj
      exact this.trans hb
    have : (‖β j‖ / R) ^ N ≤ K j := by
      rw [div_pow, div_le_iff₀ (pow_pos hR N)]
      exact hpowle
    exact absurd hNK (not_lt.mpr this)
  set x : {x // x ∈ s} := ⟨α i₀, Finset.mem_image_of_mem α (Finset.mem_univ i₀)⟩ with hx_def
  have : β (e.symm x) = α i₀ := by
    simp [hβ_def, hx_def]
  rw [← this]
  exact hβle _

theorem eq_of_prod_eq_pow {ι : Type*} [Fintype ι] (a : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (h0 : ∀ i, 0 ≤ a i) (hle : ∀ i, a i ≤ c) (hprod : ∏ i, a i = c ^ Fintype.card ι) (i₀ : ι) :
    a i₀ = c := by
  classical
  by_contra hne
  have hlt : a i₀ < c := lt_of_le_of_ne (hle i₀) hne
  have hpos : ∀ i, 0 < a i := by
    intro i
    rcases (h0 i).lt_or_eq with h | h
    · exact h
    · exfalso
      have : ∏ i, a i = 0 := Finset.prod_eq_zero (Finset.mem_univ i) h.symm
      rw [this] at hprod
      exact (pow_pos hc _).ne' hprod.symm
  have : ∏ i, a i < ∏ _i : ι, c :=
    Finset.prod_lt_prod₀ (fun i _ => hpos i) (fun i _ => hle i) ⟨i₀, Finset.mem_univ _, hlt⟩
  rw [Finset.prod_const, Finset.card_univ, hprod] at this
  exact lt_irrefl _ this


end IntervalsTuran.OriginalProof.Section2.ComplexPowerSumGrowth
