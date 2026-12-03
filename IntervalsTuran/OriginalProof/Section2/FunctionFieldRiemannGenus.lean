/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and actual-field integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The principal translation and bounded-genus argument adapt selected declarations
from the fixed upstream Riemann--Roch source retained at
verification/hdimension-work/genus/source-readings/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPoleBasis
public import IntervalsTuran.OriginalProof.Section2.AdelicBoundedQuotients

/-! # Reached Riemann genus on the actual Fricke function field

The actual integral-basis growth and the local quotient inequality bound
deg D - dim L(D) uniformly over every divisor. Since these are integers, the
bound is attained. This is the original Stichtenoth/Riemann genus supplier;
no canonical numerical degree or residue duality is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldRiemannGenus

open AlgebraicCurve LevelNFunctionField FunctionFieldPoleBasis Module
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldFunctionSpace

variable (N : ℕ) [NeZero N]

def lSpaceShiftEquiv (D : Divisor ℂ (FunctionField N)) {g : FunctionField N} (hg : g ≠ 0)
    {Dg : Divisor ℂ (FunctionField N)} (hDg : ∀ P, Dg P = P.ord g) :
    LSpace D ≃ₗ[ℂ] LSpace (D + Dg) where
  toFun h := ⟨(h : FunctionField N) * g⁻¹, by
    rw [mem_lSpace_iff_ord]
    rcases eq_or_ne (h : FunctionField N) 0 with hh0 | hh0
    · left; rw [hh0, zero_mul]
    · right; intro P
      rw [Finsupp.add_apply, hDg, P.ord_mul hh0 (inv_ne_zero hg), P.ord_inv]
      have := (mem_lSpace_iff_ord.mp h.2).resolve_left hh0 P
      linarith⟩
  invFun k := ⟨(k : FunctionField N) * g, by
    rw [mem_lSpace_iff_ord]
    rcases eq_or_ne (k : FunctionField N) 0 with hk0 | hk0
    · left; rw [hk0, zero_mul]
    · right; intro P
      have := (mem_lSpace_iff_ord.mp k.2).resolve_left hk0 P
      rw [Finsupp.add_apply, hDg] at this
      rw [P.ord_mul hk0 hg]
      linarith⟩
  map_add' h₁ h₂ := by apply Subtype.ext; push_cast; ring
  map_smul' c h := by
    apply Subtype.ext
    simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def]
    ring
  left_inv h := by
    apply Subtype.ext
    show (h : FunctionField N) * g⁻¹ * g = (h : FunctionField N)
    rw [mul_assoc, inv_mul_cancel₀ hg, mul_one]
  right_inv k := by
    apply Subtype.ext
    show (k : FunctionField N) * g * g⁻¹ = (k : FunctionField N)
    rw [mul_assoc, mul_inv_cancel₀ hg, mul_one]

theorem ell_nsmul_sub_pos_of_growth {c : ℕ}
    (hc : ∀ m : ℕ, c ≤ m →
      ((PrincipalCuspWidth.Gpm N).index : ℤ) * ((m : ℤ) - c + 1) ≤
        ell (m • poleDivisor N))
    {A : Divisor ℂ (FunctionField N)} (hA : 0 ≤ A) {m : ℕ} (hm : c ≤ m)
    (hbig : Divisor.degree A <
      ((PrincipalCuspWidth.Gpm N).index : ℤ) * ((m : ℤ) - c + 1)) :
    0 < ell (m • poleDivisor N - A) := by
  have hle : m • poleDivisor N - A ≤ m • poleDivisor N := by
    intro P
    have hAP : (0 : ℤ) ≤ A P := hA P
    rw [Finsupp.sub_apply]
    linarith
  have hquot := ell_sub_ell_le_degree_sub_degree hle
  rw [map_sub, sub_sub_cancel] at hquot
  have hgrowth := hc m hm
  have : (0 : ℤ) < (ell (m • poleDivisor N - A) : ℤ) := by linarith
  exact_mod_cast this

theorem degree_sub_ell_le_of_growth {c : ℕ}
    (hc : ∀ m : ℕ, c ≤ m →
      ((PrincipalCuspWidth.Gpm N).index : ℤ) * ((m : ℤ) - c + 1) ≤
        ell (m • poleDivisor N)) (D : Divisor ℂ (FunctionField N)) :
    Divisor.degree D - ell D ≤
      ((PrincipalCuspWidth.Gpm N).index : ℤ) * ((c : ℤ) - 1) := by
  classical
  let D' : Divisor ℂ (FunctionField N) := D ⊔ 0
  have hD'eff : 0 ≤ D' := le_sup_right
  have hDD' : D ≤ D' := le_sup_left
  have hmono : Divisor.degree D - (ell D : ℤ) ≤ Divisor.degree D' - ell D' := by
    have h := ell_sub_ell_le_degree_sub_degree hDD'
    linarith
  let m : ℕ := c + (Divisor.degree D').toNat
  have hcm : c ≤ m := Nat.le_add_right _ _
  have hdegD' : 0 ≤ Divisor.degree D' := Divisor.degree_nonneg_of_nonneg hD'eff
  have hbig : Divisor.degree D' <
      ((PrincipalCuspWidth.Gpm N).index : ℤ) * ((m : ℤ) - c + 1) := by
    have hcast : (m : ℤ) - c = Divisor.degree D' := by
      simp only [m, Nat.cast_add, add_sub_cancel_left, Int.toNat_of_nonneg hdegD']
    rw [hcast]
    have hn1 : (1 : ℤ) ≤ (PrincipalCuspWidth.Gpm N).index := by
      have hpos : 0 < (PrincipalCuspWidth.Gpm N).index := by
        rw [← LevelNExactDegree.card_LevelGrp_eq_Gpm_index]
        exact Fintype.card_pos
      exact_mod_cast hpos
    nlinarith
  have hellpos := ell_nsmul_sub_pos_of_growth N hc hD'eff hcm hbig
  have hnebot : LSpace (m • poleDivisor N - D') ≠ ⊥ := by
    intro h
    rw [ell, h, finrank_bot] at hellpos
    exact lt_irrefl 0 hellpos
  obtain ⟨z, hzL, hz0⟩ := (Submodule.ne_bot_iff _).mp hnebot
  obtain ⟨Dz, hDzord, hDzdeg⟩ := HasPrincipalDivisors.exists_divisor (K := ℂ) z hz0
  have hzmem := (mem_lSpace_iff_ord.mp hzL).resolve_left hz0
  have hD'le : D' ≤ m • poleDivisor N + Dz := by
    intro P
    have := hzmem P
    simp only [Finsupp.add_apply, Finsupp.sub_apply, neg_sub] at this ⊢
    rw [hDzord]
    linarith
  have hellshift : ell (m • poleDivisor N + Dz) = ell (m • poleDivisor N) :=
    (lSpaceShiftEquiv N (m • poleDivisor N) hz0 hDzord).finrank_eq.symm
  have hdegshift : Divisor.degree (m • poleDivisor N + Dz) =
      Divisor.degree (m • poleDivisor N) := by
    rw [map_add, hDzdeg, add_zero]
  have hmono' : Divisor.degree D' - (ell D' : ℤ) ≤
      Divisor.degree (m • poleDivisor N + Dz) - ell (m • poleDivisor N + Dz) := by
    have h := ell_sub_ell_le_degree_sub_degree hD'le
    linarith
  rw [hellshift, hdegshift, map_nsmul, nsmul_eq_mul, degree_poleDivisor] at hmono'
  have hgrowth := hc m hcm
  nlinarith

theorem riemannGenusBounded : RiemannGenusBounded ℂ (FunctionField N) := by
  obtain ⟨c, hc⟩ := exists_poleDivisor_linear_growth N
  exact ⟨((PrincipalCuspWidth.Gpm N).index : ℤ) * ((c : ℤ) - 1),
    degree_sub_ell_le_of_growth N hc⟩

theorem exists_riemannGenusReachedAt :
    ∃ (γ : ℤ) (D₀ : Divisor ℂ (FunctionField N)), RiemannGenusReachedAt γ D₀ := by
  obtain ⟨γ, hγ⟩ := riemannGenusBounded N
  obtain ⟨M, ⟨D₀, hD₀⟩, hMmax⟩ :=
    Int.exists_greatest_of_bdd
      (P := fun n => ∃ D : Divisor ℂ (FunctionField N), Divisor.degree D - ell D = n)
      ⟨γ, fun n ⟨D, hD⟩ => hD ▸ hγ D⟩
      ⟨Divisor.degree (0 : Divisor ℂ (FunctionField N)) - ell (0 : Divisor ℂ (FunctionField N)),
        0, rfl⟩
  refine ⟨M + 1, D₀, inferInstance, ?_, ?_⟩
  · rw [hD₀]; ring
  · intro D
    have := hMmax (Divisor.degree D - ell D) ⟨D, rfl⟩
    linarith

theorem stichtenothGenusExists : StichtenothGenusExists ℂ (FunctionField N) :=
  ⟨⟨FunctionFieldPlaces.pointPlace N UpperHalfPlane.I⟩,
    FunctionFieldFunctionSpace.finiteDimensional_lSpace N 0,
    exists_riemannGenusReachedAt N⟩

theorem riemannGenus_nonneg {γ : ℤ} {D₀ : Divisor ℂ (FunctionField N)}
    (h : RiemannGenusReachedAt γ D₀) : 0 ≤ γ := by
  have hzero := h.isMax 0
  rw [map_zero, FunctionFieldFunctionSpace.ell_zero_eq_one] at hzero
  norm_num at hzero
  omega

end IntervalsTuran.OriginalProof.Section2.FunctionFieldRiemannGenus
