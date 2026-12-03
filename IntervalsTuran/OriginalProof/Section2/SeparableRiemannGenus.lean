/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and generic-field integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Generalizes the verified FunctionFieldRiemannGenus argument using the genuine
finite-transcendental pole basis. The pinned upstream genus supplier is retained
under verification/jacobian-work/source/upstream/P2M/Sol/ at
TianyiPeng/fermats-last-theorem, 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SeparablePoleBasis
public import IntervalsTuran.OriginalProof.Section2.AdelicSpecialtyIndex
public import Mathlib.Data.Int.LeastGreatest

/-! # Reached genus and Riemann inequality over perfect constants

The integral-basis growth estimate bounds degree minus dimension for all actual
divisors. Its maximum exists because these values are integers. The existing
adelic quotient theorem then supplies the original specialty index identity.
The final public interfaces construct the required curve structure themselves
from finite generation over a transcendental parameter; neither reached genus
nor a Riemann inequality is an input.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace SeparableRiemannGenus

open Module IntermediateField SeparablePoleBasis

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def lSpaceShiftEquiv (D : Divisor K F) {g : F} (hg : g ≠ 0)
    {Dg : Divisor K F} (hDg : ∀ P, Dg P = P.ord g) :
    LSpace D ≃ₗ[K] LSpace (D + Dg) where
  toFun h := ⟨(h : F) * g⁻¹, by
    rw [mem_lSpace_iff_ord]
    rcases eq_or_ne (h : F) 0 with hh0 | hh0
    · left; rw [hh0, zero_mul]
    · right; intro P
      rw [Finsupp.add_apply, hDg, P.ord_mul hh0 (inv_ne_zero hg), P.ord_inv]
      have := (mem_lSpace_iff_ord.mp h.2).resolve_left hh0 P
      linarith⟩
  invFun k := ⟨(k : F) * g, by
    rw [mem_lSpace_iff_ord]
    rcases eq_or_ne (k : F) 0 with hk0 | hk0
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
    show (h : F) * g⁻¹ * g = (h : F)
    rw [mul_assoc, inv_mul_cancel₀ hg, mul_one]
  right_inv k := by
    apply Subtype.ext
    show (k : F) * g * g⁻¹ = (k : F)
    rw [mul_assoc, mul_inv_cancel₀ hg, mul_one]

local instance [IsCurveOver K F] [Nonempty (Place K F)] (D : Divisor K F) :
    FiniteDimensional K (LSpace D) := finiteDimensional_lSpace D

variable (t : F) (ht : Transcendental K t)
variable [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F]
variable [IsCurveOver K F] [Nonempty (Place K F)]

theorem ell_nsmul_sub_pos_of_growth {c : ℕ}
    (hc : ∀ m : ℕ, c ≤ m →
      ((Module.finrank K⟮t⟯ F) : ℤ) * ((m : ℤ) - c + 1) ≤
        ell (m • poleDivisor t ht))
    {A : Divisor K F} (hA : 0 ≤ A) {m : ℕ} (hm : c ≤ m)
    (hbig : Divisor.degree A <
      ((Module.finrank K⟮t⟯ F) : ℤ) * ((m : ℤ) - c + 1)) :
    0 < ell (m • poleDivisor t ht - A) := by
  have hle : m • poleDivisor t ht - A ≤ m • poleDivisor t ht := by
    intro P
    have hAP : (0 : ℤ) ≤ A P := hA P
    rw [Finsupp.sub_apply]
    linarith
  have hquot := ell_sub_ell_le_degree_sub_degree hle
  rw [map_sub, sub_sub_cancel] at hquot
  have hgrowth := hc m hm
  have : (0 : ℤ) < (ell (m • poleDivisor t ht - A) : ℤ) := by linarith
  exact_mod_cast this

theorem degree_sub_ell_le_of_growth {c : ℕ}
    (hc : ∀ m : ℕ, c ≤ m →
      ((Module.finrank K⟮t⟯ F) : ℤ) * ((m : ℤ) - c + 1) ≤
        ell (m • poleDivisor t ht)) (D : Divisor K F) :
    Divisor.degree D - ell D ≤
      ((Module.finrank K⟮t⟯ F) : ℤ) * ((c : ℤ) - 1) := by
  classical
  let D' : Divisor K F := D ⊔ 0
  have hD'eff : 0 ≤ D' := le_sup_right
  have hDD' : D ≤ D' := le_sup_left
  have hmono : Divisor.degree D - (ell D : ℤ) ≤ Divisor.degree D' - ell D' := by
    have h := ell_sub_ell_le_degree_sub_degree hDD'
    linarith
  let m : ℕ := c + (Divisor.degree D').toNat
  have hcm : c ≤ m := Nat.le_add_right _ _
  have hdegD' : 0 ≤ Divisor.degree D' := Divisor.degree_nonneg_of_nonneg hD'eff
  have hbig : Divisor.degree D' <
      ((Module.finrank K⟮t⟯ F) : ℤ) * ((m : ℤ) - c + 1) := by
    have hcast : (m : ℤ) - c = Divisor.degree D' := by
      simp only [m, Nat.cast_add, add_sub_cancel_left, Int.toNat_of_nonneg hdegD']
    rw [hcast]
    have hn1 : (1 : ℤ) ≤ (Module.finrank K⟮t⟯ F) := by
      have hpos : 0 < (Module.finrank K⟮t⟯ F) := Module.finrank_pos
      exact_mod_cast hpos
    nlinarith
  have hellpos := ell_nsmul_sub_pos_of_growth t ht hc hD'eff hcm hbig
  have hnebot : LSpace (m • poleDivisor t ht - D') ≠ ⊥ := by
    intro h
    rw [ell, h, finrank_bot] at hellpos
    exact lt_irrefl 0 hellpos
  obtain ⟨z, hzL, hz0⟩ := (Submodule.ne_bot_iff _).mp hnebot
  obtain ⟨Dz, hDzord, hDzdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) z hz0
  have hzmem := (mem_lSpace_iff_ord.mp hzL).resolve_left hz0
  have hD'le : D' ≤ m • poleDivisor t ht + Dz := by
    intro P
    have := hzmem P
    simp only [Finsupp.add_apply, Finsupp.sub_apply, neg_sub] at this ⊢
    rw [hDzord]
    linarith
  have hellshift : ell (m • poleDivisor t ht + Dz) = ell (m • poleDivisor t ht) :=
    (lSpaceShiftEquiv (m • poleDivisor t ht) hz0 hDzord).finrank_eq.symm
  have hdegshift : Divisor.degree (m • poleDivisor t ht + Dz) =
      Divisor.degree (m • poleDivisor t ht) := by
    rw [map_add, hDzdeg, add_zero]
  have hmono' : Divisor.degree D' - (ell D' : ℤ) ≤
      Divisor.degree (m • poleDivisor t ht + Dz) - ell (m • poleDivisor t ht + Dz) := by
    have h := ell_sub_ell_le_degree_sub_degree hD'le
    linarith
  rw [hellshift, hdegshift, map_nsmul, nsmul_eq_mul, degree_poleDivisor] at hmono'
  have hgrowth := hc m hcm
  nlinarith

include ht in
theorem riemannGenusBounded : RiemannGenusBounded K F := by
  obtain ⟨c, hc⟩ := exists_poleDivisor_linear_growth t ht
  exact ⟨((Module.finrank K⟮t⟯ F) : ℤ) * ((c : ℤ) - 1),
    degree_sub_ell_le_of_growth t ht hc⟩

include ht in
theorem exists_riemannGenusReachedAt :
    ∃ (γ : ℤ) (D₀ : Divisor K F), RiemannGenusReachedAt γ D₀ := by
  obtain ⟨γ, hγ⟩ := riemannGenusBounded t ht
  obtain ⟨M, ⟨D₀, hD₀⟩, hMmax⟩ :=
    Int.exists_greatest_of_bdd
      (P := fun n => ∃ D : Divisor K F, Divisor.degree D - ell D = n)
      ⟨γ, fun n ⟨D, hD⟩ => hD ▸ hγ D⟩
      ⟨Divisor.degree (0 : Divisor K F) - ell (0 : Divisor K F),
        0, rfl⟩
  refine ⟨M + 1, D₀, inferInstance, ?_, ?_⟩
  · rw [hD₀]; ring
  · intro D
    have := hMmax (Divisor.degree D - ell D) ⟨D, rfl⟩
    linarith

include ht in
theorem stichtenothGenusExists : StichtenothGenusExists K F :=
  ⟨inferInstance, finiteDimensional_lSpace (K := K) 0, exists_riemannGenusReachedAt t ht⟩

theorem riemannGenus_nonneg (hC : ConstantsAreBase K F) {γ : ℤ} {D₀ : Divisor K F}
    (h : RiemannGenusReachedAt γ D₀) : 0 ≤ γ := by
  have hzero := h.isMax 0
  rw [map_zero, ell_zero_eq_one_of_constantsAreBase hC] at hzero
  norm_num at hzero
  omega

end SeparableRiemannGenus

open IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]

/-- Reached genus on the specified finite transcendental function field over
any perfect constants, with a separating parameter constructed in the proof. -/
theorem stichtenothGenusExists_of_perfectField_of_transcendental (x : F)
    (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F] :
    StichtenothGenusExists K F := by
  obtain ⟨t, ht, htfin, htsep⟩ :=
    exists_separating_transcendental_of_perfectField hx inferInstance
  have := htfin
  have := htsep
  have := isCurveOver_of_separating_transcendental ht htfin htsep
  have := exists_place_of_separating_transcendental t ht
  exact SeparableRiemannGenus.stichtenothGenusExists t ht

/-- The actual adelic specialty index and Riemann identity, including
positive characteristic and finite constant fields. -/
theorem exists_genus_riemannIndex_of_perfectField_of_transcendental (x : F)
    (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F] :
    ∃ γ : ℤ, ∀ D : Divisor K F,
      Module.Finite K (adeleSpace K F ⧸ adeleBddPrincipal K F D) ∧
        (indexOfSpecialty D : ℤ) = (ell D : ℤ) - (Divisor.degree D + 1 - γ) := by
  obtain ⟨t, ht, htfin, htsep⟩ :=
    exists_separating_transcendental_of_perfectField hx inferInstance
  have := htfin
  have := htsep
  have := isCurveOver_of_separating_transcendental ht htfin htsep
  have := exists_place_of_separating_transcendental t ht
  obtain ⟨γ, D₀, hγ⟩ := SeparableRiemannGenus.exists_riemannGenusReachedAt t ht
  exact ⟨γ, fun D => indexOfSpecialty_eq_of_genusReached hγ D⟩

/-- Riemann's inequality on the original divisor function spaces. -/
theorem exists_riemann_inequality_of_perfectField_of_transcendental (x : F)
    (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F] :
    ∃ γ : ℤ, ∀ D : Divisor K F, Divisor.degree D + 1 - γ ≤ (ell D : ℤ) := by
  obtain ⟨γ, hγ⟩ := exists_genus_riemannIndex_of_perfectField_of_transcendental x hx
  refine ⟨γ, fun D => ?_⟩
  have heq := (hγ D).2
  have hnonneg : (0 : ℤ) ≤ (indexOfSpecialty D : ℤ) := Int.natCast_nonneg _
  linarith

theorem exists_genus_riemannIndex_of_perfectField_of_exists_transcendental
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) :
    ∃ γ : ℤ, ∀ D : Divisor K F,
      Module.Finite K (adeleSpace K F ⧸ adeleBddPrincipal K F D) ∧
        (indexOfSpecialty D : ℤ) = (ell D : ℤ) - (Divisor.degree D + 1 - γ) := by
  obtain ⟨x, hx, hfin⟩ := hfg
  have := hfin
  exact exists_genus_riemannIndex_of_perfectField_of_transcendental x hx

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
