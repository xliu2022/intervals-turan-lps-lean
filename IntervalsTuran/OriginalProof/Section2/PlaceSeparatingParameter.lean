/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PerfectFieldSeparating
public import IntervalsTuran.OriginalProof.Section2.PlaceApproximation
public import IntervalsTuran.OriginalProof.Section2.PlaceOrderBasics

/-! # A parameter of order one is separating

For the specified finite transcendental function field, order one excludes
membership in the Frobenius image. The already proved degree-p Frobenius
criterion then gives separability over that parameter.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
open IntermediateField

theorem transcendental_of_ord_ne_zero
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) {t : F} (ht : v.ord t ≠ 0) : Transcendental K t := by
  intro h
  have hmem : t ∈ v.toValuationSubring :=
    v.mem_toValuationSubring_of_isIntegral_adjoin (j := 0)
      v.toValuationSubring.zero_mem h.isIntegral.tower_top
  have hinv : t⁻¹ ∈ v.toValuationSubring :=
    v.mem_toValuationSubring_of_isIntegral_adjoin (j := 0)
      v.toValuationSubring.zero_mem h.inv.isIntegral.tower_top
  have h₁ := v.ord_nonneg_of_mem hmem
  have h₂ := v.ord_nonneg_of_mem hinv
  rw [v.ord_inv] at h₂
  omega

theorem isSeparable_adjoin_of_ord_eq_one_of_finiteDimensional
    {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
    {x : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]
    (v : Place K F) {t : F} (ht : v.ord t = 1) :
    Algebra.IsSeparable K⟮t⟯ F := by
  have htr : Transcendental K t := v.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero)
  have : FiniteDimensional K⟮t⟯ F :=
    SeparatingTranscendentalOfPerfectField.finiteDimensional_adjoin_of_transcendental
      hx inferInstance htr
  obtain h0 | ⟨p, hp, hchar⟩ := CharP.exists' K
  · have : CharZero K⟮t⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮t⟯).injective
    have : Algebra.IsAlgebraic K⟮t⟯ F := Algebra.IsAlgebraic.of_finite K⟮t⟯ F
    exact Algebra.IsAlgebraic.isSeparable_of_perfectField
  · have := hp
    have := hchar
    have : CharP F p := charP_of_injective_algebraMap (algebraMap K F).injective p
    have hdeg : Module.finrank (frobenius F p).fieldRange F = p :=
      finrank_frobeniusSubfield_eq_of_transcendental p x hx
    apply isSeparable_of_finrank_fieldRange_frobenius_eq p hdeg
      (⟨t, mem_adjoin_simple_self K t⟩ : K⟮t⟯)
    rintro ⟨a, ha⟩
    have hpow : a ^ p = t := ha
    have hmul : (p : ℤ) * v.ord a = 1 := by
      rw [← v.ord_zpow, zpow_natCast, hpow, ht]
    have hple : 1 < (p : ℤ) := by exact_mod_cast hp.out.one_lt
    have hone := Int.eq_one_of_mul_eq_one_right (by omega : (0 : ℤ) ≤ p) hmul
    omega

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
