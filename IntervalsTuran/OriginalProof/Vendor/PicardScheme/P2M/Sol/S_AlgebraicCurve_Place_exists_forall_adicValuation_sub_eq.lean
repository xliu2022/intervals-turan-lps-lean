/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicCurve_Place_exists_forall_adicValuation_sub_eq.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_DivisorClassGroup
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_Repartitions
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_Place_exists_forall_adicValuation_sub_le
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_Place_exists_forall_ord_eq_finset
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_Place_ord_add_eq_of_lt
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_Place_ord_neg
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

namespace P2MW.S_AlgebraicCurve_Place_exists_forall_adicValuation_sub_eq

set_option autoImplicit false

open AlgebraicCurve in

theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F]
    (T : Finset (AlgebraicCurve.Place K F)) (β : AlgebraicCurve.Place K F → F)
    (n : AlgebraicCurve.Place K F → ℤ) :
    ∃ f : F, ∀ v ∈ T, v.adicValuation (f - β v) = WithZero.exp (n v) := by
  obtain ⟨f₀, hf₀⟩ := Place.exists_forall_adicValuation_sub_le T β (fun v => n v - 1)
  obtain ⟨g, hg0, hg⟩ := Place.exists_forall_ord_eq_finset T (fun v => -n v)
  refine ⟨f₀ + g, fun v hv => ?_⟩
  have hgv : v.ord g = -n v := hg v hv
  have hval_g : v.adicValuation g = WithZero.exp (n v) := by
    rw [v.adicValuation_eq_exp_neg_ord hg0, hgv, neg_neg]
  have hsplit : f₀ + g - β v = g + (f₀ - β v) := by ring
  rw [hsplit]
  rcases eq_or_ne (f₀ - β v) 0 with h0 | h0
  · rw [h0, add_zero, hval_g]
  · have hord : 1 - n v ≤ v.ord (f₀ - β v) := by
      have := (v.adicValuation_le_exp_iff).mp (hf₀ v hv)
      rcases this with h | h
      · exact absurd h h0
      · omega
    have hlt : v.ord g < v.ord (f₀ - β v) := by rw [hgv]; omega
    have hne : g + (f₀ - β v) ≠ 0 := by
      intro hz
      rw [eq_neg_of_add_eq_zero_right hz, v.ord_neg] at hlt
      exact lt_irrefl _ hlt
    rw [v.adicValuation_eq_exp_neg_ord hne, (_root_.AlgebraicCurve.Place.ord_add_eq_of_lt v) hg0 h0 hlt, hgv, neg_neg]
