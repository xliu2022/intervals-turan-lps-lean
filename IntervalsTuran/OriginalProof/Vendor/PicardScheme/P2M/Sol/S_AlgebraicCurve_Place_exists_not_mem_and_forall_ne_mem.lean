/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Section2.PlaceOrderBasics
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_DivisorClassGroup
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_Repartitions
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_IsCurveOver
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_AdelicIndex
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_stichtenothGenusExists_of_isCurveOver
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_one_le_deg
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

namespace P2MW.S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem

p2m_open "AlgebraicCurve P2MW.S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem.AlgebraicCurve"

namespace AlgebraicCurve
p2m_export "AlgebraicCurve" "Place Divisor Divisor.degree Divisor.degree_single IsCurveOver LSpace ell ConstantsAreBase ell_zero_eq_one_of_constantsAreBase stichtenothGenusExists_of_isCurveOver one_le_deg"
namespace Place
p2m_export "AlgebraicCurve.Place" "deg heightOneSpectrum heightOneSpectrum_asIdeal adicValuation adicValuation_ne_zero adicValuation_coe toValuationSubring adicValuation_le_one_of_mem"
p2m_open "AlgebraicCurve.Place AlgebraicCurve"

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

end AlgebraicCurve.Place

p2m_open "AlgebraicCurve P2MW.S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem.AlgebraicCurve AlgebraicCurve.Place P2MW.S_AlgebraicCurve_Place_exists_not_mem_and_forall_ne_mem.AlgebraicCurve.Place"

theorem solution
    {K F : Type*} [Field K] [PerfectField K] [Field F] [Algebra K F]
    [AlgebraicCurve.IsCurveOver K F] [Algebra.EssFiniteType K F]
    (hC : AlgebraicCurve.ConstantsAreBase K F) (v : AlgebraicCurve.Place K F) :
    ∃ f : F, f ∉ v.toValuationSubring ∧
      ∀ w : AlgebraicCurve.Place K F, w ≠ v → f ∈ w.toValuationSubring := by
  classical
  obtain ⟨_, hfin0, γ, D₀, hR⟩ :=
    AlgebraicCurve.stichtenothGenusExists_of_isCurveOver (K := K) (F := F) hC

  set n : ℕ := γ.toNat + 1 with hn
  set D : Divisor K F := Finsupp.single v (n : ℤ) with hD
  have hdeg : Divisor.degree D = (n : ℤ) * v.deg := Divisor.degree_single v n
  have hvdeg : (1 : ℤ) ≤ v.deg := by exact_mod_cast AlgebraicCurve.one_le_deg v
  have hmax := hR.isMax D
  have hnγ : γ + 1 ≤ (n : ℤ) := by
    have := Int.self_le_toNat γ
    simp only [hn]; push_cast; omega
  have hell : (2 : ℤ) ≤ (ell D : ℤ) := by
    have : (n : ℤ) ≤ Divisor.degree D := by rw [hdeg]; nlinarith
    linarith
  have hell0 : ell (0 : Divisor K F) = 1 := ell_zero_eq_one_of_constantsAreBase hC

  have hnot : ¬ (LSpace D ≤ LSpace (0 : Divisor K F)) := by
    intro hle
    haveI := hfin0
    have hle' : Module.finrank K (LSpace D) ≤ Module.finrank K (LSpace (0 : Divisor K F)) :=
      LinearMap.finrank_le_finrank_of_injective (f := Submodule.inclusion hle)
        (Submodule.inclusion_injective hle)
    have : (ell D : ℤ) ≤ (ell (0 : Divisor K F) : ℤ) := by exact_mod_cast hle'
    rw [hell0] at this
    push_cast at this
    linarith
  obtain ⟨f, hfD, hf0⟩ := Set.not_subset.mp hnot
  have hfD' : f ∈ LSpace D := hfD
  refine ⟨f, ?_, ?_⟩
  ·
    intro hfv
    apply hf0
    show f ∈ LSpace (0 : Divisor K F)
    intro w
    rw [Finsupp.coe_zero, Pi.zero_apply, WithZero.exp_zero]
    by_cases hw : w = v
    · subst hw; exact w.mem_iff_adicValuation_le_one.mp hfv
    · have h := hfD' w
      have hDw : D w = 0 := by rw [hD, Finsupp.single_apply, if_neg (Ne.symm hw)]
      rwa [hDw, WithZero.exp_zero] at h
  · intro w hw
    have h := hfD' w
    have hDw : D w = 0 := by rw [hD, Finsupp.single_apply, if_neg (Ne.symm hw)]
    rw [hDw, WithZero.exp_zero] at h
    exact w.mem_iff_adicValuation_le_one.mpr h
