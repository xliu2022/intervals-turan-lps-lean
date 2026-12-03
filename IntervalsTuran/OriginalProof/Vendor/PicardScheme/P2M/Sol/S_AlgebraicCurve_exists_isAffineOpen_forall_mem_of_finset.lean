/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicCurve_exists_isAffineOpen_forall_mem_of_finset.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_CurveModel
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_isAffineOpen_of_maximal_domain
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_exists_transcendental_mem_range_stalk_iff_ne
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_infinite_setOf_isClosed_singleton
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Opens_range_algebraMap_functionField_eq_iInf
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

namespace P2MW.S_AlgebraicCurve_exists_isAffineOpen_forall_mem_of_finset

universe u

p2m_open "CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial AlgebraicGeometry.Polynomial"

theorem solution
    {k : Type u} [Field k] [IsAlgClosed k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [IsProper c] [SmoothOfRelativeDimension 1 c]
    (F : Finset C) : ∃ U : C.Opens, IsAffineOpen U ∧ ∀ x ∈ F, x ∈ U := by
  classical

  have hinf := AlgebraicCurve.infinite_setOf_isClosed_singleton c
  obtain ⟨Q, hQ, hQF⟩ := (hinf.diff F.finite_toSet).nonempty
  obtain ⟨Q', hQ', hQ'Q⟩ := (hinf.diff (Set.finite_singleton Q)).nonempty
  simp only [Set.mem_setOf_eq] at hQ hQ'

  obtain ⟨f, hf, hfQ⟩ := AlgebraicCurve.exists_transcendental_mem_range_stalk_iff_ne c Q hQ

  let U : C.Opens := ⟨({Q} : Set C)ᶜ, hQ.isOpen_compl⟩
  have hU_mem : ∀ x : C, x ∈ U ↔ x ≠ Q := fun x => by
    change x ∈ ({Q} : Set C)ᶜ ↔ x ≠ Q
    simp
  haveI : Nonempty U := ⟨⟨Q', (hU_mem Q').mpr (by simpa using hQ'Q)⟩⟩

  have hfU : f ∈ (algebraMap Γ(C, U) C.functionField).range := by
    rw [AlgebraicGeometry.Scheme.Opens.range_algebraMap_functionField_eq_iInf]
    simp only [Subring.mem_iInf]
    exact fun x hx => (hfQ x).mpr ((hU_mem x).mp hx)
  obtain ⟨s, hs⟩ := hfU
  have hgerm : C.germToFunctionField U s = f := hs
  refine ⟨U, ?_, fun x hx => (hU_mem x).mpr fun h => hQF (h ▸ hx)⟩

  refine AlgebraicCurve.isAffineOpen_of_maximal_domain c U s (fun x hx => ?_) ?_
  · rw [hgerm] at hx
    exact (hU_mem x).mpr ((hfQ x).mp hx)
  · rw [hgerm]
    exact hf
