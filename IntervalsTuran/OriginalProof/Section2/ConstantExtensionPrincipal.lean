/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ConstantExtensionLSpace

/-! # Principal divisors descend through constant extension

A nonzero function in each of the divisor spaces for D and -D descends using
the proved span equality. Their product has zero divisor and is therefore a
true base constant; the two order inequalities then force D to be principal.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ConstantExtensionPrincipal

section Basic

variable {k L : Type*} [Field k] [Field L] [Algebra k L] (w : Place k L)

theorem ord_nonneg_of_mem {f : L} (hf : f ∈ w.toValuationSubring) : 0 ≤ w.ord f := by
  exact ConstantExtensionUnramified.ord_nonneg_of_mem w hf

theorem ord_algebraMap (a : k) : w.ord (algebraMap k L a) = 0 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h1 := ord_nonneg_of_mem w (w.algebraMap_mem' a)
  have h2 := ord_nonneg_of_mem w (w.algebraMap_mem' a⁻¹)
  rw [map_inv₀, w.ord_inv] at h2
  omega

theorem mem_range_of_isAlgebraic (hC : ConstantsAreBase k L) (y : L) (hy : IsAlgebraic k y) :
    y ∈ (algebraMap k L).range := by
  have hy' : y ∈ LSpace (0 : Divisor k L) := by
    rw [mem_lSpace_iff_ord]
    right
    intro v
    simp only [Finsupp.coe_zero, Pi.zero_apply, neg_zero]
    apply ord_nonneg_of_mem v
    have hint : IsIntegral v.toValuationSubring y := hy.isIntegral.tower_top
    obtain ⟨x, hx⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    rw [← hx]
    exact x.2
  rw [show LSpace (0 : Divisor k L) = _ from hC] at hy'
  obtain ⟨c, hc⟩ := hy'
  exact ⟨c, hc⟩

theorem ord_eq_zero_of_mem_lSpace_zero (hC : ConstantsAreBase k L) {f : L}
    (hf : f ∈ LSpace (0 : Divisor k L)) (v : Place k L) : v.ord f = 0 := by
  rw [show LSpace (0 : Divisor k L) = _ from hC] at hf
  obtain ⟨c, hc⟩ := hf
  rw [← hc]
  exact ord_algebraMap v c

end Basic

section Main

variable {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    [HasPrincipalDivisors K' F']

theorem exists_ne_zero_mem_lSpace
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range)
    (E : Divisor K F) (hE : (Divisor.pullbackConstants K' F' E).IsPrincipal) :
    ∃ x : F, x ≠ 0 ∧ x ∈ LSpace E := by
  obtain ⟨g, hg0, hg⟩ := hE
  have hmem : g⁻¹ ∈ LSpace (Divisor.pullbackConstants K' F' E) := by
    rw [mem_lSpace_iff_ord]
    right
    intro W
    rw [W.ord_inv, ← hg W]
  rw [lSpace_pullbackConstants_eq_span_of_isConstantFieldExtension hgen hconst E]
    at hmem
  by_contra hne
  push Not at hne
  have hzero : (algebraMap F F' '' (LSpace E : Set F)) ⊆ ({0} : Set F') := by
    rintro _ ⟨x, hx, rfl⟩
    have hx0 : x = 0 := by
      by_contra h
      exact hne x h hx
    simp [hx0]
  have h0 : g⁻¹ ∈ Submodule.span K' ({0} : Set F') := Submodule.span_mono hzero hmem
  rw [Submodule.span_zero_singleton, Submodule.mem_bot] at h0
  exact inv_ne_zero hg0 h0

theorem isPrincipal_of_isPrincipal_pullbackConstants
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hC : ConstantsAreBase K F)
    {D : Divisor K F} (hD : (Divisor.pullbackConstants K' F' D).IsPrincipal) :
    D.IsPrincipal := by
  have hconst : ∀ y : F, IsAlgebraic K y → y ∈ (algebraMap K F).range :=
    mem_range_of_isAlgebraic hC
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_mem_lSpace hgen hconst D hD
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_mem_lSpace hgen hconst (-D)
    (by rw [map_neg]; exact (Divisor.principal (K := K') (F := F')).neg_mem hD)
  have hx' := (mem_lSpace_iff_ord.mp hx).resolve_left hx0
  have hy' := (mem_lSpace_iff_ord.mp hy).resolve_left hy0

  have hxy : x * y ∈ LSpace (0 : Divisor K F) := by
    rw [mem_lSpace_iff_ord]
    right
    intro v
    have h1 := hx' v
    have h2 := hy' v
    rw [Finsupp.neg_apply, neg_neg] at h2
    rw [v.ord_mul hx0 hy0, Finsupp.coe_zero, Pi.zero_apply, neg_zero]
    linarith
  refine ⟨y, hy0, fun v => le_antisymm ?_ ?_⟩
  · have h2 := hy' v
    rwa [Finsupp.neg_apply, neg_neg] at h2
  · have h1 := hx' v
    have h0 := ord_eq_zero_of_mem_lSpace_zero hC hxy v
    rw [v.ord_mul hx0 hy0] at h0
    linarith

end Main

end ConstantExtensionPrincipal

theorem Divisor.isPrincipal_of_isPrincipal_pullbackConstants_of_isConstantFieldExtension
    {K K' F F' : Type*} [Field K] [Field K'] [Field F] [Field F']
    [Algebra K K'] [Algebra K' F'] [Algebra K F'] [IsScalarTower K K' F']
    [Algebra K F] [Algebra F F'] [IsScalarTower K F F']
    [Algebra.IsAlgebraic K K'] [Algebra.IsSeparable K K'] [Algebra.IsIntegral F F']
    [HasPrincipalDivisors K' F']
    (hgen : Algebra.adjoin F (Set.range (algebraMap K' F')) = ⊤)
    (hC : ConstantsAreBase K F)
    {D : Divisor K F} (hD : (Divisor.pullbackConstants K' F' D).IsPrincipal) :
    D.IsPrincipal :=
  ConstantExtensionPrincipal.isPrincipal_of_isPrincipal_pullbackConstants hgen hC hD

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
