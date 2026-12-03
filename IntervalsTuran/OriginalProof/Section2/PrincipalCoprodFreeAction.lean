/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Source: TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a. The finite-factor trace
representatives and conjugacy identity are retained; the subgroup bridge
is adapted to the existing actual projection and subgroup image.
See external-audit/adapter-v0.12/principal-coprod-free-action/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CoprodCosetGraph
public import IntervalsTuran.OriginalProof.Section2.SL2CoprodProjection
public import IntervalsTuran.OriginalProof.Section2.PrincipalTraceIndex

/-!
# Free vertex action for the actual principal subgroup image

The general transport needs only membership of minus one and exclusion of
traces zero, one and minus one. It uses the existing specified-generator
isomorphism, projection and subgroup image; no normality or finite index is
assumed. The principal specialization uses the already proved trace exclusion.
-/

@[expose] public section

set_option autoImplicit false

open Matrix MatrixGroups ModularGroup Subgroup
open IntervalsTuran.OriginalProof.Section2.BassSerreCuspSL2
open IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth
open IntervalsTuran.OriginalProof.Section2.GroupTheory
open scoped IntervalsTuran.OriginalProof.Section2.GroupTheory.BassSerre
open scoped IntervalsTuran.OriginalProof.Section2.PrincipalCuspWidth

namespace IntervalsTuran.OriginalProof.Section2.PrincipalCoprodFreeAction

scoped instance factOneLt (i : Fin 2) : Fact (1 < i.val + 2) := ⟨by omega⟩

theorem natCard_G23 (i : Fin 2) : Nat.card (G23 i) = i.val + 2 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]

theorem exists_trace_of_ne_one {i : Fin 2} (x : G23 i) (hx : x ≠ 1) :
    ∃ w : SL(2, ℤ), e (Monoid.CoprodI.of x) = QuotientGroup.mk w ∧
      ((w : Matrix (Fin 2) (Fin 2) ℤ).trace = 0 ∨ (w : Matrix (Fin 2) (Fin 2) ℤ).trace = 1 ∨
        (w : Matrix (Fin 2) (Fin 2) ℤ).trace = -1) := by
  fin_cases i
  · have hh : x = Multiplicative.ofAdd 1 := by
      revert hx; revert x; decide
    subst hh
    exact ⟨S, e_of_zero, Or.inl (by decide)⟩
  · have hh : x = Multiplicative.ofAdd 1 ∨
        x = Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 := by
      revert hx; revert x; decide
    rcases hh with rfl | rfl
    · exact ⟨S * T, e_of_one, Or.inr (Or.inl (by decide))⟩
    · refine ⟨S * T * (S * T), ?_, Or.inr (Or.inr (by decide))⟩
      have h1 : e (Monoid.CoprodI.of (i := 1) (Multiplicative.ofAdd 1)) = QuotientGroup.mk (S * T) :=
        e_of_one
      rw [map_mul, map_mul, QuotientGroup.mk_mul]
      exact congrArg₂ (· * ·) h1 h1

theorem trace_coe_conj (δ w : SL(2, ℤ)) :
    ((δ⁻¹ * w * δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ).trace = (w : Matrix (Fin 2) (Fin 2) ℤ).trace := by
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
    mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

section General

variable (Γ : Subgroup SL(2, ℤ)) (hneg : (-1 : SL(2, ℤ)) ∈ Γ)
  (hΓ : ∀ γ ∈ Γ, (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 0 ∧
    (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ 1 ∧
      (γ : Matrix (Fin 2) (Fin 2) ℤ).trace ≠ -1)
include hneg hΓ

/-- Adapted trace argument through the actual projection and its subgroup preimage. -/
theorem conjTrivial (i : Fin 2) (g : Gp) (x : G23 i)
    (hconj : g⁻¹ * Monoid.CoprodI.of x * g ∈ Hm Γ) : x = 1 := by
  by_contra hx
  obtain ⟨w, hw, htr⟩ := exists_trace_of_ne_one x hx
  obtain ⟨δ, hδ⟩ := π_surjective g
  have hπw : π w = Monoid.CoprodI.of x := by
    rw [π_apply, ← hw, MulEquiv.symm_apply_apply]
  have hmem : δ⁻¹ * w * δ ∈ Γ := by
    apply (mem_Γ_iff Γ hneg _).mpr
    simpa only [map_mul, map_inv, hδ, hπw] using hconj
  have htrace := hΓ _ hmem
  rw [trace_coe_conj] at htrace
  rcases htr with ht | ht | ht
  · exact htrace.1 ht
  · exact htrace.2.1 ht
  · exact htrace.2.2 ht

/-- Every factor has trivial intersection with each conjugate of the actual image. -/
theorem conjTrivial_range (i : Fin 2) :
    Kurosh.ConjTrivial (Monoid.CoprodI.of (M := G23) (i := i)).range (Hm Γ) := by
  rintro g y ⟨x, rfl⟩ hconj
  rw [conjTrivial Γ hneg hΓ i g x hconj, map_one]

/-- The actual image acts freely on the vertices of the existing coset graph. -/
theorem vertex_action_free :
    ∀ h ∈ Hm Γ, ∀ v : BassSerre.Vertex G23, h • v = v → h = 1 :=
  BassSerre.conjTrivial_iff_forall_smul_ne.mp (conjTrivial_range Γ hneg hΓ)

end General

/-- The actual principal image satisfies the factor-conjugacy condition. -/
theorem conjTrivial_range_Gpm (N : ℕ) (hN : 2 ≤ N) (i : Fin 2) :
    Kurosh.ConjTrivial (Monoid.CoprodI.of (M := G23) (i := i)).range (Hm (Gpm N)) :=
  conjTrivial_range (Gpm N) (neg_one_mem_Gpm N) (PrincipalTraceIndex.trace_ne N hN) i

/-- No nonidentity element of the actual principal image fixes a graph vertex. -/
theorem vertex_action_free_Gpm (N : ℕ) (hN : 2 ≤ N) :
    ∀ h ∈ Hm (Gpm N), ∀ v : BassSerre.Vertex G23, h • v = v → h = 1 :=
  vertex_action_free (Gpm N) (neg_one_mem_Gpm N) (PrincipalTraceIndex.trace_ne N hN)

/-- The image has the original principal-group index, including level zero. -/
theorem index_Hm_Gpm (N : ℕ) : (Hm (Gpm N)).index = (Gpm N).index :=
  index_Hm (Gpm N) (neg_one_mem_Gpm N)

/-- Finite index at the levels used by the character bound needs no extra instance. -/
theorem finiteIndex_Hm_Gpm (N : ℕ) (hN : 2 ≤ N) : (Hm (Gpm N)).FiniteIndex := by
  haveI : NeZero N := ⟨by omega⟩
  refine ⟨?_⟩
  rw [index_Hm_Gpm]
  exact Subgroup.FiniteIndex.index_ne_zero

end IntervalsTuran.OriginalProof.Section2.PrincipalCoprodFreeAction
