/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete source and exact adaptations are retained in external-audit/adapter-v0.19/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurvePlaces
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Finitely supported divisors on the existing discrete places

The principal-divisor property records both finite support and degree zero.
Constructing a divisor from finite support alone does not assert that property.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

abbrev Divisor : Type _ := Place K F →₀ ℤ

namespace Divisor

variable {K F}

def degree : Divisor K F →+ ℤ :=
  Finsupp.liftAddHom fun v => AddMonoidHom.mulRight (v.deg : ℤ)

@[simp]
theorem degree_single (v : Place K F) (n : ℤ) :
    degree (Finsupp.single v n) = n * v.deg := by
  simp [degree]

theorem degree_eq_sum (D : Divisor K F) :
    degree D = ∑ v ∈ D.support, D v * (v.deg : ℤ) := by
  simp [degree, Finsupp.sum]

end Divisor

class HasPrincipalDivisors : Prop where
  exists_divisor : ∀ f : F, f ≠ 0 → ∃ D : Divisor K F,
    (∀ v : Place K F, D v = v.ord f) ∧ Divisor.degree D = 0

variable {K F}

def divisorOfFiniteSupport (f : F) (hf : {v : Place K F | v.ord f ≠ 0}.Finite) :
    Divisor K F :=
  ⟨hf.toFinset, fun v => v.ord f, fun v => by simp [Set.Finite.mem_toFinset]⟩

@[simp]
theorem divisorOfFiniteSupport_apply (f : F)
    (hf : {v : Place K F | v.ord f ≠ 0}.Finite) (v : Place K F) :
    divisorOfFiniteSupport f hf v = v.ord f := rfl

theorem divisorOfFiniteSupport_unique (f : F)
    (hf : {v : Place K F | v.ord f ≠ 0}.Finite) (D : Divisor K F)
    (hD : ∀ v : Place K F, D v = v.ord f) : D = divisorOfFiniteSupport f hf :=
  Finsupp.ext hD

theorem finite_setOf_ord_ne_zero_of_hasPrincipalDivisors [HasPrincipalDivisors K F]
    (f : F) : {v : Place K F | v.ord f ≠ 0}.Finite := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  obtain ⟨D, hD, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  refine D.support.finite_toSet.subset fun v hv => ?_
  simpa only [Finset.mem_coe, Finsupp.mem_support_iff, hD v, Set.mem_setOf_eq] using hv

theorem degree_divisorOfFiniteSupport [HasPrincipalDivisors K F] (f : F)
    (hf : {v : Place K F | v.ord f ≠ 0}.Finite) :
    Divisor.degree (divisorOfFiniteSupport f hf) = 0 := by
  rcases eq_or_ne f 0 with rfl | h0
  · have hz : divisorOfFiniteSupport (0 : F) hf = 0 := by ext v; simp
    rw [hz, map_zero]
  obtain ⟨D, hD, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) f h0
  rw [← divisorOfFiniteSupport_unique f hf D hD]
  exact hdeg

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
