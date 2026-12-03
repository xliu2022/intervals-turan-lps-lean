/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete source and exact adaptations are retained in external-audit/adapter-v0.21/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDivisors
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDifferentialCoordinates

/-! # Original canonical divisors and the finite-support interface

A canonical divisor here records the original local order of a nonzero native
differential. Its existence asserts global finite support, without a numerical
degree or regular-differential dimension assertion.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open KaehlerDifferential

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

class HasCanonicalDivisor : Prop where
  exists_divisor : ∀ ω : Ω[F⁄K], ω ≠ 0 → ∃ D : Divisor K F,
    ∀ v : Place K F, D v = v.ordDifferential ω

def canonicalDivisorOf [HasCanonicalDivisor (K := K) (F := F)]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) : Divisor K F :=
  (HasCanonicalDivisor.exists_divisor ω hω).choose

theorem canonicalDivisorOf_apply [HasCanonicalDivisor (K := K) (F := F)]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) (v : Place K F) :
    canonicalDivisorOf hω v = v.ordDifferential ω :=
  (HasCanonicalDivisor.exists_divisor ω hω).choose_spec v

def differentialDivisorOfFiniteSupport (ω : Ω[F⁄K])
    (hω : {v : Place K F | v.ordDifferential ω ≠ 0}.Finite) : Divisor K F :=
  ⟨hω.toFinset, fun v => v.ordDifferential ω,
    fun v => by simp [Set.Finite.mem_toFinset]⟩

@[simp]
theorem differentialDivisorOfFiniteSupport_apply (ω : Ω[F⁄K])
    (hω : {v : Place K F | v.ordDifferential ω ≠ 0}.Finite) (v : Place K F) :
    differentialDivisorOfFiniteSupport ω hω v = v.ordDifferential ω := rfl

theorem hasCanonicalDivisor_iff_finite_support :
    HasCanonicalDivisor (K := K) (F := F) ↔
      ∀ ω : Ω[F⁄K], ω ≠ 0 → {v : Place K F | v.ordDifferential ω ≠ 0}.Finite := by
  classical
  constructor
  · intro h ω hω
    obtain ⟨D, hD⟩ := h.exists_divisor ω hω
    refine D.support.finite_toSet.subset fun v hv => ?_
    simpa only [Finset.mem_coe, Finsupp.mem_support_iff, hD v, Set.mem_setOf_eq] using hv
  · intro h
    exact ⟨fun ω hω => ⟨differentialDivisorOfFiniteSupport ω (h ω hω), fun _ => rfl⟩⟩

theorem canonicalDivisorOf_unique [HasCanonicalDivisor (K := K) (F := F)]
    {ω : Ω[F⁄K]} (hω : ω ≠ 0) (D : Divisor K F)
    (hD : ∀ v : Place K F, D v = v.ordDifferential ω) : D = canonicalDivisorOf hω := by
  ext v
  rw [hD, canonicalDivisorOf_apply]

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
