/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.

The ramification and restriction-injectivity proofs are adapted from
TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a; exact sources retained in
verification/resume-work/hecke/upstream/. The norm proof uses the norm's
multiplicativity and injectivity of Frobenius directly.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFrobeniusDegree

/-! # Exact place ramification and the norm of Frobenius

Both place assertions concern the native restriction along the given field
homomorphism. The norm is the actual determinant norm for that scalar
structure, proved from its p-th power and the exact field degree.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

theorem valuationSubring_pow_mem_iff {F : Type*} [Field F]
    (A : ValuationSubring F) {n : ℕ} (hn : n ≠ 0) (x : F) :
    x ^ n ∈ A ↔ x ∈ A := by
  refine ⟨fun hxn => ?_, fun hx => pow_mem hx n⟩
  rcases A.mem_or_inv_mem x with hx | hxi
  · exact hx
  · rcases eq_or_ne x 0 with rfl | hx0
    · exact zero_mem A
    · have hkey : x = x ^ n * (x⁻¹) ^ (n - 1) := by
        rw [inv_pow, eq_comm, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hx0), ← pow_succ']
        congr 1
        omega
      rw [hkey]
      exact mul_mem hxn (pow_mem hxi _)

theorem algebraMap_norm_eq_pow_of_power_mem
    {E F : Type*} [Field E] [Field F] [Algebra E F]
    (p : ℕ) [Fact p.Prime] [CharP E p]
    (hdeg : Module.finrank E F = p)
    (hpow : ∀ x : F, ∃ y : E, algebraMap E F y = x ^ p) (f : F) :
    algebraMap E F (Algebra.norm E f) = f ^ p := by
  obtain ⟨y, hy⟩ := hpow f
  have heq : (Algebra.norm E f) ^ p = y ^ p := by
    rw [← map_pow, ← hy, Algebra.norm_algebraMap, hdeg]
  have hn : Algebra.norm E f = y := frobenius_inj E p heq
  rw [hn, hy]

theorem map_norm_along_eq_pow_of_power_mem
    {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] (φ : F →ₐ[K] F')
    (p : ℕ) [Fact p.Prime] [CharP F p]
    (hdeg : finrankAlong K φ = p)
    (hpow : ∀ x : F', ∃ y : F, φ y = x ^ p) (f : F') :
    φ (@Algebra.norm F F' _ _ (algebraAlong φ) f) = f ^ p := by
  let := algebraAlong φ
  exact algebraMap_norm_eq_pow_of_power_mem p hdeg hpow f

namespace IsFrobeniusEndo

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {φ : F →ₐ[K] F} {p : ℕ}

theorem ramificationIndexAlong_eq (h : IsFrobeniusEndo p φ) (hp : p ≠ 0)
    (w : Place K F) : Place.ramificationIndexAlong φ w = p := by
  let := algebraAlong φ
  show w.ramificationIndex F = p
  have hord : ∀ (f : F) (n : ℕ), w.ord (f ^ n) = n * w.ord f := fun f n => by
    have ho := w.ord_zpow f (n : ℤ)
    rwa [zpow_natCast] at ho
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible w.toValuationSubring
  have hπF : (π : F) ≠ 0 := by
    simpa [ne_eq, ZeroMemClass.coe_eq_zero] using hπ.ne_zero
  obtain ⟨y, hy⟩ := h.pow_mem_range (π : F)
  have hy0 : y ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hy
    exact pow_ne_zero p hπF hy.symm
  have hyord : w.ord (algebraMap F F y) = (p : ℤ) := by
    show w.ord (φ y) = (p : ℤ)
    rw [hy, hord, w.ord_coe_irreducible hπ, mul_one]
  have hpmem : p ∈ {n : ℕ | 0 < n ∧ ∃ f : F, f ≠ 0 ∧ w.ord (algebraMap F F f) = n} :=
    ⟨Nat.pos_of_ne_zero hp, y, hy0, hyord⟩
  have hlb : ∀ n ∈ {n : ℕ | 0 < n ∧ ∃ f : F, f ≠ 0 ∧
      w.ord (algebraMap F F f) = n}, p ≤ n := by
    rintro n ⟨hn, f, hf, hford⟩
    obtain ⟨x, hx⟩ := h.mem_range_pow f
    have hford' : (n : ℤ) = p * w.ord x := by
      rw [← hford]
      show w.ord (φ f) = p * w.ord x
      rw [hx, hord]
    have hxpos : 1 ≤ w.ord x := by
      by_cases hx1 : 1 ≤ w.ord x
      · exact hx1
      · exfalso
        have hle : (p : ℤ) * w.ord x ≤ 0 :=
          mul_nonpos_iff.mpr (Or.inl ⟨by positivity, by omega⟩)
        omega
    have : (p : ℤ) ≤ (n : ℤ) := by
      rw [hford']
      exact le_mul_of_one_le_right (by positivity) hxpos
    exact_mod_cast this
  exact le_antisymm (Nat.sInf_le hpmem)
    (hlb _ (Nat.sInf_mem (Set.nonempty_of_mem hpmem)))

theorem restrictAlong_injective (h : IsFrobeniusEndo p φ) (hp : p ≠ 0)
    (hφ : φ.toRingHom.IsIntegral) :
    Function.Injective (Place.restrictAlong φ hφ) := by
  intro w₁ w₂ hw
  refine Place.ext (SetLike.ext fun x => ?_)
  obtain ⟨y, hy⟩ := h.pow_mem_range x
  have key : ∀ w : Place K F,
      x ∈ w.toValuationSubring ↔ y ∈ (w.restrictAlong φ hφ).toValuationSubring := by
    intro w
    let := algebraAlong φ
    have := isScalarTower_along φ
    have := isIntegral_along φ hφ
    rw [show Place.restrictAlong φ hφ w = w.restrict F from rfl,
      Place.restrict_toValuationSubring, ValuationSubring.mem_comap]
    show x ∈ w.toValuationSubring ↔ φ y ∈ w.toValuationSubring
    rw [hy]
    exact (valuationSubring_pow_mem_iff w.toValuationSubring hp x).symm
  rw [key w₁, key w₂, hw]

theorem map_norm [Fact p.Prime] [CharP F p]
    (h : IsFrobeniusEndo p φ) (hdeg : finrankAlong K φ = p) (f : F) :
    φ (@Algebra.norm F F _ _ (algebraAlong φ) f) = f ^ p :=
  map_norm_along_eq_pow_of_power_mem φ p hdeg h.pow_mem_range f

end IsFrobeniusEndo

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
