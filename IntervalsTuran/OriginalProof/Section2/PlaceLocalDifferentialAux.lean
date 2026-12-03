/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete source, statements and exact adaptations are retained in
external-audit/adapter-v0.20/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceRamificationSum
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! # Local valuation-ring and residue helpers for native differentials

These helpers preserve the original valuation subring and its scalar maps.
The integral-closure residue dictionary is reused from PlaceRamificationSum.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open IsDedekindDomain WithZero IsLocalRing
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.LocalDifferential

theorem polyMem {K : Type*} [Field K] (u : Place K (RatFunc K))
    (hX : (RatFunc.X : RatFunc K) ∈ u.toValuationSubring) (p : Polynomial K) :
    algebraMap (Polynomial K) (RatFunc K) p ∈ u.toValuationSubring := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem ?_ n)
    · rw [← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]
      exact u.algebraMap_mem' a
    · rw [RatFunc.algebraMap_X]
      exact hX

theorem isLocalization_valuationSubring {K Φ : Type*} [Field K] [Field Φ] [Algebra K Φ]
    (w : Place K Φ) {R : Type*} [CommRing R] [IsDedekindDomain R] [Algebra R Φ]
    [IsFractionRing R Φ] (P : HeightOneSpectrum R) [Algebra R w.toValuationSubring]
    (halg : ∀ r : R, (algebraMap R w.toValuationSubring r : Φ) = algebraMap R Φ r)
    (heq : w.toValuationSubring = HeightOneSpectrum.valuationSubringAtPrime Φ P)
    (hmem : ∀ {r : R}, r ≠ 0 → (r ∈ P.asIdeal ↔ 0 < w.ord (algebraMap R Φ r))) :
    IsLocalization P.asIdeal.primeCompl w.toValuationSubring := by
  refine (isLocalization_iff P.asIdeal.primeCompl w.toValuationSubring).mpr ⟨?_, ?_, ?_⟩
  ·
    rintro ⟨s, hs⟩
    have hs0 : s ≠ 0 := fun h => hs (h ▸ P.asIdeal.zero_mem)
    have hsΦ : algebraMap R Φ s ≠ 0 := fun h =>
      hs0 (IsFractionRing.injective R Φ (by rw [h, map_zero]))
    have hordle : ¬ 0 < w.ord (algebraMap R Φ s) := fun h => hs ((hmem hs0).mpr h)
    have hmem' : algebraMap R Φ s ∈ w.toValuationSubring :=
      halg s ▸ (algebraMap R w.toValuationSubring s).2
    have hordge : 0 ≤ w.ord (algebraMap R Φ s) := w.ord_nonneg_of_mem hmem'
    have hord0 : w.ord (algebraMap R Φ s) = 0 := by omega
    have hinv : (algebraMap R Φ s)⁻¹ ∈ w.toValuationSubring :=
      w.mem_of_ord_nonneg (inv_ne_zero hsΦ) (by rw [w.ord_inv, hord0]; omega)
    refine isUnit_iff_exists_inv.mpr ⟨⟨(algebraMap R Φ s)⁻¹, hinv⟩, ?_⟩
    apply Subtype.ext
    show (algebraMap R w.toValuationSubring s : Φ) * (algebraMap R Φ s)⁻¹ = 1
    rw [halg, mul_inv_cancel₀ hsΦ]
  ·
    intro z
    have hz : (z : Φ) ∈ HeightOneSpectrum.valuationSubringAtPrime Φ P := heq ▸ z.2
    obtain ⟨⟨a, s⟩, hfrac⟩ := IsLocalization.surj
      (S := HeightOneSpectrum.valuationSubringAtPrime Φ P) P.asIdeal.primeCompl ⟨(z : Φ), hz⟩
    have hWcoe : ∀ r : R,
        (algebraMap R (HeightOneSpectrum.valuationSubringAtPrime Φ P) r : Φ)
          = algebraMap R Φ r := fun r => by
      rw [IsScalarTower.algebraMap_apply R (HeightOneSpectrum.valuationSubringAtPrime Φ P) Φ]
      rfl
    have hfrac' := congrArg
      (Subtype.val : (HeightOneSpectrum.valuationSubringAtPrime Φ P) → Φ) hfrac
    refine ⟨⟨a, s⟩, ?_⟩
    apply Subtype.ext
    show (z : Φ) * (algebraMap R w.toValuationSubring (s : R) : Φ)
      = (algebraMap R w.toValuationSubring a : Φ)
    rw [halg, halg, ← hWcoe (s : R), ← hWcoe a]
    exact hfrac'
  ·
    intro a b h
    have hΦ : algebraMap R Φ a = algebraMap R Φ b := by
      rw [← halg a, ← halg b]
      exact congrArg (Subtype.val : w.toValuationSubring → Φ) h
    exact ⟨1, by rw [IsFractionRing.injective R Φ hΦ]⟩

theorem isAlgebraic_residue {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsLocalRing R] [IsLocalRing S] [IsLocalHom (algebraMap R S)] [Nontrivial R]
    {x : S} (hx : ∃ p : Polynomial R, p.Monic ∧ Polynomial.eval₂ (algebraMap R S) x p = 0) :
    IsAlgebraic (IsLocalRing.ResidueField R) (IsLocalRing.residue S x) := by
  obtain ⟨p, hpm, hpe⟩ := hx
  refine ⟨p.map (IsLocalRing.residue R), (hpm.map _).ne_zero, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  have hcomp : (algebraMap (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S)).comp (IsLocalRing.residue R)
      = (IsLocalRing.residue S).comp (algebraMap R S) :=
    RingHom.ext fun r => IsLocalRing.ResidueField.algebraMap_residue r
  rw [hcomp, ← Polynomial.hom_eval₂, hpe, map_zero]

theorem isAlgebraic_residueField_of_X_mem {K : Type*} [Field K] (u : Place K (RatFunc K))
    [Algebra (Polynomial K) u.toValuationSubring]
    (halg : ∀ p : Polynomial K, (algebraMap (Polynomial K) u.toValuationSubring p : RatFunc K)
      = algebraMap (Polynomial K) (RatFunc K) p)
    (S : Submonoid (Polynomial K)) [IsLocalization S u.toValuationSubring]
    (hX : algebraMap (Polynomial K) u.toValuationSubring Polynomial.X
      ∈ IsLocalRing.maximalIdeal u.toValuationSubring) :
    Algebra.IsAlgebraic K (IsLocalRing.ResidueField u.toValuationSubring) := by

  have hC : ∀ c : K, algebraMap (Polynomial K) u.toValuationSubring (Polynomial.C c)
      = algebraMap K u.toValuationSubring c := by
    intro c
    apply Subtype.ext
    rw [halg, Place.coe_algebraMap, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply K (Polynomial K) (RatFunc K)]

  have hres : ∀ p : Polynomial K,
      IsLocalRing.residue u.toValuationSubring (algebraMap (Polynomial K) u.toValuationSubring p)
        = algebraMap K (IsLocalRing.ResidueField u.toValuationSubring) (p.coeff 0) := by
    intro p
    rw [IsScalarTower.algebraMap_apply K u.toValuationSubring
        (IsLocalRing.ResidueField u.toValuationSubring),
      IsLocalRing.ResidueField.algebraMap_eq, ← hC, ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, ← map_sub]
    have hp : p - Polynomial.C (p.coeff 0) = Polynomial.X * p.divX := by
      rw [sub_eq_iff_eq_add, Polynomial.X_mul_divX_add]
    rw [hp, map_mul]
    exact Ideal.mul_mem_right _ _ hX
  constructor
  intro y
  obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective y
  obtain ⟨⟨a, s⟩, h⟩ := IsLocalization.surj S z
  have hsu : IsUnit (algebraMap (Polynomial K) u.toValuationSubring (s : Polynomial K)) :=
    IsLocalization.map_units u.toValuationSubring s
  have hs0 : algebraMap K (IsLocalRing.ResidueField u.toValuationSubring)
      ((s : Polynomial K).coeff 0) ≠ 0 := by
    rw [← hres]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).mpr hsu
  have hz : IsLocalRing.residue u.toValuationSubring z
      = algebraMap K (IsLocalRing.ResidueField u.toValuationSubring)
          (a.coeff 0 / (s : Polynomial K).coeff 0) := by
    have h' := congrArg (IsLocalRing.residue u.toValuationSubring) h
    rw [map_mul, hres, hres] at h'
    rw [map_div₀, eq_div_iff hs0, h']
  rw [hz]
  exact isAlgebraic_algebraMap _

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.LocalDifferential
