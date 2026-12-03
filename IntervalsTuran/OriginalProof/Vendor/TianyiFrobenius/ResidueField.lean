/-
Copyright 2026 Anthropic, PBC. See NOTICE and ATTRIBUTION.md for upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under the Apache License, Version 2.0; see LICENSE.

Source: TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a.
This is an explicit split port to the LPS toolchain, not an original-pin build.
See provenance.json for source ranges, hashes, and exact port changes.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.TianyiFrobenius.Frobenius
public import Mathlib.Algebra.Polynomial.Lifts
public import Mathlib.Tactic.Push

@[expose] public section

namespace P2MW.S_ValuationSubring_exists_root_mem_of_monic

set_option autoImplicit false

theorem solution {K : Type*} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) (f : Polynomial A) (hf : f.Monic) (hd : f.natDegree ≠ 0) :
    ∃ x : A, Polynomial.aeval (x : K) f = 0 := by
  have hdeg : (f.map (algebraMap A K)).degree ≠ 0 := by
    rw [hf.degree_map]
    intro h
    exact hd (Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h.le)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (f.map (algebraMap A K)) hdeg
  have hint : IsIntegral A x := by
    refine ⟨f, hf, ?_⟩
    rwa [Polynomial.IsRoot, Polynomial.eval_map] at hx
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨y, ?_⟩
  have hyx : (y : K) = x := hy
  rw [Polynomial.aeval_def, hyx]
  rwa [Polynomial.IsRoot, Polynomial.eval_map] at hx

end P2MW.S_ValuationSubring_exists_root_mem_of_monic

theorem ValuationSubring.exists_root_mem_of_monic
    {K : Type*} [Field K] [IsAlgClosed K]
    (A : ValuationSubring K) (f : Polynomial A) (hf : f.Monic) (hd : f.natDegree ≠ 0) :
    ∃ x : A, Polynomial.aeval (x : K) f = 0 := by
  exact P2MW.S_ValuationSubring_exists_root_mem_of_monic.solution A f hf hd

namespace P2MW.S_ValuationSubring_isAlgClosed_residueField

set_option autoImplicit false

open IsLocalRing

theorem solution {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by
  apply IsAlgClosed.of_exists_root
  intro p hmonic hirr
  have hlift : p ∈ Polynomial.lifts (residue A) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    exact fun n => residue_surjective _
  obtain ⟨f, hmap, hdeg, hf⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift hmonic
  have hd : f.natDegree ≠ 0 := by
    rw [Polynomial.natDegree_eq_of_degree_eq hdeg]
    exact hirr.natDegree_pos.ne'
  obtain ⟨x, hx⟩ := ValuationSubring.exists_root_mem_of_monic A f hf hd
  refine ⟨residue A x, ?_⟩
  have hx0 : f.eval x = 0 := by
    have h1 : (algebraMap A K) (f.eval x) = 0 := by
      rw [← hx, Polynomial.aeval_def]
      exact (Polynomial.eval₂_at_apply (algebraMap A K) x).symm
    exact Subtype.coe_injective (by simpa using h1)
  rw [← hmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, hx0, map_zero]

end P2MW.S_ValuationSubring_isAlgClosed_residueField

theorem ValuationSubring.isAlgClosed_residueField
    {K : Type*} [Field K] [IsAlgClosed K] (A : ValuationSubring K) :
    IsAlgClosed (IsLocalRing.ResidueField A) := by
  exact P2MW.S_ValuationSubring_isAlgClosed_residueField.solution A

namespace P2MW.S_ValuationSubring_charP_residueField_of_liesOverPrime

open IsLocalRing

theorem solution
    (ℓ : ℕ) [Fact ℓ.Prime] (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime ℓ) : CharP (ResidueField ↥A) ℓ := by
  have hp : (ℓ : ℕ).Prime := Fact.out
  have hval : A.valuation (ℓ : AlgebraicClosure ℚ) < 1 := lt_of_le_of_ne hA.1 (fun h => hA.2 h.ge)
  have hcast : ((ℓ : ↥A) : AlgebraicClosure ℚ) = (ℓ : AlgebraicClosure ℚ) := by push_cast; ring
  have hnu : ¬ IsUnit (ℓ : ↥A) := by
    intro hu
    have := A.valuation_unit hu.unit
    rw [IsUnit.unit_spec, hcast] at this
    exact absurd this.ge hA.2
  have hmem : (ℓ : ↥A) ∈ maximalIdeal ↥A := (mem_maximalIdeal _).mpr hnu
  have hzero : (ℓ : ResidueField ↥A) = 0 := by
    rw [← map_natCast (residue ↥A)]; exact (residue_eq_zero_iff _).mpr hmem
  have hrc : ringChar (ResidueField ↥A) ∣ ℓ := (ringChar.spec _ ℓ).mp hzero
  have hrcℓ : ringChar (ResidueField ↥A) = ℓ :=
    (hp.eq_one_or_self_of_dvd _ hrc).resolve_left (CharP.ringChar_ne_one (R := ResidueField ↥A))
  exact hrcℓ ▸ ringChar.charP (ResidueField ↥A)

end P2MW.S_ValuationSubring_charP_residueField_of_liesOverPrime

theorem ValuationSubring.charP_residueField_of_liesOverPrime
    (ℓ : ℕ) [Fact ℓ.Prime] (A : ValuationSubring (AlgebraicClosure ℚ))
    (hA : A.LiesOverPrime ℓ) : CharP (IsLocalRing.ResidueField A) ℓ := by
  exact P2MW.S_ValuationSubring_charP_residueField_of_liesOverPrime.solution ℓ A hA
