/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.TateModuleCharpolyFromKernelCounts
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

open Polynomial Filter
open IntervalsTuran.OriginalProof.Section2.TateModuleCharpolyFromKernelCounts.Source

namespace IntervalsTuran.OriginalProof.Section2.PadicResultantDivisibility

/-- Exponential decay detects the order of a zero from a one-sided bound. -/
theorem exponent_le_of_eventual_pow_bound {u cP cQ : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) (hcQ : 0 < cQ) {a b M₀ : ℕ}
    (h : ∀ M ≥ M₀, (u ^ M) ^ b * cQ ≤ (u ^ M) ^ a * cP) : a ≤ b := by
  by_contra hab
  have hba : b < a := Nat.lt_of_not_ge hab
  obtain ⟨k, hak⟩ := Nat.exists_eq_add_of_le hba.le
  have hk : k ≠ 0 := by omega
  have hlim : Tendsto (fun M : ℕ => (u ^ k) ^ M * cP) atTop (nhds (0 * cP)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (pow_nonneg hu0.le _)
      (pow_lt_one₀ hu0.le hu1 hk)).mul_const cP
  have hle : ∀ᶠ M : ℕ in atTop, cQ ≤ (u ^ k) ^ M * cP := by
    refine eventually_atTop.2 ⟨M₀, fun M hM => ?_⟩
    have hh := h M hM
    rw [hak, pow_add, mul_assoc] at hh
    have hpos : 0 < (u ^ M) ^ b := pow_pos (pow_pos hu0 M) b
    have hh' := (mul_le_mul_iff_right₀ hpos).mp hh
    simpa only [← pow_mul, Nat.mul_comm M k] using hh'
  have hzero : cQ ≤ 0 := by
    simpa using le_of_tendsto_of_tendsto tendsto_const_nhds hlim hle
  exact (not_le_of_gt hcQ) hzero

variable {p : ℕ} [Fact p.Prime]

theorem multiplicity_le_of_norm_resultant_bound
    (P Q : ℤ_[p][X]) (hP : P.Monic) (hQ : Q.Monic)
    (h : ∀ G : ℤ[X], G.Monic →
      ‖resultant (G.map (Int.castRingHom ℤ_[p])) Q‖ ≤
        ‖resultant (G.map (Int.castRingHom ℤ_[p])) P‖)
    (π : ℤ_[p][X]) (hπ : π.Monic) (hπp : Prime π) (hm : 0 < π.natDegree) :
    multiplicity π P ≤ multiplicity π Q := by
  have hdeg : (0 : WithBot ℕ) < degree π := by
    rw [degree_eq_natDegree hπ.ne_zero]
    exact_mod_cast hm
  have hfP : FiniteMultiplicity π P :=
    finiteMultiplicity_of_degree_pos_of_monic hdeg hπ hP.ne_zero
  have hfQ : FiniteMultiplicity π Q :=
    finiteMultiplicity_of_degree_pos_of_monic hdeg hπ hQ.ne_zero
  obtain ⟨P₁, hP₁, hnP⟩ := hfP.exists_eq_pow_mul_and_not_dvd
  obtain ⟨Q₁, hQ₁, hnQ⟩ := hfQ.exists_eq_pow_mul_and_not_dvd
  have hrP := P2mResNorm.resultant_ne_zero_of_not_dvd π hπ hπp P₁ hnP
  have hrQ := P2mResNorm.resultant_ne_zero_of_not_dvd π hπ hπp Q₁ hnQ
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := lt_trans zero_lt_one hp1
  set u : ℝ := (p : ℝ) ^ (-(π.natDegree : ℤ)) with hu
  have hu0 : 0 < u := zpow_pos hp0 _
  have hu1 : u < 1 := by
    rw [hu]
    apply zpow_lt_one_of_neg₀ hp1
    simpa using hm
  let M₀ := (resultant π P₁).valuation + (resultant π Q₁).valuation + 1
  apply exponent_le_of_eventual_pow_bound (M₀ := M₀) hu0 hu1 (norm_pos_iff.mpr hrQ)
  intro M hM
  have hMP : (resultant π P₁).valuation < M := by dsimp [M₀] at hM; omega
  have hMQ : (resultant π Q₁).valuation < M := by dsimp [M₀] at hM; omega
  have hHmon : (π + C ((p : ℤ_[p]) ^ M)).Monic := hπ.add_of_left (by
    refine lt_of_le_of_lt degree_C_le ?_
    rw [degree_eq_natDegree hπ.ne_zero]
    exact_mod_cast hm)
  obtain ⟨G, hGmon, hGdeg, hGcong⟩ :=
    P2mResNorm.exists_int_lift (π + C ((p : ℤ_[p]) ^ M)) hHmon (M * π.natDegree + 1)
  rw [natDegree_add_C] at hGdeg
  have hGmdeg : (G.map (Int.castRingHom ℤ_[p])).natDegree = π.natDegree := by
    rw [hGmon.natDegree_map, hGdeg]
  have eP := P2mResNorm.norm_resultant_perturb π hπ hm P₁
    (multiplicity π P) hrP M hMP _ hGmdeg hGcong
  have eQ := P2mResNorm.norm_resultant_perturb π hπ hm Q₁
    (multiplicity π Q) hrQ M hMQ _ hGmdeg hGcong
  rw [← eP, ← eQ, ← hP₁, ← hQ₁]
  exact h G hGmon

theorem dvd_of_forall_multiplicity_le :
    ∀ (n : ℕ) (P Q : ℤ_[p][X]), P.natDegree = n → P.Monic → Q.Monic →
      (∀ π : ℤ_[p][X], π.Monic → Prime π → 0 < π.natDegree →
        multiplicity π P ≤ multiplicity π Q) → P ∣ Q := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro P Q hn hP hQ hmult
    by_cases h0 : P.natDegree = 0
    · rw [hP.natDegree_eq_zero.mp h0]
      exact one_dvd Q
    obtain ⟨π, hπ, hπp, hπd, hπP⟩ :=
      P2mResNorm.exists_monic_prime_dvd P hP (Nat.pos_of_ne_zero h0)
    have hfP : FiniteMultiplicity π P :=
      finiteMultiplicity_of_degree_pos_of_monic
        (by rw [degree_eq_natDegree hπ.ne_zero]; exact_mod_cast hπd) hπ hP.ne_zero
    have hposP : 0 < multiplicity π P := multiplicity_pos_of_dvd hπP hfP
    have hπQ : π ∣ Q :=
      dvd_of_multiplicity_pos (lt_of_lt_of_le hposP (hmult π hπ hπp hπd))
    obtain ⟨P', hP'⟩ := hπP
    obtain ⟨Q', hQ'⟩ := hπQ
    have hP'm : P'.Monic := hπ.of_mul_monic_left (hP' ▸ hP)
    have hQ'm : Q'.Monic := hπ.of_mul_monic_left (hQ' ▸ hQ)
    have hdegP' : P'.natDegree < n := by
      have hh := hπ.natDegree_mul hP'm
      rw [← hP', hn] at hh
      omega
    have hdiv : P' ∣ Q' := by
      refine IH _ hdegP' P' Q' rfl hP'm hQ'm ?_
      intro ρ hρ hρp hρd
      have hdegρ : (0 : WithBot ℕ) < degree ρ := by
        rw [degree_eq_natDegree hρ.ne_zero]
        exact_mod_cast hρd
      have hfP' : FiniteMultiplicity ρ (π * P') :=
        finiteMultiplicity_of_degree_pos_of_monic hdegρ hρ (hP' ▸ hP.ne_zero)
      have hfQ' : FiniteMultiplicity ρ (π * Q') :=
        finiteMultiplicity_of_degree_pos_of_monic hdegρ hρ (hQ' ▸ hQ.ne_zero)
      have hh := hmult ρ hρ hρp hρd
      rw [hP', hQ', multiplicity_mul hρp hfP', multiplicity_mul hρp hfQ'] at hh
      omega
    rw [hP', hQ']
    exact mul_dvd_mul_left π hdiv

/-- Monic integer tests and one-sided resultant norm bounds detect divisibility
over the p-adic integers. No equality of degrees is required. -/
theorem dvd_of_forall_norm_resultant_le (P Q : ℤ_[p][X]) (hP : P.Monic) (hQ : Q.Monic)
    (h : ∀ G : ℤ[X], G.Monic →
      ‖resultant (G.map (Int.castRingHom ℤ_[p])) Q‖ ≤
        ‖resultant (G.map (Int.castRingHom ℤ_[p])) P‖) : P ∣ Q :=
  dvd_of_forall_multiplicity_le P.natDegree P Q rfl hP hQ
    (fun π hπ hπp hm => multiplicity_le_of_norm_resultant_bound P Q hP hQ h π hπ hπp hm)

end IntervalsTuran.OriginalProof.Section2.PadicResultantDivisibility

#print axioms IntervalsTuran.OriginalProof.Section2.PadicResultantDivisibility.exponent_le_of_eventual_pow_bound
#print axioms IntervalsTuran.OriginalProof.Section2.PadicResultantDivisibility.dvd_of_forall_norm_resultant_le
