/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The power-series division argument is adapted from
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_WLight_exists_qExpansion_coeff_mem_of_mdifferentiable_levelFraction
(originally Anthropic, PBC). Exact source is retained in verification/resume-work/abel.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeQuotientPoleBounds
public import IntervalsTuran.OriginalProof.Section2.FrickeCyclotomicIntegrality
public import Mathlib.RingTheory.PowerSeries.Order

/-! # Fourier coefficients of actual Fricke quotients

Finite leading Fourier order permits division over any intermediate field K.
Together with the actual Fricke cusp pole bound, this proves that every
holomorphic quotient in the K-Fricke field has coefficients in K after
multiplication by a power of the discriminant. No K-valued monic relation
is required as an input.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Complex Real UpperHalfPlane Function Filter Polynomial Real.Polynomial ModularForm
open scoped Topology Manifold MatrixGroups ModularForm

namespace IntervalsTuran.OriginalProof.Section2.FrickeQuotientFourier

open ModularPoleCoefficientRing FrickeCyclotomicQExpansion FrickeCyclotomicIntegrality

theorem powerSeries_coeff_mem_of_mul_eq {K : Type*} [Field K] (k : Subfield K)
    {g h f : PowerSeries K} (heq : g * h = f) (hg0 : PowerSeries.constantCoeff g ≠ 0)
    (hg : ∀ n, PowerSeries.coeff n g ∈ k) (hf : ∀ n, PowerSeries.coeff n f ∈ k) :
    ∀ n, PowerSeries.coeff n h ∈ k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  have hcm := PowerSeries.coeff_mul n g h
  rw [heq] at hcm
  have h0n : (0, n) ∈ Finset.HasAntidiagonal.antidiagonal n := Finset.HasAntidiagonal.mem_antidiagonal.mpr (zero_add n)
  rw [← Finset.add_sum_erase _ _ h0n] at hcm
  have hg0' : PowerSeries.coeff 0 g ≠ 0 := by
    rwa [PowerSeries.coeff_zero_eq_constantCoeff_apply]
  have hrest : (∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
      PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 h) ∈ k := by
    refine sum_mem fun p hp ↦ mul_mem (hg p.1) (ih p.2 ?_)
    obtain ⟨hpne, hpmem⟩ := Finset.mem_erase.mp hp
    have hpsum : p.1 + p.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hpmem
    rcases p with ⟨p1, p2⟩
    simp only [Prod.mk.injEq, not_and, ne_eq] at hpne
    dsimp only at hpsum
    omega
  have hn : PowerSeries.coeff n h = (PowerSeries.coeff 0 g)⁻¹ *
      (PowerSeries.coeff n f - ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal n).erase (0, n),
        PowerSeries.coeff p.1 g * PowerSeries.coeff p.2 h) := by
    rw [eq_inv_mul_iff_mul_eq₀ hg0', eq_sub_iff_add_eq]
    exact hcm.symm
  rw [hn]
  exact mul_mem (inv_mem (hg 0)) (sub_mem (hf n) hrest)

theorem powerSeries_coeff_mem_of_mul_eq' {K : Type*} [Field K] (k : Subfield K)
    {g h f : PowerSeries K} (heq : g * h = f) (hg0 : g ≠ 0)
    (hg : ∀ n, PowerSeries.coeff n g ∈ k) (hf : ∀ n, PowerSeries.coeff n f ∈ k) :
    ∀ n, PowerSeries.coeff n h ∈ k := by
  set r := (PowerSeries.order g).toNat with hr_def
  obtain ⟨g', hg'⟩ : (PowerSeries.X : PowerSeries K) ^ r ∣ g := PowerSeries.X_pow_dvd_iff.mpr
    (fun m hm ↦ PowerSeries.coeff_of_lt_order_toNat (φ := g) m hm)
  have hg'_coeff : ∀ n, PowerSeries.coeff n g' ∈ k := fun n ↦ by
    have h1 := hg (n + r)
    rwa [hg', PowerSeries.coeff_X_pow_mul g' r n] at h1
  have hg'_cc : PowerSeries.constantCoeff g' ≠ 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    intro habs
    refine (PowerSeries.coeff_order hg0) ?_
    show PowerSeries.coeff r g = 0
    rw [hg', PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self, habs]
  obtain ⟨f', hf'⟩ : PowerSeries.X ^ r ∣ f := ⟨g' * h, by rw [← heq, hg', mul_assoc]⟩
  have hf'_coeff : ∀ n, PowerSeries.coeff n f' ∈ k := fun n ↦ by
    have h1 := hf (n + r); rwa [hf', PowerSeries.coeff_X_pow_mul f' r n] at h1
  have heq' : g' * h = f' := by
    have hX : (PowerSeries.X : PowerSeries K) ^ r ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    have h2 := hf' ▸ hg' ▸ heq
    rw [mul_assoc] at h2
    exact mul_left_cancel₀ hX h2
  exact powerSeries_coeff_mem_of_mul_eq k heq' hg'_cc hg'_coeff hf'_coeff

variable {N : ℕ}

/-- The actual K-Fricke algebra embeds into the actual complex Fricke algebra. -/
theorem ringK_le_ring (K : IntermediateField ℚ ℂ) {f : ℍ → ℂ}
    (hf : f ∈ ringK K N) : f ∈ LevelNFunctionRing.ring N := by
  induction hf using Algebra.adjoin_induction with
  | mem f hf => exact Algebra.subset_adjoin hf
  | algebraMap c => exact Subalgebra.algebraMap_mem (LevelNFunctionRing.ring N) (c : ℂ)
  | add f g _ _ hf hg => exact Subalgebra.add_mem _ hf hg
  | mul f g _ _ hf hg => exact Subalgebra.mul_mem _ hf hg

lemma KPole.pow {K : IntermediateField ℚ ℂ} [NeZero N] {g : ℍ → ℂ}
    (hg : KPole K N g) (e : ℕ) : KPole K N (g ^ e) := by
  induction e with
  | zero =>
    have h1 : (g ^ 0 : ℍ → ℂ) = algebraMap ↥K (ℍ → ℂ) 1 := by
      funext τ; simp
    rw [h1]
    exact kPole_algebraMap 1
  | succ k ih =>
    rw [pow_succ]
    exact ih.mul hg

lemma KPole.finsetSum {K : IntermediateField ℚ ℂ} [NeZero N] {ι : Type*}
    (s : Finset ι) {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, KPole K N (f i)) :
    KPole K N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have h0 : (0 : ℍ → ℂ) = algebraMap ↥K (ℍ → ℂ) 0 := by funext τ; simp
    rw [h0]
    exact kPole_algebraMap 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma KPole.finsetProd {K : IntermediateField ℚ ℂ} [NeZero N] {ι : Type*}
    (s : Finset ι) {f : ι → ℍ → ℂ} (hf : ∀ i ∈ s, KPole K N (f i)) :
    KPole K N (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    have h1 : (1 : ℍ → ℂ) = algebraMap ↥K (ℍ → ℂ) 1 := by funext τ; simp
    rw [h1]
    exact kPole_algebraMap 1
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

lemma kPole_polyEval {K : IntermediateField ℚ ℂ} [NeZero N] {g : ℍ → ℂ}
    (hg : KPole K N g) {P : Polynomial ℂ} (hP : ∀ n, P.coeff n ∈ K) :
    KPole K N (fun τ => P.eval (g τ)) := by
  classical
  have hfun : (fun τ => P.eval (g τ)) =
      ∑ e ∈ P.support, (fun τ => P.coeff e * g τ ^ e) := by
    funext τ
    rw [Finset.sum_apply, Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [hfun]
  refine KPole.finsetSum _ fun e _ => ?_
  have hconst : KPole K N (algebraMap ↥K (ℍ → ℂ) ⟨P.coeff e, hP e⟩) := kPole_algebraMap _
  have := hconst.mul (KPole.pow hg e)
  have hshape : algebraMap ↥K (ℍ → ℂ) ⟨P.coeff e, hP e⟩ * g ^ e =
      fun τ => P.coeff e * g τ ^ e := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply]
    rfl
  rwa [hshape] at this

lemma kPole_aeval {K : IntermediateField ℚ ℂ} [NeZero N] {σ : Type*}
    {gen : σ → ℍ → ℂ} (hgen : ∀ i, KPole K N (gen i))
    {P : MvPolynomial σ ℂ} (hP : ∀ m, P.coeff m ∈ K) :
    KPole K N (MvPolynomial.aeval gen P) := by
  classical
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine KPole.finsetSum _ fun d _ => ?_
  have hconst : KPole K N ((algebraMap ℂ (ℍ → ℂ)) (P.coeff d)) := by
    have h1 : (algebraMap ℂ (ℍ → ℂ)) (P.coeff d) =
        algebraMap ↥K (ℍ → ℂ) ⟨P.coeff d, hP d⟩ := rfl
    rw [h1]
    exact kPole_algebraMap _
  exact hconst.mul (KPole.finsetProd _ fun i _ => KPole.pow (hgen i) (d i))

/-- A holomorphic actual K-Fricke quotient has Fourier coefficients in K
once its finite cusp pole is cleared. -/
theorem kPole_of_fraction [NeZero N] {K : IntermediateField ℚ ℂ}
    (hK : cyclotomicField N ≤ K) {G Ptil Qtil : ℍ → ℂ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hP : Ptil ∈ ringK K N) (hQ : Qtil ∈ ringK K N)
    (hQ0 : Qtil ≠ 0) (hGQ : G * Qtil = Ptil) : KPole K N G := by
  classical
  have hPKP := kPole_of_mem_ringK hK hP
  have hQKP := kPole_of_mem_ringK hK hQ
  obtain ⟨hPmd, mP, hPat⟩ := hPKP
  obtain ⟨hQmd, mQ, hQat⟩ := hQKP
  have hPmem := ringK_le_ring K hP
  have hQmem := ringK_le_ring K hQ
  have hGper := FrickeQuotientPoleBounds.periodic_of_fraction hG hPmem hQmem hQ0 hGQ
  obtain ⟨M₀, hbdG⟩ := FrickeQuotientPoleBounds.exists_poleBound_of_fraction hPmem hQmem hQ0 hGQ 1
  simp only [one_smul, Function.comp_def] at hbdG
  rw [← CuspForm.coe_discriminant] at hbdG
  set M : ℕ := M₀ + mP with hM_def
  have hbdGM : IsBoundedAtImInfty (G * ⇑CuspForm.discriminant ^ M) :=
    IsBoundedAtImInfty.mul_discPow_mono (by omega) hbdG
  have hperGM : Function.Periodic ((G * ⇑CuspForm.discriminant ^ M) ∘ ofComplex) N :=
    hGper.mul (periodic_discPow_comp_ofComplex M N)
  refine ⟨hG, M, hperGM, hbdGM, ?_⟩

  have hPat' : ∀ n : ℕ, (qExpansion N (Ptil * ⇑CuspForm.discriminant ^ (mQ + M))).coeff n ∈ K :=
    (hPat.pad hPmd (by omega)).2.2
  obtain ⟨hQper, hQbd, hQmem⟩ := hQat
  have hprod : (Qtil * ⇑CuspForm.discriminant ^ mQ) * (G * ⇑CuspForm.discriminant ^ M)
      = Ptil * ⇑CuspForm.discriminant ^ (mQ + M) := by
    funext τ
    have h2 : G τ * Qtil τ = Ptil τ := congrFun hGQ τ
    simp only [Pi.mul_apply, Pi.pow_apply, pow_add]
    calc Qtil τ * CuspForm.discriminant τ ^ mQ * (G τ * CuspForm.discriminant τ ^ M)
        = G τ * Qtil τ * (CuspForm.discriminant τ ^ mQ * CuspForm.discriminant τ ^ M) := by ring
      _ = Ptil τ * (CuspForm.discriminant τ ^ mQ * CuspForm.discriminant τ ^ M) := by rw [h2]
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hqmul : qExpansion N (Qtil * ⇑CuspForm.discriminant ^ mQ) *
      qExpansion N (G * ⇑CuspForm.discriminant ^ M)
        = qExpansion N (Ptil * ⇑CuspForm.discriminant ^ (mQ + M)) := by
    rw [← qExpansion_mul (analyticAt_cuspFunction_zero_of (mdiff_mul_discPow hQmd mQ)
        hQper hQbd)
      (analyticAt_cuspFunction_zero_of (mdiff_mul_discPow hG M) hperGM hbdGM), hprod]
  have hg_ne : qExpansion N (Qtil * ⇑CuspForm.discriminant ^ mQ) ≠ 0 := by
    rw [ne_eq, qExpansion_eq_zero_iff hN' hQper (mdiff_mul_discPow hQmd mQ) hQbd]
    intro h0
    refine hQ0 ?_
    funext τ
    have hτ := congrFun h0 τ
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at hτ
    have hΔ : CuspForm.discriminant τ ≠ 0 := by
      rw [congrFun CuspForm.coe_discriminant τ]
      exact ModularForm.discriminant_ne_zero τ
    exact (mul_eq_zero.mp hτ).resolve_right (pow_ne_zero mQ hΔ)
  exact fun n ↦ powerSeries_coeff_mem_of_mul_eq' K.toSubfield hqmul hg_ne
    (fun n' ↦ hQmem n') (fun n' ↦ hPat' n') n


end IntervalsTuran.OriginalProof.Section2.FrickeQuotientFourier
