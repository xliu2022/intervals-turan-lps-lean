/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The local Fourier lower bound and quotient estimate are adapted from
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_WLight_exists_monicRel_j_K_of_mdifferentiable_frickeQuotient
(originally Anthropic, PBC). Exact source is retained in verification/resume-work/abel.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeIntegralBaseChangeCore
public import IntervalsTuran.OriginalProof.Section2.LevelNAnalyticIntegrality

/-! # Actual cusp pole bounds for Fricke quotients

A nonzero holomorphic periodic function has a finite leading Fourier order.
This gives a quantitative lower bound at the cusp and proves that fractions
of the actual Fricke ring have finite pole bounds at every modular translate.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Complex Real UpperHalfPlane Function Filter Polynomial Real.Polynomial ModularForm
open scoped Topology Manifold MatrixGroups ModularForm

namespace IntervalsTuran.OriginalProof.Section2.FrickeQuotientPoleBounds

open ModularPoleCoefficientRing LevelNFunctionRing
open scoped LevelNFunctionAction

variable {N : ℕ}

lemma eq_zero_of_forall_im_ge {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {A : ℝ}
    (h : ∀ τ : ℍ, A ≤ τ.im → f τ = 0) : f = 0 := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
  have han := hf.analyticOnNhd hU
  have hB : 0 < max A 0 + 1 := lt_of_le_of_lt (le_max_right A 0) (lt_add_one _)
  have hz₀ : (⟨0, max A 0 + 1⟩ : ℂ) ∈ {z : ℂ | 0 < z.im} := hB
  have hev : f ∘ ofComplex =ᶠ[𝓝 (⟨0, max A 0 + 1⟩ : ℂ)] 0 := by
    have hopen : IsOpen {z : ℂ | max A 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
    have hmem : (⟨0, max A 0 + 1⟩ : ℂ) ∈ {z : ℂ | max A 0 < z.im} := by
      show max A 0 < max A 0 + 1
      exact lt_add_one _
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hz' : 0 < z.im := lt_of_le_of_lt (le_max_right A 0) hz
    simp only [Function.comp_apply, Pi.zero_apply, ofComplex_apply_of_im_pos hz']
    exact h ⟨z, hz'⟩ ((le_max_left A 0).trans (le_of_lt hz))
  have key := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz₀ hev
  funext τ
  have := key τ.im_pos
  simpa [ofComplex_apply] using this

lemma exists_qParam_pow_le [NeZero N] {Q : ℍ → ℂ} (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Q)
    (hper : Function.Periodic (Q ∘ ofComplex) N) (hbd : IsBoundedAtImInfty Q) (hQ0 : Q ≠ 0) :
    ∃ (r : ℕ) (C A : ℝ), 0 < C ∧
      ∀ τ : ℍ, A ≤ τ.im → C * ‖Function.Periodic.qParam N τ‖ ^ r ≤ ‖Q τ‖ := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hg : AnalyticAt ℂ (cuspFunction N Q) 0 := analyticAt_cuspFunction_zero hN hper hhol hbd
  have hq : Tendsto (fun τ : ℍ => Function.Periodic.qParam N τ) atImInfty (𝓝 0) :=
    qParam_tendsto_atImInfty hN
  have heq : ∀ τ : ℍ, cuspFunction N Q (Function.Periodic.qParam N τ) = Q τ := fun τ =>
    eq_cuspFunction τ hN.ne' hper
  by_cases h0 : ∀ᶠ z in 𝓝 (0 : ℂ), cuspFunction N Q z = 0
  ·
    exfalso
    apply hQ0
    have h1 : ∀ᶠ τ : ℍ in atImInfty, Q τ = 0 :=
      (hq.eventually h0).mono fun τ hτ => by rwa [heq τ] at hτ
    rw [Filter.Eventually, atImInfty_mem] at h1
    obtain ⟨A, hA⟩ := h1
    exact eq_zero_of_forall_im_ge hhol hA
  · obtain ⟨r, u, hu, hu0, hfe⟩ := hg.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h0
    have hpos : 0 < ‖u 0‖ / 2 := by positivity
    have hu_lb : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 ≤ ‖u z‖ := by
      have ht : Tendsto (fun z => ‖u z‖) (𝓝 0) (𝓝 ‖u 0‖) := hu.continuousAt.norm
      exact (ht.eventually_const_lt (half_lt_self (norm_pos_iff.mpr hu0))).mono fun z hz => hz.le
    have hloc : ∀ᶠ z in 𝓝 (0 : ℂ), ‖u 0‖ / 2 * ‖z‖ ^ r ≤ ‖cuspFunction N Q z‖ := by
      filter_upwards [hfe, hu_lb] with z hz hz'
      rw [hz, sub_zero, norm_smul, norm_pow, mul_comm]
      exact mul_le_mul_of_nonneg_left hz' (pow_nonneg (norm_nonneg _) _)
    have hev : ∀ᶠ τ : ℍ in atImInfty,
        ‖u 0‖ / 2 * ‖Function.Periodic.qParam N τ‖ ^ r ≤ ‖Q τ‖ :=
      (hq.eventually hloc).mono fun τ hτ => by rwa [heq τ] at hτ
    rw [Filter.Eventually, atImInfty_mem] at hev
    obtain ⟨A, hA⟩ := hev
    exact ⟨r, ‖u 0‖ / 2, A, hpos, fun τ hτ => hA τ hτ⟩
lemma periodic_comp_ofComplex_of_T {x : ℍ → ℂ}
    (h : ∀ τ : ℍ, x (ModularGroup.T ^ (N : ℤ) • τ) = x τ) :
    Function.Periodic (x ∘ ofComplex) N := by
  intro w
  by_cases! hw : 0 < im w
  · have hw' : 0 < im (w + N) := by simpa using hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw', ofComplex_apply_of_im_pos hw]
    rw [← h ⟨w, hw⟩]
    congr 1
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  · have hw' : im (w + N) ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos hw', ofComplex_apply_of_im_nonpos hw]

theorem ring_invariant_Gamma [NeZero N] {f : ℍ → ℂ}
    (hf : f ∈ LevelNFunctionRing.ring N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) (τ : ℍ) : f (γ • τ) = f τ := by
  induction hf using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with rfl | ⟨a, ha, rfl⟩
    · exact HolomorphicModularFunctions.j_smul_eq γ τ
    · exact FrickeModularity.fricke_invariant_Gamma a hγ τ
  | algebraMap c => rfl
  | add f g _ _ hf hg => exact congrArg₂ (· + ·) hf hg
  | mul f g _ _ hf hg => exact congrArg₂ (· * ·) hf hg

theorem comp_smul_mem_ring [NeZero N] {f : ℍ → ℂ}
    (hf : f ∈ LevelNFunctionRing.ring N) (γ : SL(2, ℤ)) :
    f ∘ (γ • ·) ∈ LevelNFunctionRing.ring N := by
  have h := LevelNFunctionAction.smul_mem_levelRing γ⁻¹ hf
  simpa only [LevelNFunctionAction.sl_smul_def, inv_inv, Function.comp_def] using h

theorem exists_isBoundedAtImInfty_of_mul_eq [NeZero N] {h q p : ℍ → ℂ}
    (hq : q ∈ LevelNFunctionRing.ring N)
    (hp : p ∈ LevelNFunctionRing.ring N) (hq0 : q ≠ 0) (hhq : h * q = p) :
    ∃ m : ℕ, IsBoundedAtImInfty (h * ⇑CuspForm.discriminant ^ m) := by
  obtain ⟨hqm, mq, hmq⟩ := LevelNFixedField.ring_poleBounded N ⟨q, hq⟩
  obtain ⟨_, mp, hmp⟩ := LevelNFixedField.ring_poleBounded N ⟨p, hp⟩
  have hqT : ∀ τ : ℍ, q (ModularGroup.T ^ (N : ℤ) • τ) = q τ := by
    apply ring_invariant_Gamma hq
    have ht := CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma N N (dvd_refl _)
    simpa only [Int.natAbs_natCast] using ht

  have hQhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (q * ⇑CuspForm.discriminant ^ mq) :=
    hqm.mul (mdiff_discPow mq)
  have hQper : Function.Periodic ((q * ⇑CuspForm.discriminant ^ mq : ℍ → ℂ) ∘ ofComplex) N :=
    (periodic_comp_ofComplex_of_T hqT).mul (periodic_discPow_comp_ofComplex mq N)
  have hQ0 : (q * ⇑CuspForm.discriminant ^ mq : ℍ → ℂ) ≠ 0 := by
    intro hz
    apply hq0
    funext τ
    have := congrFun hz τ
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, mul_eq_zero, pow_eq_zero_iff',
      ne_eq] at this
    rcases this with h1 | ⟨h1, _⟩
    · exact h1
    · exact absurd h1 (ModularForm.discriminant_ne_zero τ)
  obtain ⟨r, C, A, hC, hlb⟩ := exists_qParam_pow_le hQhol hQper hmq hQ0

  obtain ⟨Mp, Ap, hMp⟩ := isBoundedAtImInfty_iff.mp hmp
  obtain ⟨MΔ, AΔ, hMΔ⟩ := isBoundedAtImInfty_iff.mp isBoundedAtImInfty_discriminant
  obtain ⟨c, hc, hcO⟩ := (CuspFormClass.exp_decay_atImInfty (h := 1) CuspForm.discriminant
    one_pos one_mem_strictPeriods_SL).exists_pos
  have hcO' := hcO.bound
  rw [Filter.Eventually, atImInfty_mem] at hcO'
  obtain ⟨Ac, hAc⟩ := hcO'
  refine ⟨mp + r, isBoundedAtImInfty_iff.mpr ⟨Mp * c ^ r * MΔ ^ mq / C,
    max (max A Ap) (max AΔ Ac), fun τ hτ => ?_⟩⟩
  have hA' : A ≤ τ.im := (le_max_left _ _).trans ((le_max_left _ _).trans hτ)
  have hAp' : Ap ≤ τ.im := (le_max_right _ _).trans ((le_max_left _ _).trans hτ)
  have hAΔ' : AΔ ≤ τ.im := (le_max_left _ _).trans ((le_max_right _ _).trans hτ)
  have hAc' : Ac ≤ τ.im := (le_max_right _ _).trans ((le_max_right _ _).trans hτ)

  set a : ℝ := ‖Function.Periodic.qParam N τ‖ with ha
  set d : ℝ := ‖CuspForm.discriminant τ‖ with hd
  have ha0 : 0 < a := by rw [ha, norm_pos_iff]; exact Complex.exp_ne_zero _
  have hd0 : 0 ≤ d := norm_nonneg _
  have hB := hlb τ hA'
  have hBpos : 0 < ‖(q * ⇑CuspForm.discriminant ^ mq) τ‖ := lt_of_lt_of_le (by positivity) hB
  have hY : ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ ≤ Mp := hMp τ hAp'
  have hMp0 : 0 ≤ Mp := (norm_nonneg _).trans hY
  have hdM : d ≤ MΔ := hMΔ τ hAΔ'
  have hMΔ0 : 0 ≤ MΔ := hd0.trans hdM

  have hde : d ≤ c * a := by
    have h1 : d ≤ c * ‖Real.exp (-2 * π * τ.im / 1)‖ := hAc τ hAc'
    have h2 : Real.exp (-2 * π * τ.im / 1) ≤ a := by
      rw [ha, Function.Periodic.norm_qParam]
      apply Real.exp_le_exp.mpr
      rw [div_one, UpperHalfPlane.coe_im]
      have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
      have hN0 : (0 : ℝ) < N := one_pos.trans_le hN1
      rw [div_eq_mul_inv, neg_mul, neg_mul, neg_mul, neg_le_neg_iff]
      have : 2 * π * τ.im * (N : ℝ)⁻¹ ≤ 2 * π * τ.im * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [inv_le_one_iff₀]
        exact Or.inr hN1
      simpa using this
    calc d ≤ c * ‖Real.exp (-2 * π * τ.im / 1)‖ := h1
      _ = c * Real.exp (-2 * π * τ.im / 1) := by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      _ ≤ c * a := mul_le_mul_of_nonneg_left h2 hc.le

  have hX : ‖(h * ⇑CuspForm.discriminant ^ (mp + r)) τ‖ * ‖(q * ⇑CuspForm.discriminant ^ mq) τ‖
      = ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ * d ^ r * d ^ mq := by
    rw [← hhq]
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, hd, pow_add]
    ring
  have hnum0 : 0 ≤ ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ * d ^ r * d ^ mq := by positivity
  calc ‖(h * ⇑CuspForm.discriminant ^ (mp + r)) τ‖
      = ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ * d ^ r * d ^ mq /
          ‖(q * ⇑CuspForm.discriminant ^ mq) τ‖ := by
        rw [eq_div_iff hBpos.ne', hX]
    _ ≤ ‖(p * ⇑CuspForm.discriminant ^ mp) τ‖ * d ^ r * d ^ mq / (C * a ^ r) :=
        div_le_div_of_nonneg_left hnum0 (by positivity) hB
    _ ≤ Mp * (c * a) ^ r * MΔ ^ mq / (C * a ^ r) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul (mul_le_mul hY (pow_le_pow_left₀ hd0 hde r) (by positivity) hMp0)
          (pow_le_pow_left₀ hd0 hdM mq) (by positivity) (by positivity)
    _ = Mp * c ^ r * MΔ ^ mq / C := by
        rw [mul_pow]
        field_simp

/-- Every translate of an actual Fricke quotient has a finite cusp pole. -/
theorem exists_poleBound_of_fraction [NeZero N] {G a b : ℍ → ℂ}
    (ha : a ∈ LevelNFunctionRing.ring N) (hb : b ∈ LevelNFunctionRing.ring N)
    (hb0 : b ≠ 0) (hGb : G * b = a) (γ : SL(2, ℤ)) :
    ∃ m : ℕ, IsBoundedAtImInfty ((G ∘ (γ • ·)) * ModularForm.discriminant ^ m) := by
  have hbγ : b ∘ (γ • ·) ≠ 0 := by
    intro hz
    apply hb0
    funext τ
    have h := congrFun hz (γ⁻¹ • τ)
    simpa only [Function.comp_apply, smul_inv_smul, Pi.zero_apply] using h
  have hprod : (G ∘ (γ • ·)) * (b ∘ (γ • ·)) = a ∘ (γ • ·) := by
    funext τ
    exact congrFun hGb (γ • τ)
  simpa only [CuspForm.coe_discriminant] using exists_isBoundedAtImInfty_of_mul_eq
    (comp_smul_mem_ring hb γ) (comp_smul_mem_ring ha γ) hbγ hprod

/-- The holomorphic representative of an actual Fricke fraction is invariant
under the principal congruence group, including at zeros of the denominator. -/
theorem invariant_of_fraction [NeZero N] {G a b : ℍ → ℂ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (ha : a ∈ LevelNFunctionRing.ring N) (hb : b ∈ LevelNFunctionRing.ring N)
    (hb0 : b ≠ 0) (hGb : G * b = a) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) (τ : ℍ) : G (γ • τ) = G τ := by
  have hdiff : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G ∘ (γ • ·) - G) :=
    (LevelNAnalyticIntegrality.mdifferentiable_comp_smul hG γ).sub hG
  have hprod : (G ∘ (γ • ·) - G) * b = 0 := by
    funext z
    have h1 := congrFun hGb (γ • z)
    have h2 := congrFun hGb z
    simp only [Pi.mul_apply] at h1 h2
    rw [ring_invariant_Gamma hb hγ z, ring_invariant_Gamma ha hγ z] at h1
    simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply, Pi.zero_apply]
    rw [sub_mul, h1, h2, sub_self]
  have he := FrickeIntegralBaseChangeCore.mdifferentiable_eq_zero_or_eq_zero_of_mul_eq_zero
    hdiff (LevelNFunctionField.ring_mdifferentiable N ⟨b, hb⟩) hprod
  have hzero := he.resolve_right hb0
  exact sub_eq_zero.mp (congrFun hzero τ)

theorem periodic_of_fraction [NeZero N] {G a b : ℍ → ℂ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (ha : a ∈ LevelNFunctionRing.ring N) (hb : b ∈ LevelNFunctionRing.ring N)
    (hb0 : b ≠ 0) (hGb : G * b = a) :
    Function.Periodic (G ∘ ofComplex) N := by
  apply periodic_comp_ofComplex_of_T
  apply invariant_of_fraction hG ha hb hb0 hGb
  have ht := CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma N N (dvd_refl _)
  simpa only [Int.natAbs_natCast] using ht

/-- A holomorphic actual Fricke quotient satisfies a monic polynomial in j. -/
theorem exists_monicRel_of_fraction [NeZero N] {G a b : ℍ → ℂ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (ha : a ∈ LevelNFunctionRing.ring N) (hb : b ∈ LevelNFunctionRing.ring N)
    (hb0 : b ≠ 0) (hGb : G * b = a) :
    ∃ (d : ℕ) (p : Fin d → Polynomial ℂ), ∀ τ : ℍ,
      G τ ^ d + ∑ i : Fin d, (p i).eval (AnalyticJBasic.j τ) * G τ ^ (i : ℕ) = 0 :=
  LevelNAnalyticIntegrality.exists_monicRel_of_invariant hG
    (exists_poleBound_of_fraction ha hb hb0 hGb)
    (fun _ hγ => invariant_of_fraction hG ha hb hb0 hGb hγ)

end IntervalsTuran.OriginalProof.Section2.FrickeQuotientPoleBounds
