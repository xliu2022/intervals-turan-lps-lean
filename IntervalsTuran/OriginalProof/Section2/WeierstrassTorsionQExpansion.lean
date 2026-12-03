/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

Selected from TianyiPeng/fermats-last-theorem at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, originally copyright Anthropic, PBC.
The complete source and adaptation records are retained under
external-audit/adapter-v0.15/weierstrass-torsion-q-expansion/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.WeierstrassTorsionCoefficients
public import IntervalsTuran.OriginalProof.Section2.FrickeHolomorphy

/-!
# The actual torsion Weierstrass q-expansion

The convergent torsion series supplies the Fourier coefficients of the canonical
`LevelNFunctionRing.wp`. Coefficient separation therefore separates actual
Weierstrass functions up to simultaneous sign of their torsion indices.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.WeierstrassTorsionQExpansion

open Complex Real
open UpperHalfPlane hiding I
open scoped Manifold
open ModularForm
open LevelNFunctionRing WeierstrassTorsionHolomorphy FrickeHolomorphy
open WeierstrassTorsionCoefficients

lemma qN_add_natCast (N : ℕ) (hN : N ≠ 0) (τ : ℂ) : qN N (τ + N) = qN N τ := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  rw [qN, qN, mul_add, add_div, Complex.exp_add, mul_div_cancel_right₀ _ this,
    Complex.exp_two_pi_mul_I, mul_one]

lemma wpTail_add_natCast {N : ℕ} (hN : N ≠ 0) (a₁ a₂ : ℕ) (p : ℕ+ × ℕ+) (τ : ℂ) :
    wpTail N a₁ a₂ p (τ + N) = wpTail N a₁ a₂ p τ := by
  simp only [wpTail, qN_add_natCast N hN]

lemma wpNormSeries_add_natCast {N : ℕ} (hN : N ≠ 0) (a₁ a₂ : ℕ) (τ : ℂ) :
    wpNormSeries N a₁ a₂ (τ + N) = wpNormSeries N a₁ a₂ τ := by
  simp only [wpNormSeries, qN_add_natCast N hN, wpTail_add_natCast hN]


theorem periodic_wp {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    Function.Periodic (wp N a ∘ ofComplex) N := by
  intro τ
  simp only [Function.comp_apply]
  rcases le_or_gt τ.im 0 with hτ | hτ
  · rw [ofComplex_apply_eq_of_im_nonpos (by simpa using hτ) hτ]
  · have hτ' : 0 < (τ + N).im := by simpa using hτ
    rw [ofComplex_apply_of_im_pos hτ', ofComplex_apply_of_im_pos hτ,
      wp_eq_wpNormSeries ha, wp_eq_wpNormSeries ha]
    push_cast
    exact wpNormSeries_add_natCast (NeZero.ne N) (a 0).val (a 1).val τ

lemma summable_comp_fst_fin {β : Type*} {g : β → ℝ} (hg0 : ∀ b, 0 ≤ g b) (hg : Summable g)
    (k : ℕ) : Summable fun x : β × Fin k ↦ g x.1 := by
  classical
  refine summable_of_sum_le (fun x ↦ hg0 x.1) (c := k * ∑' b, g b) fun u ↦ ?_
  calc ∑ x ∈ u, g x.1 ≤ ∑ x ∈ (u.image Prod.fst) ×ˢ (Finset.univ : Finset (Fin k)), g x.1 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx ↦ Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hx, Finset.mem_univ _⟩)
          (fun _ _ _ ↦ hg0 _)
    _ = ∑ b ∈ u.image Prod.fst, (k : ℝ) * g b := by
        rw [Finset.sum_product]
        simp
    _ = k * ∑ b ∈ u.image Prod.fst, g b := (Finset.mul_sum _ _ _).symm
    _ ≤ k * ∑' b, g b := by
        gcongr
        exact hg.sum_le_tsum _ fun b _ ↦ hg0 b

set_option maxHeartbeats 800000 in
theorem hasSum_wpMon {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun i : WpIdx ↦ wpMonCoeff N a₁ a₂ i * qN N τ ^ wpMonExp N a₁ i)
      (wpNormSeries N a₁ a₂ τ) := by
  have hN : 0 < N := by omega
  set q : ℂ := qN N τ with hqdef
  have hq : ‖q‖ < 1 := norm_qN_lt_one hN hτ
  set G : WpIdx → ℂ := fun i ↦ wpMonCoeff N a₁ a₂ i * q ^ wpMonExp N a₁ i with hG
  set r : ℂ := zetaN N ^ a₂ * q ^ a₁ with hr

  have h1 : HasSum (G ∘ Sum.inl)
      (1 / 12 + if a₁ = 0 then zetaN N ^ a₂ / (1 - zetaN N ^ a₂) ^ 2 else 0) := by
    have := hasSum_fintype (G ∘ Sum.inl)
    simpa [hG, wpMonCoeff, wpMonExp] using this

  have h2 : HasSum (G ∘ Sum.inr ∘ Sum.inl) (if a₁ = 0 then 0 else r / (1 - r) ^ 2) := by
    by_cases ha : a₁ = 0
    · simp only [ha, ite_true]
      convert hasSum_zero with m
      simp [hG, wpMonCoeff, ha]
    · simp only [ha, ite_false]
      have hr1 : ‖r‖ < 1 := by
        rw [hr, norm_mul, norm_pow, norm_zetaN, one_pow, one_mul, norm_pow]
        exact pow_lt_one₀ (norm_nonneg _) hq ha
      have hgeo := hasSum_coe_mul_geometric_of_norm_lt_one hr1
      have hs : Summable fun m : ℕ+ ↦ ((m : ℕ) : ℂ) * r ^ (m : ℕ) :=
        summable_pnat_iff_summable_nat.mpr hgeo.summable
      have h2' : HasSum (fun m : ℕ+ ↦ ((m : ℕ) : ℂ) * r ^ (m : ℕ)) (r / (1 - r) ^ 2) := by
        rw [hs.hasSum_iff, ← hgeo.tsum_eq, ← tsum_zero_pnat_eq_tsum_nat hgeo.summable]
        simp
      refine h2'.congr_fun fun m ↦ ?_
      simp only [hG, Function.comp_apply, wpMonCoeff, wpMonExp, ha, ite_false, hr]
      rw [mul_pow, ← pow_mul, ← pow_mul]
      ring

  have hmaj := summable_comp_fst_fin (fun p ↦ by positivity)
    (summable_wpTail_majorant (norm_nonneg q) hq) 3
  have hq1 : ‖q‖ ≤ 1 := hq.le
  have hbound : ∀ x : (ℕ+ × ℕ+) × Fin 3, ‖(G ∘ Sum.inr ∘ Sum.inr) x‖ ≤
      4 * ((x.1.2 : ℕ) * ‖q‖ ^ ((x.1.1 : ℕ) * (x.1.2 : ℕ))) := by
    rintro ⟨⟨c, m⟩, i⟩
    obtain ⟨hc, hm⟩ := le_wpMonExp_tail ha₁ (c, m) i
    have hcm : (c : ℕ) * (m : ℕ) ≤ wpMonExp N a₁ (Sum.inr (Sum.inr ((c, m), i))) := by
      fin_cases i
      · exact Nat.mul_le_mul_right _ (le_add_right (Nat.le_mul_of_pos_right _ hN))
      · exact Nat.mul_le_mul_right _ (le_mul_sub_of_lt ha₁ c)
      · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)
    have hpow : ‖q‖ ^ wpMonExp N a₁ (Sum.inr (Sum.inr ((c, m), i))) ≤ ‖q‖ ^ ((c : ℕ) * (m : ℕ)) :=
      pow_le_pow_of_le_one (norm_nonneg _) hq1 hcm
    have hz : ‖zetaN N‖ = 1 := norm_zetaN N
    have hcoef : ‖wpMonCoeff N a₁ a₂ (Sum.inr (Sum.inr ((c, m), i)))‖ ≤ 2 * (m : ℕ) := by
      fin_cases i <;> simp [wpMonCoeff, hz]
    simp only [Function.comp_apply, hG, norm_mul, norm_pow]
    have hm0 : (0 : ℝ) ≤ (m : ℕ) := by positivity
    calc ‖wpMonCoeff N a₁ a₂ (Sum.inr (Sum.inr ((c, m), i)))‖ *
          ‖q‖ ^ wpMonExp N a₁ (Sum.inr (Sum.inr ((c, m), i)))
        ≤ (2 * (m : ℕ)) * ‖q‖ ^ ((c : ℕ) * (m : ℕ)) := by gcongr
      _ ≤ 4 * ((m : ℕ) * ‖q‖ ^ ((c : ℕ) * (m : ℕ))) := by nlinarith [pow_nonneg (norm_nonneg q) ((c : ℕ) * (m : ℕ))]
  have hs3 : Summable (G ∘ Sum.inr ∘ Sum.inr) := Summable.of_norm_bounded hmaj hbound
  have h3 : HasSum (G ∘ Sum.inr ∘ Sum.inr) (∑' p : ℕ+ × ℕ+, wpTail N a₁ a₂ p τ) := by
    rw [hs3.hasSum_iff, hs3.tsum_prod]
    refine tsum_congr fun p ↦ ?_
    rw [tsum_fintype, Fin.sum_univ_three]
    simp only [Function.comp_apply, hG, wpMonCoeff, wpMonExp, wpTail, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, hqdef]
    ring
  have hall := h1.sum (h2.sum h3)
  have heq : (1 / 12 + if a₁ = 0 then zetaN N ^ a₂ / (1 - zetaN N ^ a₂) ^ 2 else 0) +
      ((if a₁ = 0 then 0 else r / (1 - r) ^ 2) + ∑' p : ℕ+ × ℕ+, wpTail N a₁ a₂ p τ) =
      wpNormSeries N a₁ a₂ τ := by
    by_cases ha : a₁ = 0
    · subst ha
      rw [if_pos rfl, if_pos rfl]
      unfold wpNormSeries
      rw [← hqdef, pow_zero, mul_one]
      ring
    · rw [if_neg ha, if_neg ha]
      unfold wpNormSeries
      rw [← hqdef, ← hr]
      ring
  rw [← heq]
  exact hall

theorem hasSum_wpQCoeff {N a₁ a₂ : ℕ} (ha₁ : a₁ < N) {τ : ℂ} (hτ : 0 < τ.im) :
    HasSum (fun n ↦ wpQCoeff N a₁ a₂ n * qN N τ ^ n) (wpNormSeries N a₁ a₂ τ) := by
  refine ((hasSum_wpMon (a₂ := a₂) ha₁ hτ).tsum_fiberwise (wpMonExp N a₁)).congr_fun fun n ↦ ?_
  rw [wpQCoeff, ← tsum_mul_right]
  exact tsum_congr fun i ↦ by rw [show wpMonExp N a₁ i = n from i.2]


theorem qExpansion_wp_coeff {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N}
    (ha : a ≠ 0) (n : ℕ) :
    (qExpansion N (wp N a)).coeff n = wpQCoeff N (a 0).val (a 1).val n := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  let f' : C(ℍ, ℂ) := ⟨wp N a, (mdifferentiable_wp ha).continuous⟩
  have hfan : AnalyticAt ℂ (cuspFunction N f') 0 :=
    analyticAt_cuspFunction_zero hN (periodic_wp ha)
      (mdifferentiable_wp ha) (isBoundedAtImInfty_wp ha)
  have hf : ∀ τ : ℍ, HasSum
      (fun m ↦ wpQCoeff N (a 0).val (a 1).val m • Function.Periodic.qParam N τ ^ m)
      (f' τ) := by
    intro τ
    have h := hasSum_wpQCoeff (a₂ := (a 1).val) (ZMod.val_lt (a 0))
      (τ := (τ : ℂ)) τ.im_pos
    rw [← wp_eq_wpNormSeries ha] at h
    refine h.congr_fun fun m ↦ ?_
    simp only [smul_eq_mul, Function.Periodic.qParam, qN, Complex.ofReal_natCast]
  exact (qExpansion_coeff_unique f' hN hfan hf n).symm

theorem hasSum_qExpansion_wp {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N}
    (ha : a ≠ 0) (τ : ℍ) :
    HasSum (fun m : ℕ ↦ (qExpansion N (wp N a)).coeff m •
      Function.Periodic.qParam N τ ^ m) (wp N a τ) :=
  hasSum_qExpansion (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N))
    (periodic_wp ha) (mdifferentiable_wp ha) (isBoundedAtImInfty_wp ha) τ

lemma qParam_one_eq_pow {N : ℕ} (hN : N ≠ 0) (τ : ℂ) :
    Function.Periodic.qParam 1 τ = Function.Periodic.qParam N τ ^ N := by
  have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one, Complex.ofReal_natCast]
  rw [← Complex.exp_nat_mul]
  congr 1
  field_simp

theorem qExpansion_coeff_width (f : ℍ → ℂ) {N : ℕ} (hN : N ≠ 0)
    (hper : Function.Periodic (f ∘ ofComplex) 1) (hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (hbd : IsBoundedAtImInfty f) (n : ℕ) :
    (qExpansion N f).coeff n =
      if N ∣ n then (qExpansion 1 f).coeff (n / N) else 0 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hperN : Function.Periodic (f ∘ ofComplex) N := by
    simpa using hper.nat_mul N
  let f' : C(ℍ, ℂ) := ⟨f, hhol.continuous⟩
  have hfan : AnalyticAt ℂ (cuspFunction N f') 0 :=
    analyticAt_cuspFunction_zero hN' hperN hhol hbd
  set c : ℕ → ℂ := fun n ↦ if N ∣ n then (qExpansion 1 f).coeff (n / N) else 0 with hc
  have hf : ∀ τ : ℍ, HasSum (fun m ↦ c m • Function.Periodic.qParam N τ ^ m) (f' τ) := by
    intro τ
    have h1 := hasSum_qExpansion one_pos hper hhol hbd τ
    have hinj : Function.Injective fun m : ℕ ↦ N * m := fun a b h ↦ by
      simpa [Nat.mul_right_inj hN] using h
    refine (hinj.hasSum_iff (f := fun m ↦ c m • Function.Periodic.qParam N τ ^ m) ?_).mp ?_
    · intro x hx
      have : ¬ N ∣ x := fun ⟨k, hk⟩ ↦ hx ⟨k, hk.symm⟩
      simp [hc, this]
    · refine h1.congr_fun fun m ↦ ?_
      simp only [Function.comp_apply, hc, Nat.dvd_mul_right, ite_true,
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hN), qParam_one_eq_pow hN, ← pow_mul]
  exact (qExpansion_coeff_unique f' hN' hfan hf n).symm

theorem wp_eq_imp {N : ℕ} [NeZero N] {a b : Fin 2 → ZMod N}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : wp N a = wp N b) : b = a ∨ b = -a := by
  obtain ⟨ha₁, ha₂, ha0⟩ := val_hyps ha
  obtain ⟨hb₁, hb₂, hb0⟩ := val_hyps hb
  have hcoeff : ∀ n, wpQCoeff N (a 0).val (a 1).val n =
      wpQCoeff N (b 0).val (b 1).val n := by
    intro n
    rw [← qExpansion_wp_coeff ha, ← qExpansion_wp_coeff hb, h]
  rcases wpQCoeff_eq_iff_neg ha₁ ha₂ ha0 hb₁ hb₂ hb0 hcoeff with ⟨e0, e1⟩ | ⟨e0, e1⟩
  · left
    have f0 : b 0 = a 0 := ZMod.val_injective N e0
    have f1 : b 1 = a 1 := ZMod.val_injective N e1
    funext j
    fin_cases j <;> simp [f0, f1]
  · right
    have f0 : b 0 = -a 0 := ZMod.val_injective N (by rw [e0, ZMod.neg_val'])
    have f1 : b 1 = -a 1 := ZMod.val_injective N (by rw [e1, ZMod.neg_val'])
    funext j
    fin_cases j <;> simp [f0, f1]

end IntervalsTuran.OriginalProof.Section2.WeierstrassTorsionQExpansion
