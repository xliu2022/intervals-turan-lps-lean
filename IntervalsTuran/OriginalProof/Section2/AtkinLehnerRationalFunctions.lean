/-
Copyright 2026 Anthropic, PBC. Retained source notices apply.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_exists_ratCast_qExpansion_comp_smul_of_mem_Gamma0_of_dvd.
The common Fricke and cyclotomic descent is the already proved
GammaZeroRationalFunctions; this module proves the extra Atkin subgroup case.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GammaZeroRationalFunctions

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 800000
noncomputable section
open Complex UpperHalfPlane ModularForm CongruenceSubgroup Function
open scoped Real Manifold MatrixGroups ModularForm Topology

namespace X1DiamondRational
local notation "Δ" => ModularForm.discriminant

section WidthAtkin
variable (N : ℕ) [NeZero N]
theorem qParam_eq_pow_mul (h : ℕ) [NeZero h] (τ : ℍ) :
    Periodic.qParam h τ = Periodic.qParam ((N * h : ℕ) : ℝ) τ ^ N := by
  simp only [Periodic.qParam]
  rw [← Complex.exp_nat_mul]
  congr 1
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hh : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne h)
  push_cast
  field_simp

theorem qExpansion_coeff_width_mul (h : ℕ) [NeZero h] {g : ℍ → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hper : Periodic (g ∘ ofComplex) h) (hbd : IsBoundedAtImInfty g) (n : ℕ) :
    (qExpansion ((N * h : ℕ) : ℝ) g).coeff n = if (N : ℕ) ∣ n then (qExpansion h g).coeff (n / N) else 0 := by
  classical
  haveI : NeZero (N * h) := NeZero.mul
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr (NeZero.pos h)
  have hperN : Periodic (g ∘ ofComplex) ((N * h : ℕ) : ℝ) := by
    have := hper.nat_mul N
    push_cast at this ⊢
    exact this
  set c : ℕ → ℂ := fun n => if (N : ℕ) ∣ n then (qExpansion h g).coeff (n / N) else 0 with hc
  have hNpos : 0 < N := NeZero.pos N
  have hsum : ∀ τ : ℍ, HasSum (fun m => c m • Periodic.qParam ((N * h : ℕ) : ℝ) τ ^ m) (g τ) := by
    intro τ
    have h1 := hasSum_qExpansion hhpos (by simpa using hper) hg hbd τ
    have hinj : Function.Injective fun m : ℕ => N * m := mul_right_injective₀ hNpos.ne'
    have hsupp : ∀ x ∉ Set.range (fun m : ℕ => N * m),
        (fun m => c m • Periodic.qParam ((N * h : ℕ) : ℝ) τ ^ m) x = 0 := by
      intro x hx
      have : ¬ (N : ℕ) ∣ x := by
        rintro ⟨y, rfl⟩; exact hx ⟨y, rfl⟩
      simp [hc, this]
    refine (hinj.hasSum_iff hsupp).1 ?_
    convert h1 using 1
    funext m
    simp only [comp_apply, hc, dvd_mul_right, ↓reduceIte, Nat.mul_div_cancel_left _ hNpos]
    rw [qParam_eq_pow_mul N h τ, ← pow_mul]
  rw [← qExpansion_coeff_unique' (natCast_pos (N * h)) (analyticAt_cuspFunction_zero (natCast_pos (N * h))
    (by simpa using hperN) hg hbd) hsum n]

theorem qExpansion_widthDiv_rat (h : ℕ) [NeZero h] {g : ℍ → ℂ} (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hper : Periodic (g ∘ ofComplex) h) (hbd : IsBoundedAtImInfty g)
    (hrat : ∀ n, ∃ r : ℚ, (qExpansion ((N * h : ℕ) : ℝ) g).coeff n = (r : ℂ)) (n : ℕ) :
    ∃ r : ℚ, (qExpansion h g).coeff n = (r : ℂ) := by
  obtain ⟨r, hr⟩ := hrat (N * n)
  rw [qExpansion_coeff_width_mul N h hg hper hbd, if_pos (dvd_mul_right N n),
    Nat.mul_div_cancel_left _ (NeZero.pos N)] at hr
  exact ⟨r, hr⟩

end WidthAtkin

section GroupAL

variable {M ℓ : ℕ}

abbrev ΓSL (M ℓ : ℕ) : Subgroup SL(2, ℤ) := Gamma1 M ⊓ Gamma0 (M * ℓ)

theorem T_zpow_mem_ΓSL (t : ℤ) : ModularGroup.T ^ t ∈ ΓSL M ℓ := by
  refine Subgroup.mem_inf.mpr ⟨T_pow_mem_Gamma1 M t, ?_⟩
  rw [Gamma0_mem, ModularGroup.coe_T_zpow]
  simp

theorem Gamma1_le_of_dvd' {M' : ℕ} (h : M ∣ M') : Gamma1 M' ≤ Gamma1 M := by
  intro A hA
  rw [Gamma1_mem] at hA ⊢
  obtain ⟨h1, h2, h3⟩ := hA
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg (ZMod.castHom h (ZMod M)) h1; rwa [map_intCast, map_one] at this
  · have := congrArg (ZMod.castHom h (ZMod M)) h2; rwa [map_intCast, map_one] at this
  · have := congrArg (ZMod.castHom h (ZMod M)) h3; rwa [map_intCast, map_zero] at this

theorem Gamma_le_ΓSL : CongruenceSubgroup.Gamma (M * ℓ) ≤ ΓSL M ℓ :=
  le_inf ((Gamma_le_Gamma1 (M * ℓ)).trans (Gamma1_le_of_dvd' (dvd_mul_right M ℓ)))
    ((Gamma_le_Gamma1 (M * ℓ)).trans (Gamma1_in_Gamma0 _))

set_option backward.isDefEq.respectTransparency false in
theorem conj_T_pow_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) : γ * ModularGroup.T ^ (ℓ : ℤ) * γ⁻¹ ∈ ΓSL M ℓ := by
  have hc : (M : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨r, hr⟩ := hc
  have hdet : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe; rwa [Matrix.det_fin_two] at this
  have h00 : (γ * ModularGroup.T ^ (ℓ : ℤ) * γ⁻¹) 0 0 = 1 - γ 0 0 * γ 1 0 * ℓ := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl γ]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hdet
  have h11 : (γ * ModularGroup.T ^ (ℓ : ℤ) * γ⁻¹) 1 1 = 1 + γ 0 0 * γ 1 0 * ℓ := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl γ]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination hdet
  have h10 : (γ * ModularGroup.T ^ (ℓ : ℤ) * γ⁻¹) 1 0 = -(γ 1 0 * γ 1 0 * ℓ) := by
    rw [Matrix.SpecialLinearGroup.SL2_inv_expl γ]
    simp only [Matrix.SpecialLinearGroup.coe_mul, ModularGroup.coe_T_zpow]
    simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · rw [Gamma1_mem, h00, h11, h10, hr]
    push_cast
    simp
  · rw [Gamma0_mem, h10, hr, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact ⟨-(r * M * r), by push_cast; ring⟩

theorem exists_twist_conj' [NeZero (M * ℓ)] {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1)
    {s : ℕ} (hs : s.Coprime (M * ℓ)) :
    ∃ γ' : SL(2, ℤ), (∃ g ∈ ΓSL M ℓ, γ' = g * γ) ∧
      ∀ v : Fin 2 → ZMod (M * ℓ), vm (M * ℓ) γ' (ds (M * ℓ) s v) = ds (M * ℓ) s (vm (M * ℓ) γ v) := by

  obtain ⟨c₁, hc₁⟩ : (M : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨d₁, hd₁⟩ := hγℓ
  have hdet : (γ 0 0 : ℤ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe; rwa [Matrix.det_fin_two] at this
  have hMℓ : IsCoprime (M : ℤ) (ℓ : ℤ) :=
    ⟨-(γ 0 1 * c₁), γ 0 0 * d₁, by rw [hc₁, hd₁] at hdet; linear_combination hdet⟩
  obtain ⟨u₁, v₁, huv₁⟩ := hMℓ
  obtain ⟨t, v₂, huv₂⟩ := Nat.isCoprime_iff_coprime.mpr hs

  set w : ℤ := 1 + M * u₁ * (t - 1) with hw
  have hwM : IsCoprime w (M : ℤ) := ⟨1, -(u₁ * (t - 1)), by rw [hw]; ring⟩
  have hswℓ : (s : ℤ) * w + (v₂ * M + s * v₁ * (t - 1)) * ℓ = 1 := by
    rw [hw]; push_cast at huv₂; linear_combination (s : ℤ) * (t - 1) * huv₁ + huv₂
  have hwℓ : IsCoprime w (ℓ : ℤ) := ⟨s, v₂ * M + s * v₁ * (t - 1), hswℓ⟩
  have hwN : IsCoprime w ((M * ℓ : ℕ) : ℤ) := by push_cast; exact hwM.mul_right hwℓ
  obtain ⟨p, q, hpq⟩ := hwN

  let δ₀ : SL(2, ℤ) := ⟨!![p, -q; ((M * ℓ : ℕ) : ℤ), w], by
    rw [Matrix.det_fin_two_of]; linear_combination hpq⟩
  have hδ₀00 : δ₀ 0 0 = p := rfl; have hδ₀01 : δ₀ 0 1 = -q := rfl
  have hδ₀10 : δ₀ 1 0 = ((M * ℓ : ℕ) : ℤ) := rfl; have hδ₀11 : δ₀ 1 1 = w := rfl
  have hδ₀mem : δ₀ ∈ ΓSL M ℓ := by
    refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
    · rw [Gamma1_mem, hδ₀00, hδ₀11, hδ₀10]
      have hwM1 : ((w : ℤ) : ZMod M) = 1 := by rw [hw]; push_cast; simp
      have hp1 : ((p : ℤ) : ZMod M) = 1 := by
        have := congrArg (Int.cast : ℤ → ZMod M) hpq
        push_cast at this
        rw [hwM1, ZMod.natCast_self, zero_mul, mul_one, mul_zero, add_zero] at this
        exact this
      refine ⟨hp1, hwM1, ?_⟩
      push_cast; simp
    · rw [Gamma0_mem, hδ₀10]; push_cast; exact_mod_cast ZMod.natCast_self (M * ℓ)

  have hN0 : ((M * ℓ : ℕ) : ZMod (M * ℓ)) = 0 := ZMod.natCast_self _
  have hN0' : (M : ZMod (M * ℓ)) * (ℓ : ZMod (M * ℓ)) = 0 := by exact_mod_cast hN0
  have hpw : (p : ZMod (M * ℓ)) * (w : ZMod (M * ℓ)) = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (M * ℓ)) hpq
    push_cast at this
    linear_combination this - (q : ZMod (M * ℓ)) * hN0'
  obtain ⟨a, ha⟩ : ∃ a : ZMod (M * ℓ), a = ((γ 0 0 : ℤ) : ZMod (M * ℓ)) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ZMod (M * ℓ), b = ((γ 0 1 : ℤ) : ZMod (M * ℓ)) := ⟨_, rfl⟩
  obtain ⟨c, hcz⟩ : ∃ c : ZMod (M * ℓ), c = ((γ 1 0 : ℤ) : ZMod (M * ℓ)) := ⟨_, rfl⟩
  obtain ⟨d, hdz⟩ : ∃ d : ZMod (M * ℓ), d = ((γ 1 1 : ℤ) : ZMod (M * ℓ)) := ⟨_, rfl⟩
  have hdetz : a * d - b * c = 1 := by
    have := congrArg (Int.cast : ℤ → ZMod (M * ℓ)) hdet
    push_cast at this
    rw [ha, hb, hcz, hdz]; exact this
  have h3 : (s : ZMod (M * ℓ)) * (w : ZMod (M * ℓ)) * c = c := by
    have hint : ((s : ℤ) * w - 1) * γ 1 0 = ((M * ℓ : ℕ) : ℤ) * (-(v₂ * M + s * v₁ * (t - 1)) * c₁) := by
      rw [hc₁]; push_cast; linear_combination (M : ℤ) * c₁ * hswℓ
    have := congrArg (Int.cast : ℤ → ZMod (M * ℓ)) hint
    push_cast at this
    rw [hcz]
    linear_combination this + (-((v₂ : ZMod (M * ℓ)) * M + (s : ZMod (M * ℓ)) * v₁ * ((t : ZMod (M * ℓ)) - 1)) * c₁) * hN0'
  have h4 : ((w : ZMod (M * ℓ)) - 1) * d = 0 := by
    have hint : ((w : ℤ) - 1) * γ 1 1 = ((M * ℓ : ℕ) : ℤ) * (u₁ * (t - 1) * d₁) := by
      rw [hd₁, hw]; push_cast; ring
    have := congrArg (Int.cast : ℤ → ZMod (M * ℓ)) hint
    push_cast at this
    rw [hdz]
    linear_combination this + ((u₁ : ZMod (M * ℓ)) * ((t : ZMod (M * ℓ)) - 1) * d₁) * hN0'

  have hAD : ((p : ZMod (M * ℓ)) * a - (q : ZMod (M * ℓ)) * c) * ((w : ZMod (M * ℓ)) * d) -
      ((p : ZMod (M * ℓ)) * b - (q : ZMod (M * ℓ)) * d) * ((w : ZMod (M * ℓ)) * c) = 1 := by
    linear_combination ((p : ZMod (M * ℓ)) * (w : ZMod (M * ℓ))) * hdetz + hpw
  have haD : a * ((w : ZMod (M * ℓ)) * d) - (s : ZMod (M * ℓ)) * b * ((w : ZMod (M * ℓ)) * c) = 1 := by
    linear_combination a * h4 - b * h3 + hdetz

  obtain ⟨lam, hlam⟩ : ∃ lam : ℤ, (lam : ZMod (M * ℓ)) =
      ((s : ZMod (M * ℓ)) * b - ((p : ZMod (M * ℓ)) * b - (q : ZMod (M * ℓ)) * d)) *
          ((p : ZMod (M * ℓ)) * a - (q : ZMod (M * ℓ)) * c) -
        (a - ((p : ZMod (M * ℓ)) * a - (q : ZMod (M * ℓ)) * c)) *
          ((p : ZMod (M * ℓ)) * b - (q : ZMod (M * ℓ)) * d) :=
    ⟨((((s : ZMod (M * ℓ)) * b - ((p : ZMod (M * ℓ)) * b - (q : ZMod (M * ℓ)) * d)) *
          ((p : ZMod (M * ℓ)) * a - (q : ZMod (M * ℓ)) * c) -
        (a - ((p : ZMod (M * ℓ)) * a - (q : ZMod (M * ℓ)) * c)) *
          ((p : ZMod (M * ℓ)) * b - (q : ZMod (M * ℓ)) * d)).val : ℤ), by
      push_cast; exact ZMod.natCast_zmod_val _⟩
  have e1 : ((p : ZMod (M * ℓ)) * a - (q : ZMod (M * ℓ)) * c) +
      (lam : ZMod (M * ℓ)) * ((w : ZMod (M * ℓ)) * c) = a := by
    linear_combination (-((p : ZMod (M * ℓ)) * a - (q : ZMod (M * ℓ)) * c)) * haD + a * hAD +
      ((w : ZMod (M * ℓ)) * c) * hlam
  have e2 : ((p : ZMod (M * ℓ)) * b - (q : ZMod (M * ℓ)) * d) +
      (lam : ZMod (M * ℓ)) * ((w : ZMod (M * ℓ)) * d) = (s : ZMod (M * ℓ)) * b := by
    linear_combination (-((p : ZMod (M * ℓ)) * b - (q : ZMod (M * ℓ)) * d)) * haD +
      ((s : ZMod (M * ℓ)) * b) * hAD + ((w : ZMod (M * ℓ)) * d) * hlam

  refine ⟨ModularGroup.T ^ lam * δ₀ * γ,
    ⟨ModularGroup.T ^ lam * δ₀, mul_mem (T_zpow_mem_ΓSL lam) hδ₀mem, rfl⟩, ?_⟩
  intro v
  have hT : redN (M * ℓ) (ModularGroup.T ^ lam) = !![1, (lam : ZMod (M * ℓ)); 0, 1] := by
    rw [redN, ModularGroup.coe_T_zpow]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  have hδ : redN (M * ℓ) δ₀ = !![(p : ZMod (M * ℓ)), -(q : ZMod (M * ℓ)); 0, (w : ZMod (M * ℓ))] := by
    ext i j
    fin_cases i <;> fin_cases j
    · simp [redN, hδ₀00]
    · simp [redN, hδ₀01]
    · change (((δ₀ 1 0 : ℤ)) : ZMod (M * ℓ)) = 0
      rw [hδ₀10]; push_cast; exact hN0'
    · simp [redN, hδ₀11]
  have hγm : redN (M * ℓ) γ = !![a, b; c, d] := by
    rw [ha, hb, hcz, hdz]
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  funext i
  simp only [vm, redN_mul, hT, hδ, hγm, ds]
  fin_cases i
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    linear_combination (v 0) * e1 + (v 1) * h3
  · simp [Matrix.vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply]
    linear_combination (v 0) * e2 + ((s : ZMod (M * ℓ)) * v 1) * h4

end GroupAL

theorem periodic_of_T_zpow_invariant {G : ℍ → ℂ} (n : ℕ)
    (h : ∀ τ : ℍ, G ((ModularGroup.T ^ (n : ℤ)) • τ) = G τ) : Periodic (G ∘ ofComplex) n := by
  intro w
  by_cases hw : 0 < im w
  · have this : 0 < im (w + n) := by simp [hw]
    simp only [comp_apply, ofComplex_apply_of_im_pos this, ofComplex_apply_of_im_pos hw]
    have := h ⟨w, hw⟩
    rw [modular_T_zpow_smul] at this
    convert this using 2
    ext
    simp [add_comm, UpperHalfPlane.coe_vadd]
  · push Not at hw
    have : im (w + n) ≤ 0 := by simpa using hw
    simp [ofComplex_apply_of_im_nonpos this, ofComplex_apply_of_im_nonpos hw]


theorem exists_series_fixed_atkin {M ℓ : ℕ} [NeZero M] [NeZero ℓ] [NeZero (M * ℓ)] {m : ℕ} {G : ℍ → ℂ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hinv : ∀ g ∈ ΓSL M ℓ, ∀ τ : ℍ, G (g • τ) = G τ)
    (hpb : ∀ α : SL(2, ℤ), IsBoundedAtImInfty (cw G α * Δ ^ m))
    (hrat : ∀ n, ∃ r : ℚ, (qExpansion ((M * ℓ : ℕ) : ℝ) (G * Δ ^ m)).coeff n = (r : ℂ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1) (σ : (kN (M * ℓ)) ≃ₐ[ℚ] (kN (M * ℓ))) :
    ∃ X : PowerSeries (kN (M * ℓ)), X.map (algebraMap (kN (M * ℓ)) ℂ) =
        qExpansion ((M * ℓ : ℕ) : ℝ) (cw G γ * Δ ^ m) ∧
      X.map (phiOf (M * ℓ) σ) = qExpansion ((M * ℓ : ℕ) : ℝ) (cw G γ * Δ ^ m) := by
  classical

  have hperG : Periodic (G ∘ ofComplex) 1 :=
    periodic_of_T_invariant fun τ => hinv _ (by simpa using T_zpow_mem_ΓSL (M := M) (ℓ := ℓ) 1) τ
  have hperγℓ : Periodic (cw G γ ∘ ofComplex) ℓ := by
    refine periodic_of_T_zpow_invariant ℓ fun τ => ?_
    simp only [cw_apply]
    have : γ • ModularGroup.T ^ (ℓ : ℤ) • τ = (γ * ModularGroup.T ^ (ℓ : ℤ) * γ⁻¹) • γ • τ := by
      simp only [mul_smul, inv_smul_smul]
    rw [this]
    exact hinv _ (conj_T_pow_mem hγ) _
  have hperγ : Periodic (cw G γ ∘ ofComplex) ((M * ℓ : ℕ) : ℝ) := by
    have := hperγℓ.nat_mul M
    push_cast at this ⊢
    exact this
  have hratG : RatAt (M * ℓ) (kN (M * ℓ)) m G :=
    ⟨hG, periodic_mul (periodic_ofComplex_natCast hperG (M * ℓ))
      (periodic_pow (periodic_ofComplex_natCast periodic_disc_one (M * ℓ)) m),
      by simpa [cw_one] using hpb 1,
      fun n => by obtain ⟨r, hr⟩ := hrat n; rw [hr]; exact ratCast_mem r⟩

  obtain ⟨P, Q, hb0, hGb⟩ := descent hG (fun g hg => hinv g (Gamma_le_ΓSL hg)) hpb hratG

  obtain ⟨s, hs, hσ⟩ := exists_pow_of_aut (M * ℓ) σ

  have hT0 : Tσ σ (G * evφ (M * ℓ) (algebraMap (kN (M * ℓ)) ℂ) id Q - evφ (M * ℓ) (algebraMap (kN (M * ℓ)) ℂ) id P)
      (G * evφ (M * ℓ) (phiOf (M * ℓ) σ) (ds (M * ℓ) s ∘ id) Q - evφ (M * ℓ) (phiOf (M * ℓ) σ) (ds (M * ℓ) s ∘ id) P) := by
    have hfam : ∀ o : Option (Idx (M * ℓ)), Tσ σ ((fun o : Option (Idx (M * ℓ)) => o.elim G (gen (M * ℓ) id)) o)
        ((fun o : Option (Idx (M * ℓ)) => o.elim G (gen (M * ℓ) (ds (M * ℓ) s ∘ id))) o) := by
      intro o
      cases o with
      | none =>
          exact tRel_self_of_rat hG hratG.periodic hratG.bdd hrat
      | some o => exact tσ_gen σ hs hσ id (fun v hv => hv) o
    have := tσ_aeval σ hfam (MvPolynomial.X none * MvPolynomial.rename some Q - MvPolynomial.rename some P)
    rwa [aeval_relPoly, aeval_relPoly] at this
  have hzero : G * evφ (M * ℓ) (phiOf (M * ℓ) σ) (ds (M * ℓ) s) Q - evφ (M * ℓ) (phiOf (M * ℓ) σ) (ds (M * ℓ) s) P = 0 := by
    have h0 : G * evφ (M * ℓ) (algebraMap (kN (M * ℓ)) ℂ) id Q - evφ (M * ℓ) (algebraMap (kN (M * ℓ)) ℂ) id P = 0 := by
      rw [evφ_algebraMap, evφ_algebraMap, hGb, sub_self]
    exact (tσ_zero_iff σ hT0).mp h0

  obtain ⟨γ', ⟨g₁, hg₁, rfl⟩, hvm⟩ := exists_twist_conj' hγ hγℓ hs
  have hvm' : (vm (M * ℓ) (g₁ * γ) ∘ ds (M * ℓ) s) = (ds (M * ℓ) s ∘ vm (M * ℓ) γ) := funext hvm
  have hcwG : cw G (g₁ * γ) = cw G γ := by
    rw [cw_mul]; congr 1; funext τ; exact hinv g₁ hg₁ τ

  have hE1 : cw G γ * ev (M * ℓ) (vm (M * ℓ) γ) Q = ev (M * ℓ) (vm (M * ℓ) γ) P := by
    have := congrArg (fun F => cw F γ) hGb
    simp only [cw_mul_fun, cw_ev] at this
    exact this
  have hE2 : cw G γ * evφ (M * ℓ) (phiOf (M * ℓ) σ) (ds (M * ℓ) s ∘ vm (M * ℓ) γ) Q =
      evφ (M * ℓ) (phiOf (M * ℓ) σ) (ds (M * ℓ) s ∘ vm (M * ℓ) γ) P := by
    have h := congrArg (fun F => cw F (g₁ * γ)) (sub_eq_zero.mp hzero)
    simp only [cw_mul_fun, cw_evφ, hcwG] at h
    rw [hvm'] at h
    exact h

  have hTQ : Tσ σ (ev (M * ℓ) (vm (M * ℓ) γ) Q) (evφ (M * ℓ) (phiOf (M * ℓ) σ) (ds (M * ℓ) s ∘ vm (M * ℓ) γ) Q) :=
    tσ_ev σ hs hσ (vm (M * ℓ) γ) (fun v hv => vm_ne_zero (M * ℓ) γ hv) Q
  have hTP : Tσ σ (ev (M * ℓ) (vm (M * ℓ) γ) P) (evφ (M * ℓ) (phiOf (M * ℓ) σ) (ds (M * ℓ) s ∘ vm (M * ℓ) γ) P) :=
    tσ_ev σ hs hσ (vm (M * ℓ) γ) (fun v hv => vm_ne_zero (M * ℓ) γ hv) P
  obtain ⟨mQ, hQr, hQr', hQlift⟩ := tσ_lift σ hTQ
  obtain ⟨mP, hPr, hPr', hPlift⟩ := tσ_lift σ hTP
  set MQ : ℕ := mQ + mP with hMQ
  obtain ⟨pB, hpB, hpB'⟩ := hQlift MQ (Nat.le_add_right _ _)
  obtain ⟨pA, hpA, hpA'⟩ := hPlift (m + MQ) (by omega)

  have hmdγ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cw G γ * Δ ^ m) := (mdifferentiable_cw hG γ).mul (mdifferentiable_disc.pow m)
  have hperγm : Periodic ((cw G γ * Δ ^ m) ∘ ofComplex) (M * ℓ : ℕ) := by
    have h1 : Periodic ((cw G γ * Δ ^ m) ∘ ofComplex) ((M * ℓ : ℕ) : ℝ) :=
      periodic_mul hperγ (by
        have := periodic_pow (periodic_ofComplex_natCast periodic_disc_one (M * ℓ)) m
        push_cast at this ⊢; exact this)
    simpa using h1
  have hanγ : AnalyticAt ℂ (cuspFunction (M * ℓ : ℕ) (cw G γ * Δ ^ m)) 0 :=
    analyticAt_cuspFunction_zero (natCast_pos (M * ℓ)) hperγm hmdγ (hpb γ)
  have hQR : RatAt (M * ℓ) (kN (M * ℓ)) MQ (ev (M * ℓ) (vm (M * ℓ) γ) Q) := hQr.of_le (Nat.le_add_right _ _)
  have hQR' : RatAt (M * ℓ) (kN (M * ℓ)) MQ (evφ (M * ℓ) (phiOf (M * ℓ) σ) (ds (M * ℓ) s ∘ vm (M * ℓ) γ) Q) :=
    hQr'.of_le (Nat.le_add_right _ _)
  have h1 : qExpansion ((M * ℓ : ℕ) : ℝ) (cw G γ * Δ ^ m) * pB.map (algebraMap (kN (M * ℓ)) ℂ) =
      pA.map (algebraMap (kN (M * ℓ)) ℂ) := by
    rw [hpB, hpA, ← hE1, ← qExpansion_mul hanγ hQR.analyticAt]
    congr 1; rw [pow_add]; ring
  have h2 : qExpansion ((M * ℓ : ℕ) : ℝ) (cw G γ * Δ ^ m) * pB.map (phiOf (M * ℓ) σ) = pA.map (phiOf (M * ℓ) σ) := by
    rw [hpB', hpA', ← hE2, ← qExpansion_mul hanγ hQR'.analyticAt]
    congr 1; rw [pow_add]; ring
  have hpB0 : pB ≠ 0 := by
    intro h0
    have hne := hQR.qExpansion_ne_zero (by
      have : ev (M * ℓ) (vm (M * ℓ) γ) Q = cw (ev (M * ℓ) id Q) γ := by rw [cw_ev]; rfl
      rw [this]; exact cw_ne_zero hb0 γ)
    rw [← hpB, h0, map_zero] at hne
    exact hne rfl
  exact exists_of_mul_eq (algebraMap (kN (M * ℓ)) ℂ) (phiOf (M * ℓ) σ) hpB0 h1 h2

theorem rat_cw_of_mem_Gamma0_of_dvd {M ℓ : ℕ} [NeZero M] [NeZero ℓ] [NeZero (M * ℓ)] {m : ℕ} {G : ℍ → ℂ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hinv : ∀ g ∈ ΓSL M ℓ, ∀ τ : ℍ, G (g • τ) = G τ)
    (hpb : ∀ α : SL(2, ℤ), IsBoundedAtImInfty (cw G α * Δ ^ m))
    (hrat : ∀ n, ∃ r : ℚ, (qExpansion ((M * ℓ : ℕ) : ℝ) (G * Δ ^ m)).coeff n = (r : ℂ))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1) (n : ℕ) :
    ∃ r : ℚ, (qExpansion ((M * ℓ : ℕ) : ℝ) (cw G γ * Δ ^ m)).coeff n = (r : ℂ) := by
  obtain ⟨X₀, hX₀, -⟩ := exists_series_fixed_atkin hG hinv hpb hrat hγ hγℓ AlgEquiv.refl
  set x : kN (M * ℓ) := PowerSeries.coeff n X₀ with hx
  have hxξ : (x : ℂ) = (qExpansion ((M * ℓ : ℕ) : ℝ) (cw G γ * Δ ^ m)).coeff n := by
    rw [← hX₀, PowerSeries.coeff_map]; rfl
  obtain ⟨r, hr⟩ := exists_rat_of_fixed (M * ℓ) x (fun σ => by
    obtain ⟨X, hX, hX'⟩ := exists_series_fixed_atkin hG hinv hpb hrat hγ hγℓ σ
    have hy : ((PowerSeries.coeff n X : kN (M * ℓ)) : ℂ) = (qExpansion ((M * ℓ : ℕ) : ℝ) (cw G γ * Δ ^ m)).coeff n := by
      rw [← hX, PowerSeries.coeff_map]; rfl
    have hyx : PowerSeries.coeff n X = x := Subtype.ext (hy.trans hxξ.symm)
    have hφ : phiOf (M * ℓ) σ (PowerSeries.coeff n X) = (qExpansion ((M * ℓ : ℕ) : ℝ) (cw G γ * Δ ^ m)).coeff n := by
      rw [← hX', PowerSeries.coeff_map]
    rw [hyx, phiOf_apply, ← hxξ] at hφ
    exact Subtype.ext hφ)
  exact ⟨r, by rw [← hxξ, hr]⟩

theorem cardKAtkin (M ℓ : ℕ) [NeZero M] [NeZero ℓ] (m : ℕ) (G : ℍ → ℂ) (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hinv : ∀ g ∈ CongruenceSubgroup.Gamma1 M ⊓ CongruenceSubgroup.Gamma0 (M * ℓ), ∀ τ : ℍ, G (g • τ) = G τ)
    (hbd : ∀ α : SL(2, ℤ), IsBoundedAtImInfty ((fun τ => G (α • τ)) * ModularForm.discriminant ^ m))
    (hrat : ∀ n : ℕ, ∃ r : ℚ,
      (qExpansion 1 (G * ModularForm.discriminant ^ m)).coeff n = (r : ℂ))
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1) (n : ℕ) :
    ∃ r : ℚ, (qExpansion ℓ ((fun τ => G (γ • τ)) * ModularForm.discriminant ^ m)).coeff n = (r : ℂ) := by
  haveI : NeZero (M * ℓ) := NeZero.mul

  have hperG : Periodic (G ∘ ofComplex) 1 :=
    periodic_of_T_invariant fun τ => hinv _ (by simpa using T_zpow_mem_ΓSL (M := M) (ℓ := ℓ) 1) τ
  have hperγℓ : Periodic (cw G γ ∘ ofComplex) ℓ := by
    refine periodic_of_T_zpow_invariant ℓ fun τ => ?_
    simp only [cw_apply]
    have : γ • ModularGroup.T ^ (ℓ : ℤ) • τ = (γ * ModularGroup.T ^ (ℓ : ℤ) * γ⁻¹) • γ • τ := by
      simp only [mul_smul, inv_smul_smul]
    rw [this]
    exact hinv _ (conj_T_pow_mem hγ) _
  have hper1 : Periodic ((G * Δ ^ m) ∘ ofComplex) 1 :=
    periodic_mul hperG (periodic_pow periodic_disc_one m)
  have hperℓ : Periodic ((cw G γ * Δ ^ m) ∘ ofComplex) ℓ :=
    periodic_mul hperγℓ (periodic_pow (periodic_ofComplex_natCast periodic_disc_one ℓ) m)
  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (G * Δ ^ m) := hG.mul (mdifferentiable_disc.pow m)
  have hmdγ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (cw G γ * Δ ^ m) :=
    (mdifferentiable_cw hG γ).mul (mdifferentiable_disc.pow m)
  have hbd1 : IsBoundedAtImInfty (G * Δ ^ m) := by simpa [cw_one] using hbd 1
  have hratN : ∀ n, ∃ r : ℚ, (qExpansion ((M * ℓ : ℕ) : ℝ) (G * Δ ^ m)).coeff n = (r : ℂ) :=
    qExpansion_widthN_rat (M * ℓ) hmd hper1 hbd1 hrat
  have key := fun n => rat_cw_of_mem_Gamma0_of_dvd (M := M) (ℓ := ℓ) hG hinv hbd hratN hγ hγℓ n
  exact qExpansion_widthDiv_rat M ℓ hmdγ hperℓ (hbd γ) key n


end X1DiamondRational

open scoped MatrixGroups Manifold in
theorem ModularCurve.exists_ratCast_qExpansion_comp_smul_of_mem_Gamma0_of_dvd (M ℓ : ℕ) [NeZero M]
    [NeZero ℓ] (m : ℕ) (G : UpperHalfPlane → ℂ) (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hinv : ∀ g ∈ CongruenceSubgroup.Gamma1 M ⊓ CongruenceSubgroup.Gamma0 (M * ℓ),
      ∀ τ : UpperHalfPlane, G (g • τ) = G τ)
    (hbd : ∀ α : SL(2, ℤ), UpperHalfPlane.IsBoundedAtImInfty
      ((fun τ : UpperHalfPlane => G (α • τ)) * ModularForm.discriminant ^ m))
    (hrat : ∀ n : ℕ, ∃ r : ℚ,
      (UpperHalfPlane.qExpansion 1 (G * ModularForm.discriminant ^ m)).coeff n = (r : ℂ))
    (γ : SL(2, ℤ)) (hγ : γ ∈ CongruenceSubgroup.Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1) (n : ℕ) :
    ∃ r : ℚ, (UpperHalfPlane.qExpansion ℓ
      ((fun τ : UpperHalfPlane => G (γ • τ)) * ModularForm.discriminant ^ m)).coeff n = (r : ℂ) :=
  X1DiamondRational.cardKAtkin M ℓ m G hG hinv hbd hrat γ hγ hγℓ n

#print axioms ModularCurve.exists_ratCast_qExpansion_comp_smul_of_mem_Gamma0_of_dvd
