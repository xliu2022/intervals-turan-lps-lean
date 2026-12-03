/-
Even-weight rational Fourier coefficients under the Gamma0 diamond action.
Adapted from TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
Git blob a2c2f3e4cecf10f45860cd5d449ad486832e4322.
Only the complete even-weight branch is included (unused odd-branch helpers are omitted); the Galois action on actual
Fricke functions is proved by the imported GammaZeroRationalFunctions module.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GammaZeroRationalFunctions

@[expose] public section

set_option autoImplicit false

noncomputable section

open Complex UpperHalfPlane ModularForm CongruenceSubgroup Function ModularCurve
open scoped Real Manifold MatrixGroups ModularForm Topology

namespace X1DiamondRationalForms

local notation "Γ₁(" M ")" => ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))
local notation "Δ" => ModularForm.discriminant

def IsRat (q : PowerSeries ℂ) : Prop := ∀ n, ∃ r : ℚ, q.coeff n = (r : ℂ)

theorem isRat_iff_exists_map {q : PowerSeries ℂ} :
    IsRat q ↔ ∃ p : PowerSeries ℚ, p.map (algebraMap ℚ ℂ) = q := by
  constructor
  · intro h
    choose r hr using h
    exact ⟨PowerSeries.mk r, by ext n; simp [hr n]⟩
  · rintro ⟨p, rfl⟩ n
    exact ⟨PowerSeries.coeff n p, by rw [PowerSeries.coeff_map]; rfl⟩

theorem IsRat.mul {q q' : PowerSeries ℂ} (h : IsRat q) (h' : IsRat q') : IsRat (q * q') := by
  rw [isRat_iff_exists_map] at h h' ⊢
  obtain ⟨p, rfl⟩ := h
  obtain ⟨p', rfl⟩ := h'
  exact ⟨p * p', by rw [map_mul]⟩

theorem IsRat.pow {q : PowerSeries ℂ} (h : IsRat q) (n : ℕ) : IsRat (q ^ n) := by
  rw [isRat_iff_exists_map] at h ⊢
  obtain ⟨p, rfl⟩ := h
  exact ⟨p ^ n, by rw [map_pow]⟩

theorem IsRat.smul {q : PowerSeries ℂ} (h : IsRat q) (r : ℚ) : IsRat ((r : ℂ) • q) := by
  intro n
  obtain ⟨s, hs⟩ := h n
  exact ⟨r * s, by simp [hs]⟩

theorem IsRat.neg {q : PowerSeries ℂ} (h : IsRat q) : IsRat (-q) := by
  intro n
  obtain ⟨s, hs⟩ := h n
  exact ⟨-s, by simp [hs]⟩

theorem IsRat.of_mul_eq {q u p : PowerSeries ℂ} (hu : IsRat u) (hu0 : PowerSeries.constantCoeff u = 1)
    (hp : IsRat p) (h : q * u = p) : IsRat q := by
  rw [isRat_iff_exists_map] at hu hp ⊢
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨P, rfl⟩ := hp
  have hU0 : PowerSeries.constantCoeff U = 1 := by
    have : algebraMap ℚ ℂ (PowerSeries.constantCoeff U) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← hu0,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map]
    exact (algebraMap ℚ ℂ).injective (by rw [this, map_one])
  have hUunit : IsUnit U := by
    rw [PowerSeries.isUnit_iff_constantCoeff, hU0]; exact isUnit_one
  obtain ⟨v, hv⟩ := hUunit
  refine ⟨P * ↑v⁻¹, ?_⟩
  have hne : (U.map (algebraMap ℚ ℂ)) ≠ 0 := by
    intro h0
    have := congrArg (PowerSeries.coeff 0) h0
    rw [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hU0] at this
    simp at this
  apply mul_right_cancel₀ hne
  rw [h, map_mul, mul_assoc, ← map_mul, ← hv, Units.inv_mul, map_one, mul_one]

section Level

variable {M : ℕ} {k : ℤ}

theorem T_mem_Gamma1 (M : ℕ) : ModularGroup.T ∈ Gamma1 M := by
  exact X1DiamondRational.T_mem_Gamma1 M

theorem one_mem_strictPeriods (M : ℕ) : (1 : ℝ) ∈ (Γ₁(M)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (T_mem_Gamma1 M)]
  exact AddSubgroup.mem_zmultiples 1

theorem conj_mem_Gamma1 {γ A : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) (hA : A ∈ Gamma1 M) :
    γ * A * γ⁻¹ ∈ Gamma1 M := by
  have hA0 : A ∈ Gamma0 M := Gamma1_in_Gamma0 M hA
  set A₀ : Gamma0 M := ⟨A, hA0⟩
  set γ₀ : Gamma0 M := ⟨γ, hγ⟩
  have hA1 : A₀ ∈ Gamma1' M := by
    rw [Gamma1_to_Gamma0_mem]
    exact (Gamma1_mem M A).mp hA
  haveI : (Gamma1' M).Normal := by
    change ((Gamma0Map M).ker).Normal
    infer_instance
  have hconj : γ₀ * A₀ * γ₀⁻¹ ∈ Gamma1' M := Subgroup.Normal.conj_mem inferInstance A₀ hA1 γ₀
  rw [Gamma1_to_Gamma0_mem] at hconj
  rw [Gamma1_mem]
  exact hconj

theorem isBoundedAtImInfty_slash [NeZero M] (f : ModularForm Γ₁(M) k) (γ : SL(2, ℤ)) :
    IsBoundedAtImInfty ((⇑f : ℍ → ℂ) ∣[k] γ) := by
  rw [ModularForm.SL_slash, ← OnePoint.isBoundedAt_infty_iff, ← OnePoint.IsBoundedAt.smul_iff]
  apply f.bdd_at_cusps'
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z]
  exact isCusp_SL2Z_iff'.mpr ⟨γ, rfl⟩

def diamondSlash [NeZero M] (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) (f : ModularForm Γ₁(M) k) :
    ModularForm Γ₁(M) k where
  toFun := (⇑f : ℍ → ℂ) ∣[k] (γ : GL (Fin 2) ℝ)
  slash_action_eq' := by
    intro A hA
    obtain ⟨A, hA, rfl⟩ := hA
    have hconj : γ * A * γ⁻¹ ∈ Gamma1 M := conj_mem_Gamma1 hγ hA
    have hGL : (γ : GL (Fin 2) ℝ) * (A : GL (Fin 2) ℝ)
        = ((γ * A * γ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) * (γ : GL (Fin 2) ℝ) := by
      simp only [map_mul, map_inv, inv_mul_cancel_right]
    change ((⇑f : ℍ → ℂ) ∣[k] (γ : GL (Fin 2) ℝ)) ∣[k] (A : GL (Fin 2) ℝ)
      = (⇑f : ℍ → ℂ) ∣[k] (γ : GL (Fin 2) ℝ)
    rw [← SlashAction.slash_mul, hGL, SlashAction.slash_mul]
    congr 1
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hconj)
  holo' := f.holo'.slash k _
  bdd_at_cusps' := by
    intro c hc
    have hcSL : IsCusp c 𝒮ℒ := (Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z Γ₁(M)).mp hc
    have hc' : IsCusp ((γ : GL (Fin 2) ℝ) • c) Γ₁(M) := by
      rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z]
      exact hcSL.smul_of_mem ⟨γ, rfl⟩
    exact OnePoint.IsBoundedAt.smul_iff.mp (f.bdd_at_cusps' hc')

theorem coe_diamondSlash [NeZero M] (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) (f : ModularForm Γ₁(M) k) :
    (⇑(diamondSlash γ hγ f) : ℍ → ℂ) = (⇑f : ℍ → ℂ) ∣[k] γ := by
  rw [ModularForm.SL_slash]; rfl

theorem _root_.X1DiamondRationalForms.Gamma1_le_of_dvd {M' : ℕ} (h : M ∣ M') : Gamma1 M' ≤ Gamma1 M := ModularCurve.Gamma1_le_of_dvd h

theorem Gamma0_le_of_dvd {M' : ℕ} (h : M ∣ M') : Gamma0 M' ≤ Gamma0 M := by
  intro A hA
  rw [Gamma0_mem] at hA ⊢
  have := congrArg (ZMod.castHom h (ZMod M)) hA
  rwa [map_intCast, map_zero] at this

def res {M' : ℕ} (h : M ∣ M') (f : ModularForm Γ₁(M) k) : ModularForm Γ₁(M') k :=
  restrictForm (Subgroup.map_mono (Gamma1_le_of_dvd h)) f

@[scoped simp] theorem coe_res {M' : ℕ} (h : M ∣ M') (f : ModularForm Γ₁(M) k) : (⇑(res h f) : ℍ → ℂ) = f := rfl

def resSL (M : ℕ) {k : ℤ} (f : ModularForm 𝒮ℒ k) : ModularForm Γ₁(M) k :=
  restrictForm (Subgroup.map_le_range _ _) f

@[scoped simp] theorem coe_resSL (M : ℕ) {k : ℤ} (f : ModularForm 𝒮ℒ k) : (⇑(resSL M f) : ℍ → ℂ) = f := rfl

end Level

section Weight

variable {M : ℕ} [NeZero M] {k : ℤ}

theorem apply_smul (f : ModularForm Γ₁(M) k) {g : SL(2, ℤ)} (hg : g ∈ Gamma1 M) (τ : ℍ) :
    f (g • τ) = denom (g : GL (Fin 2) ℝ) τ ^ k * f τ := by
  have := SlashInvariantForm.slash_action_eqn'' f (Subgroup.mem_map_of_mem (Matrix.SpecialLinearGroup.mapGL ℝ) hg) τ
  rw [ModularGroup.sl_moeb]
  exact this

theorem disc_smul (α : SL(2, ℤ)) (τ : ℍ) :
    Δ (α • τ) = denom (α : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * Δ τ := by
  have := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant (Γ := 𝒮ℒ)
    (γ := (α : GL (Fin 2) ℝ)) ⟨α, rfl⟩ τ
  rw [CuspForm.coe_discriminant, ← ModularGroup.sl_moeb] at this
  exact this

theorem levelOne_smul {k' : ℤ} (E : ModularForm 𝒮ℒ k') (α : SL(2, ℤ)) (τ : ℍ) :
    E (α • τ) = denom (α : GL (Fin 2) ℝ) τ ^ k' * E τ := by
  have := SlashInvariantForm.slash_action_eqn'' E (Γ := 𝒮ℒ) (γ := (α : GL (Fin 2) ℝ)) ⟨α, rfl⟩ τ
  rw [← ModularGroup.sl_moeb] at this
  exact this

theorem levelOne_slash {k' : ℤ} (E : ModularForm 𝒮ℒ k') (α : SL(2, ℤ)) :
    (⇑E : ℍ → ℂ) ∣[k'] α = ⇑E := by
  rw [ModularForm.SL_slash]
  exact SlashInvariantFormClass.slash_action_eq E _ ⟨α, rfl⟩

theorem isRat_slash_mul (f : ModularForm Γ₁(M) k) (m : ℕ) {kE : ℤ} (E : ModularForm 𝒮ℒ kE)
    (hkE : k + kE = 12 * m) (hf : IsRat (qExpansion 1 f)) (hE : IsRat (qExpansion 1 E))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) :
    IsRat (qExpansion 1 (((⇑f : ℍ → ℂ) ∣[k] γ) * ⇑E)) := by

  set H : ℍ → ℂ := (⇑f : ℍ → ℂ) * ⇑E with hH
  set G : ℍ → ℂ := fun τ => H τ / (Δ τ) ^ m with hG
  have hΔ : ∀ τ : ℍ, (Δ τ) ^ m ≠ 0 := fun τ => pow_ne_zero _ (discriminant_ne_zero τ)
  have hGΔ : G * Δ ^ m = H := by
    funext τ; simp only [Pi.mul_apply, Pi.pow_apply, hG]; field_simp [hΔ τ]
  have hmdH : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) H := f.holo'.mul E.holo'
  have hmdΔ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Δ : ℍ → ℂ) := by
    rw [← CuspForm.coe_discriminant]; exact CuspForm.discriminant.holo'
  have hmdG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G := by
    intro τ
    exact (hmdH τ).div ((hmdΔ τ).pow m) (hΔ τ)

  have hcw : ∀ α : SL(2, ℤ), (fun τ => G (α • τ)) * Δ ^ m = ((⇑f : ℍ → ℂ) ∣[k] α) * ⇑E := by
    intro α
    funext τ
    have hd : denom (α : GL (Fin 2) ℝ) τ ≠ 0 := denom_ne_zero _ τ
    simp only [Pi.mul_apply, Pi.pow_apply, hG, hH]
    rw [ModularForm.SL_slash_apply, disc_smul, levelOne_smul E, ModularGroup.sl_moeb]
    have hpow : (denom (α : GL (Fin 2) ℝ) τ ^ (12 : ℤ) * Δ τ) ^ m
        = denom (α : GL (Fin 2) ℝ) τ ^ (k + kE) * (Δ τ) ^ m := by
      rw [mul_pow, ← zpow_natCast, ← zpow_mul, hkE]
    rw [hpow, zpow_add₀ hd, zpow_neg]
    field_simp [hΔ τ, zpow_ne_zero k hd, zpow_ne_zero kE hd]

  have hinv : ∀ g ∈ Gamma1 M, ∀ τ : ℍ, G (g • τ) = G τ := by
    intro g hg τ
    have h1 := congrFun (hcw g) τ
    simp only [Pi.mul_apply, Pi.pow_apply] at h1
    have h2 : ((⇑f : ℍ → ℂ) ∣[k] g) = ⇑f := by
      rw [ModularForm.SL_slash]
      exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hg)
    rw [h2] at h1
    have h3 : G τ * Δ τ ^ m = f τ * E τ := by
      have := congrFun hGΔ τ; first | exact this | simpa only [Pi.mul_apply, Pi.pow_apply] using this | (simp only [Pi.mul_apply, Pi.pow_apply] at this; exact this) | (simp only [Pi.mul_apply, Pi.pow_apply]; exact this) | (simp only [Pi.mul_apply, Pi.pow_apply] at this ⊢; exact this)
    exact mul_right_cancel₀ (hΔ τ) (h1.trans h3.symm)

  have hbd : ∀ α : SL(2, ℤ), IsBoundedAtImInfty ((fun τ => G (α • τ)) * Δ ^ m) := by
    intro α
    rw [hcw α]
    exact (isBoundedAtImInfty_slash f α).mul (ModularFormClass.bdd_at_infty E)

  have hrat : ∀ n, ∃ r : ℚ, (qExpansion 1 (G * Δ ^ m)).coeff n = (r : ℂ) := by
    rw [hGΔ, hH]
    have : qExpansion 1 ((⇑f : ℍ → ℂ) * ⇑E) = qExpansion 1 ⇑f * qExpansion 1 ⇑(resSL M E) := by
      rw [← coe_resSL M E, ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods M) f (resSL M E)]
    rw [this]
    exact hf.mul hE

  have key := ModularCurve.exists_ratCast_qExpansion_comp_smul_of_mem_Gamma0 M m G hmdG hinv hbd hrat γ hγ
  rw [hcw γ] at key
  exact key

end Weight

section Even

variable {M : ℕ} [NeZero M] {k : ℤ}

theorem isRat_E4 : IsRat (qExpansion 1 (E₄ : ℍ → ℂ)) := by
  intro n
  rw [ModularForm.E₄, EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide) n]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨-(2 * 4 / bernoulli 4) * (ArithmeticFunction.sigma 3 n : ℚ), by push_cast; ring⟩

theorem isRat_E6 : IsRat (qExpansion 1 (E₆ : ℍ → ℂ)) := by
  intro n
  rw [ModularForm.E₆, EisensteinSeries.E_qExpansion_coeff (by norm_num) (by decide) n]
  split_ifs
  · exact ⟨1, by simp⟩
  · exact ⟨-(2 * 6 / bernoulli 6) * (ArithmeticFunction.sigma 5 n : ℚ), by push_cast; ring⟩

theorem constantCoeff_E4 : PowerSeries.constantCoeff (qExpansion 1 (E₄ : ℍ → ℂ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ModularForm.E₄,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) (by decide)]

theorem constantCoeff_E6 : PowerSeries.constantCoeff (qExpansion 1 (E₆ : ℍ → ℂ)) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ModularForm.E₆,
    EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) (by decide)]

def Eaux (a b : ℕ) : ModularForm 𝒮ℒ (a * 4 + b * 6) := (E₄.pow a).mul (E₆.pow b)

theorem coe_Eaux (a b : ℕ) : (⇑(Eaux a b) : ℍ → ℂ) = (⇑E₄) ^ a * (⇑E₆) ^ b := by
  rw [Eaux, coe_mul, coe_pow, coe_pow]

theorem qExpansion_Eaux (a b : ℕ) :
    qExpansion 1 (⇑(Eaux a b)) = qExpansion 1 ⇑E₄ ^ a * qExpansion 1 ⇑E₆ ^ b := by
  rw [Eaux, coe_mul, ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

theorem isRat_Eaux (a b : ℕ) : IsRat (qExpansion 1 (⇑(Eaux a b))) := by
  rw [qExpansion_Eaux]; exact (isRat_E4.pow a).mul (isRat_E6.pow b)

theorem constantCoeff_Eaux (a b : ℕ) : PowerSeries.constantCoeff (qExpansion 1 (⇑(Eaux a b))) = 1 := by
  rw [qExpansion_Eaux, map_mul, map_pow, map_pow, constantCoeff_E4, constantCoeff_E6, one_pow, one_pow,
    one_mul]

theorem exists_weights (hk : Even k) : ∃ (m a b : ℕ), k + (a * 4 + b * 6 : ℕ) = 12 * (m : ℤ) := by
  obtain ⟨j, rfl⟩ := hk
  have hjabs : j ≤ (j.natAbs : ℤ) := Int.le_natAbs
  have hjabs' : -j ≤ (j.natAbs : ℤ) := by
    have := Int.le_natAbs (a := -j); rwa [Int.natAbs_neg] at this
  rcases Int.emod_two_eq_zero_or_one j with hpar | hpar
  ·
    set q : ℤ := j / 2 with hq
    have hjq : j = 2 * q := by omega
    have h0 : 0 ≤ 3 * (j.natAbs : ℤ) + 3 - q := by omega
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h0
    refine ⟨j.natAbs + 1, a, 0, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← ha]
    omega
  ·
    set q : ℤ := j / 2 with hq
    have hjq : j = 2 * q + 1 := by omega
    have h0 : 0 ≤ 3 * (j.natAbs : ℤ) + 1 - q := by omega
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h0
    refine ⟨j.natAbs + 1, a, 1, ?_⟩
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ← ha]
    omega

theorem isRat_slash_of_even (hk : Even k) (f : ModularForm Γ₁(M) k) (hf : IsRat (qExpansion 1 f))
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M) : IsRat (qExpansion 1 ((⇑f : ℍ → ℂ) ∣[k] γ)) := by
  obtain ⟨m, a, b, hw⟩ := exists_weights hk
  have key := isRat_slash_mul f m (Eaux a b) (by exact_mod_cast hw) hf (isRat_Eaux a b) hγ

  have hprod : qExpansion 1 (((⇑f : ℍ → ℂ) ∣[k] γ) * ⇑(Eaux a b))
      = qExpansion 1 ((⇑f : ℍ → ℂ) ∣[k] γ) * qExpansion 1 ⇑(Eaux a b) := by
    rw [← coe_diamondSlash γ hγ f, ← coe_resSL M (Eaux a b),
      ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods M) (diamondSlash γ hγ f)
        (resSL M (Eaux a b))]
  exact IsRat.of_mul_eq (isRat_Eaux a b) (constantCoeff_Eaux a b) key hprod.symm

end Even


end X1DiamondRationalForms

namespace ModularCurve

/-- The Gamma0 action preserves rational Fourier coefficients in even weight. -/
theorem exists_ratCast_qExpansion_slash_of_mem_Gamma0_of_even
    (M : ℕ) [NeZero M] {k : ℤ} (hk : Even k)
    (f : ModularForm ((Gamma1 M : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) k)
    (hf : ∀ n, ∃ r : ℚ, (qExpansion 1 f).coeff n = (r : ℂ))
    (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) (n : ℕ) :
    ∃ r : ℚ, (qExpansion 1 ((⇑f : ℍ → ℂ) ∣[k] γ)).coeff n = (r : ℂ) :=
  X1DiamondRationalForms.isRat_slash_of_even hk f hf hγ n

end ModularCurve

end
