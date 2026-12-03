/-
Copyright 2026 Anthropic, PBC. Retained upstream notices apply.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem, fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar.
This file constructs the actual modular-form maps and their quasi-inverses.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionDegeneracy

@[expose] public section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option autoImplicit false

noncomputable section

open scoped MatrixGroups ModularForm Pointwise

namespace A2K1A

open UpperHalfPlane CongruenceSubgroup ModularCurve Matrix IntermediateField HahnSeries

section Group

variable {M : ℕ} {H : Subgroup (ZMod M)ˣ} {ℓ : ℕ}

abbrev ΓtSL (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) : Subgroup SL(2, ℤ) :=
  CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ)

abbrev Γt (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) : Subgroup (GL (Fin 2) ℝ) :=
  ((ΓtSL M H ℓ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

abbrev Γb (M : ℕ) (H : Subgroup (ZMod M)ˣ) : Subgroup (GL (Fin 2) ℝ) :=
  ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))

theorem T_mem_top : ModularGroup.T ∈ ΓtSL M H ℓ := by
  refine Subgroup.mem_inf.mpr ⟨translation_mem_GammaH M H, ?_⟩
  rw [Gamma0_mem]
  simp [ModularGroup.T]

theorem one_mem_strictPeriods_top : (1 : ℝ) ∈ (Γt M H ℓ).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem T_mem_top]
  exact AddSubgroup.mem_zmultiples _

theorem one_mem_strictPeriods_bot : (1 : ℝ) ∈ (Γb M H).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (translation_mem_GammaH M H)]
  exact AddSubgroup.mem_zmultiples _

scoped instance [NeZero M] : (CohCarrier.GammaH M H).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)

scoped instance [NeZero M] [NeZero ℓ] : (ΓtSL M H ℓ).FiniteIndex := by
  haveI : NeZero (M * ℓ) := NeZero.mul
  refine Subgroup.finiteIndex_of_le (H := Gamma1 (M * ℓ)) (le_inf ?_ (Gamma1_in_Gamma0 _))
  exact (Gamma1_le_of_dvd (dvd_mul_right M ℓ)).trans (Gamma1_le_GammaH M H)

theorem top_le_bot : ΓtSL M H ℓ ≤ CohCarrier.GammaH M H := inf_le_left

theorem Γt_le_Γb : Γt M H ℓ ≤ Γb M H := Subgroup.map_mono top_le_bot

def conjMat (ℓ : ℕ) (δ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![δ 0 0, (ℓ : ℤ) * δ 0 1; δ 1 0 / ℓ, δ 1 1]

theorem det_conjMat (δ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ δ 1 0) : (conjMat ℓ δ).det = 1 := by
  obtain ⟨c, hc⟩ := h
  have hdet := Matrix.SpecialLinearGroup.det_coe δ
  rw [Matrix.det_fin_two] at hdet ⊢
  rcases eq_or_ne (ℓ : ℤ) 0 with h0 | h0
  · simp only [conjMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hc, h0, zero_mul, Int.zero_ediv,
      mul_zero, sub_zero] at hdet ⊢
    linear_combination hdet
  · have h1 : (ℓ : ℤ) * c / ℓ = c := by rw [mul_comm]; exact Int.mul_ediv_cancel c h0
    simp only [conjMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, hc, h1] at hdet ⊢
    linear_combination hdet

def conjSL (δ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ δ 1 0) : SL(2, ℤ) := ⟨conjMat ℓ δ, det_conjMat δ h⟩

@[scoped simp] theorem conjSL_apply_00 (δ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ δ 1 0) : conjSL δ h 0 0 = δ 0 0 := rfl
@[scoped simp] theorem conjSL_apply_01 (δ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ δ 1 0) :
    conjSL δ h 0 1 = (ℓ : ℤ) * δ 0 1 := rfl
@[scoped simp] theorem conjSL_apply_10 (δ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ δ 1 0) :
    conjSL δ h 1 0 = δ 1 0 / ℓ := rfl
@[scoped simp] theorem conjSL_apply_11 (δ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ δ 1 0) : conjSL δ h 1 1 = δ 1 1 := rfl

theorem dvd_of_mem_Gamma0_mul {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma0 (M * ℓ)) : (ℓ : ℤ) ∣ δ 1 0 := by
  rw [Gamma0_mem] at hδ
  have : ((M * ℓ : ℕ) : ℤ) ∣ δ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hδ
  exact (show (ℓ : ℤ) ∣ ((M * ℓ : ℕ) : ℤ) from ⟨M, by push_cast; ring⟩).trans this

theorem conjSL_mem_Gamma0 {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma0 (M * ℓ)) (hℓ : ℓ ≠ 0) :
    conjSL δ (dvd_of_mem_Gamma0_mul hδ) ∈ Gamma0 M := by
  rw [Gamma0_mem]
  have hd : ((M * ℓ : ℕ) : ℤ) ∣ δ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ)
  obtain ⟨c, hc⟩ := hd
  have hℓ' : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ
  have : (conjSL δ (dvd_of_mem_Gamma0_mul hδ)) 1 0 = M * c := by
    show δ 1 0 / ℓ = M * c
    rw [hc]; push_cast
    rw [show (M : ℤ) * ℓ * c = ℓ * (M * c) by ring]
    exact Int.mul_ediv_cancel_left _ hℓ'
  rw [this]; push_cast
  simp

theorem conjSL_apply_10_eq {δ : SL(2, ℤ)} (hδ : δ ∈ Gamma0 (M * ℓ)) (hℓ : ℓ ≠ 0) :
    ∃ c : ℤ, (conjSL δ (dvd_of_mem_Gamma0_mul hδ)) 1 0 = M * c := by
  have hd : ((M * ℓ : ℕ) : ℤ) ∣ δ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hδ)
  obtain ⟨c, hc⟩ := hd
  have hℓ' : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ
  refine ⟨c, ?_⟩
  show δ 1 0 / ℓ = M * c
  rw [hc]; push_cast
  rw [show (M : ℤ) * ℓ * c = ℓ * (M * c) by ring]
  exact Int.mul_ediv_cancel_left _ hℓ'

theorem conjSL_mem_GammaH {δ : SL(2, ℤ)} (hδH : δ ∈ CohCarrier.GammaH M H)
    (hδ : δ ∈ Gamma0 (M * ℓ)) (hℓ : ℓ ≠ 0) :
    conjSL δ (dvd_of_mem_Gamma0_mul hδ) ∈ CohCarrier.GammaH M H := by
  rw [CohCarrier.mem_GammaH_iff] at hδH ⊢
  obtain ⟨hδ0, hH⟩ := hδH
  refine ⟨conjSL_mem_Gamma0 hδ hℓ, ?_⟩
  convert hH using 1
  rfl

theorem heckeDiag_mul_mul_inv {δ : SL(2, ℤ)} (h : (ℓ : ℤ) ∣ δ 1 0) (hℓ : ℓ ≠ 0) :
    ModularForm.heckeDiagMatrix ℓ * Matrix.SpecialLinearGroup.mapGL ℝ δ *
        (ModularForm.heckeDiagMatrix ℓ)⁻¹ =
      Matrix.SpecialLinearGroup.mapGL ℝ (conjSL δ h) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  obtain ⟨c, hc⟩ := h
  have hℓ' : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ
  have h10 : (conjSL δ ⟨c, hc⟩ : SL(2, ℤ)) 1 0 = c := by
    show δ 1 0 / ℓ = c
    rw [hc]; exact Int.mul_ediv_cancel_left _ hℓ'
  simp only [Matrix.GeneralLinearGroup.coe_mul, ModularForm.val_heckeDiagMatrix hℓ]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, hc] <;> ring

theorem conj_apply_10 (γ z : SL(2, ℤ)) :
    (γ * z * γ⁻¹) 1 0 = γ 1 0 * z 0 0 * γ 1 1 + γ 1 1 * z 1 0 * γ 1 1
      - γ 1 0 * z 0 1 * γ 1 0 - γ 1 1 * z 1 1 * γ 1 0 := by
  rw [Matrix.SpecialLinearGroup.SL2_inv_expl γ]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

variable (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1)

abbrev alGL (γ : SL(2, ℤ)) (ℓ : ℕ) : GL (Fin 2) ℝ :=
  Matrix.SpecialLinearGroup.mapGL ℝ γ * ModularForm.heckeDiagMatrix ℓ

include hγ hγℓ in

theorem alConj_mem {δ : SL(2, ℤ)} (hδH : δ ∈ CohCarrier.GammaH M H) (hδ : δ ∈ Gamma0 (M * ℓ))
    (hℓ : ℓ ≠ 0) : γ * conjSL δ (dvd_of_mem_Gamma0_mul hδ) * γ⁻¹ ∈ ΓtSL M H ℓ := by
  refine Subgroup.mem_inf.mpr ⟨?_, ?_⟩
  · exact CohCarrier.conj_mem_GammaH M H ⟨γ, hγ⟩ ⟨_, conjSL_mem_GammaH hδH hδ hℓ⟩
  · rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, conj_apply_10]
    obtain ⟨r, hr⟩ : (M : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
    obtain ⟨s, hs⟩ := hγℓ
    obtain ⟨c, hc⟩ := conjSL_apply_10_eq (M := M) hδ hℓ
    rw [hc, conjSL_apply_00, conjSL_apply_01, conjSL_apply_11, hr, hs]
    exact ⟨r * δ 0 0 * s + s * c * ℓ * s - r * δ 0 1 * M * r - s * δ 1 1 * r, by push_cast; ring⟩

include hγ hγℓ in

theorem le_conj_al (hℓ : ℓ ≠ 0) :
    Γt M H ℓ ≤ ConjAct.toConjAct (alGL γ ℓ)⁻¹ • Γt M H ℓ := by
  rintro x ⟨δ, hδ, rfl⟩
  obtain ⟨hδH, hδ0⟩ := Subgroup.mem_inf.mp hδ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  refine ⟨_, alConj_mem γ hγ hγℓ hδH hδ0 hℓ, ?_⟩
  rw [map_mul, map_mul, map_inv, ← heckeDiag_mul_mul_inv (dvd_of_mem_Gamma0_mul hδ0) hℓ]
  simp only [alGL, _root_.mul_inv_rev, mul_assoc]

variable {k : ℤ} [NeZero ℓ]

def alForm (f : ModularForm (Γt M H ℓ) k) : ModularForm (Γt M H ℓ) k :=
  ((ℓ : ℂ) ^ (k - 1))⁻¹ •
    restrictForm (le_conj_al γ hγ hγℓ (NeZero.ne ℓ)) (ModularForm.translate f (alGL γ ℓ))

theorem alForm_apply (f : ModularForm (Γt M H ℓ) k) (τ : ℍ) :
    alForm γ hγ hγℓ f τ = (⇑f ∣[k] γ) (ModularForm.heckeDiagMatrix ℓ • τ) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  show ((ℓ : ℂ) ^ (k - 1))⁻¹ • ((⇑f ∣[k] alGL γ ℓ) τ) = _
  rw [alGL, SlashAction.slash_mul, ModularForm.slash_heckeDiagMatrix_apply k (NeZero.ne ℓ),
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ hℓ), one_mul]
  rfl

theorem coe_alForm (f : ModularForm (Γt M H ℓ) k) :
    ⇑(alForm γ hγ hγℓ f) = fun τ => (⇑f ∣[k] γ) (ModularForm.heckeDiagMatrix ℓ • τ) :=
  funext (alForm_apply γ hγ hγℓ f)

theorem alForm_mul_apply {k₁ k₂ : ℤ} (f : ModularForm (Γt M H ℓ) k₁) (g : ModularForm (Γt M H ℓ) k₂) :
    ⇑(alForm γ hγ hγℓ (f.mul g)) = ⇑(alForm γ hγ hγℓ f) * ⇑(alForm γ hγ hγℓ g) := by
  funext τ
  simp only [coe_alForm, Pi.mul_apply, ModularForm.coe_mul, ModularForm.mul_slash_SL2]

theorem alForm_add (f g : ModularForm (Γt M H ℓ) k) :
    alForm γ hγ hγℓ (f + g) = alForm γ hγ hγℓ f + alForm γ hγ hγℓ g := by
  ext τ
  simp only [alForm_apply, ModularForm.coe_add, SlashAction.add_slash, Pi.add_apply,
    ModularForm.add_apply]

theorem alForm_smul (c : ℂ) (f : ModularForm (Γt M H ℓ) k) :
    ⇑(alForm γ hγ hγℓ (c • f)) = c • ⇑(alForm γ hγ hγℓ f) := by
  funext τ
  simp only [coe_alForm, ModularForm.IsGLPos.coe_smul, ModularForm.SL_smul_slash, Pi.smul_apply]

theorem alForm_neg (f : ModularForm (Γt M H ℓ) k) :
    ⇑(alForm γ hγ hγℓ (-f)) = -⇑(alForm γ hγ hγℓ f) := by
  funext τ
  simp only [coe_alForm, ModularForm.coe_neg, SlashAction.neg_slash, Pi.neg_apply]

theorem alForm_zero : alForm γ hγ hγℓ (0 : ModularForm (Γt M H ℓ) k) = 0 := by
  ext τ; simp [alForm_apply]

theorem alForm_one : alForm γ hγ hγℓ (1 : ModularForm (Γt M H ℓ) 0) = 1 := by
  ext τ
  simp only [alForm_apply, ModularForm.one_coe_eq_one]
  rw [ModularForm.is_invariant_one γ]
  rfl

end Group

structure ALData (M ℓ : ℕ) where

  y : ℤ

  w₀ : ℤ
  rel : (ℓ : ℤ) * w₀ - M * y = 1

theorem nonempty_alData {M ℓ : ℕ} (h : Nat.Coprime ℓ M) : Nonempty (ALData M ℓ) := by
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr h
  exact ⟨⟨-v, u, by linear_combination huv⟩⟩

namespace ALData

variable {M ℓ : ℕ} (d : ALData M ℓ)

def γ₁ : SL(2, ℤ) :=
  ⟨!![1, d.y; (M : ℤ), (ℓ : ℤ) * d.w₀], by rw [Matrix.det_fin_two_of]; linear_combination d.rel⟩

def γ₁' : SL(2, ℤ) :=
  ⟨!![d.w₀, -d.y; -(M : ℤ), (ℓ : ℤ)], by rw [Matrix.det_fin_two_of]; linear_combination d.rel⟩

def γ₄ : SL(2, ℤ) :=
  ⟨!![(ℓ : ℤ), d.y; (M : ℤ), d.w₀], by rw [Matrix.det_fin_two_of]; linear_combination d.rel⟩

@[scoped simp] theorem γ₁_00 : d.γ₁ 0 0 = 1 := rfl
@[scoped simp] theorem γ₁_01 : d.γ₁ 0 1 = d.y := rfl
@[scoped simp] theorem γ₁_10 : d.γ₁ 1 0 = M := rfl
@[scoped simp] theorem γ₁_11 : d.γ₁ 1 1 = (ℓ : ℤ) * d.w₀ := rfl
@[scoped simp] theorem γ₁'_00 : d.γ₁' 0 0 = d.w₀ := rfl
@[scoped simp] theorem γ₁'_01 : d.γ₁' 0 1 = -d.y := rfl
@[scoped simp] theorem γ₁'_10 : d.γ₁' 1 0 = -(M : ℤ) := rfl
@[scoped simp] theorem γ₁'_11 : d.γ₁' 1 1 = ℓ := rfl
@[scoped simp] theorem γ₄_00 : d.γ₄ 0 0 = ℓ := rfl
@[scoped simp] theorem γ₄_01 : d.γ₄ 0 1 = d.y := rfl
@[scoped simp] theorem γ₄_10 : d.γ₄ 1 0 = M := rfl
@[scoped simp] theorem γ₄_11 : d.γ₄ 1 1 = d.w₀ := rfl

theorem γ₁_mem_Gamma0 : d.γ₁ ∈ Gamma0 M := by rw [Gamma0_mem, γ₁_10]; simp
theorem γ₁'_mem_Gamma0 : d.γ₁' ∈ Gamma0 M := by rw [Gamma0_mem, γ₁'_10]; simp
theorem γ₄_mem_Gamma0 : d.γ₄ ∈ Gamma0 M := by rw [Gamma0_mem, γ₄_10]; simp

theorem γ₁_mem_Gamma1 : d.γ₁ ∈ Gamma1 M := by
  rw [Gamma1_mem, γ₁_00, γ₁_11, γ₁_10]
  refine ⟨by simp, ?_, by simp⟩
  have := congrArg (Int.cast : ℤ → ZMod M) d.rel
  push_cast at this ⊢
  rw [ZMod.natCast_self, zero_mul, sub_zero] at this
  exact this

theorem dvd_γ₁ : (ℓ : ℤ) ∣ d.γ₁ 1 1 := ⟨d.w₀, rfl⟩
theorem dvd_γ₁' : (ℓ : ℤ) ∣ d.γ₁' 1 1 := ⟨1, by simp⟩

theorem γ₄_00_zmod : ((d.γ₄ 0 0 : ℤ) : ZMod M) = (ℓ : ZMod M) := by simp

theorem rel_real : (ℓ : ℝ) * d.w₀ - M * d.y = 1 := by exact_mod_cast d.rel

theorem alGL_γ₁_mul (hℓ : ℓ ≠ 0) :
    alGL d.γ₁ ℓ * alGL d.γ₁' ℓ = ModularForm.heckeDiagMatrix ℓ * ModularForm.heckeMatrix ℓ 0 := by
  have hrel := d.rel_real
  apply Units.ext
  ext i j
  simp only [alGL, Units.val_mul, ModularForm.val_heckeDiagMatrix hℓ, ModularForm.val_heckeMatrix hℓ]
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, γ₁, γ₁']; linear_combination (ℓ : ℝ) * hrel
  · simp [Matrix.mul_apply, Fin.sum_univ_two, γ₁, γ₁']; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, γ₁, γ₁']; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, γ₁, γ₁']; linear_combination (ℓ : ℝ) * hrel

theorem alGL_γ₁'_mul (hℓ : ℓ ≠ 0) :
    alGL d.γ₁' ℓ * alGL d.γ₁ ℓ = ModularForm.heckeDiagMatrix ℓ * ModularForm.heckeMatrix ℓ 0 := by
  have hrel := d.rel_real
  apply Units.ext
  ext i j
  simp only [alGL, Units.val_mul, ModularForm.val_heckeDiagMatrix hℓ, ModularForm.val_heckeMatrix hℓ]
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Fin.sum_univ_two, γ₁, γ₁']; linear_combination (ℓ : ℝ) * hrel
  · simp [Matrix.mul_apply, Fin.sum_univ_two, γ₁, γ₁']; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, γ₁, γ₁']; ring
  · simp [Matrix.mul_apply, Fin.sum_univ_two, γ₁, γ₁']; linear_combination (ℓ : ℝ) * hrel

theorem heckeDiag_mul_alGL_γ₁ (hℓ : ℓ ≠ 0) :
    ModularForm.heckeDiagMatrix ℓ * alGL d.γ₁ ℓ =
      ModularForm.heckeDiagMatrix ℓ * ModularForm.heckeMatrix ℓ 0 *
        Matrix.SpecialLinearGroup.mapGL ℝ d.γ₄ := by
  apply Units.ext
  ext i j
  simp only [alGL, Units.val_mul, ModularForm.val_heckeDiagMatrix hℓ, ModularForm.val_heckeMatrix hℓ]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, γ₁, γ₄]
  ring

end ALData
open scoped ALData

section Compose

variable {M : ℕ} {H : Subgroup (ZMod M)ˣ} {ℓ : ℕ} [NeZero ℓ] {k : ℤ}

theorem heckeDiag_smul_heckeMatrix_smul (τ : ℍ) :
    ModularForm.heckeDiagMatrix ℓ • (ModularForm.heckeMatrix ℓ 0 • τ) = τ := by
  apply UpperHalfPlane.ext
  rw [ModularForm.coe_heckeDiagMatrix_smul (NeZero.ne ℓ), ModularForm.coe_heckeMatrix_smul (NeZero.ne ℓ) 0]
  have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  field_simp
  push_cast
  ring

theorem slash_diag_diag (k : ℤ) (F : ℍ → ℂ) :
    F ∣[k] (ModularForm.heckeDiagMatrix ℓ * ModularForm.heckeMatrix ℓ 0) = ((ℓ : ℂ) ^ (k - 2)) • F := by
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  funext τ
  rw [SlashAction.slash_mul, ModularForm.slash_heckeMatrix_apply k (NeZero.ne ℓ) 0,
    ModularForm.slash_heckeDiagMatrix_apply k (NeZero.ne ℓ), heckeDiag_smul_heckeMatrix_smul,
    Pi.smul_apply, smul_eq_mul, show k - 2 = (k - 1) + (-1) by ring, zpow_add₀ hℓ, _root_.zpow_neg_one]
  ring

theorem real_smul_slash (k : ℤ) (r : ℝ) (F : ℍ → ℂ) (g : GL (Fin 2) ℝ) :
    ((r : ℂ) • F) ∣[k] g = (r : ℂ) • (F ∣[k] g) := by
  rw [ModularForm.smul_slash, UpperHalfPlane.σ_ofReal]

omit [NeZero ℓ] in
theorem inv_pow_eq_real (k : ℤ) : ((ℓ : ℂ) ^ (k - 1))⁻¹ = ((((ℓ : ℝ) ^ (k - 1))⁻¹ : ℝ) : ℂ) := by
  push_cast; rfl

variable (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1)

theorem coe_alForm_eq_smul_slash (f : ModularForm (Γt M H ℓ) k) :
    ⇑(alForm γ hγ hγℓ f) = ((ℓ : ℂ) ^ (k - 1))⁻¹ • (⇑f ∣[k] alGL γ ℓ) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  funext τ
  rw [alForm_apply, Pi.smul_apply, SlashAction.slash_mul,
    ModularForm.slash_heckeDiagMatrix_apply k (NeZero.ne ℓ), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero _ hℓ), one_mul]
  rfl

theorem alForm_alForm_of_mul_eq (γ' : SL(2, ℤ)) (hγ' : γ' ∈ Gamma0 M) (hγ'ℓ : (ℓ : ℤ) ∣ γ' 1 1)
    (hmul : alGL γ ℓ * alGL γ' ℓ = ModularForm.heckeDiagMatrix ℓ * ModularForm.heckeMatrix ℓ 0)
    (f : ModularForm (Γt M H ℓ) k) :
    ⇑(alForm γ' hγ' hγ'ℓ (alForm γ hγ hγℓ f)) = ((ℓ : ℂ) ^ k)⁻¹ • ⇑f := by
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  rw [coe_alForm_eq_smul_slash, coe_alForm_eq_smul_slash, inv_pow_eq_real, real_smul_slash,
    ← SlashAction.slash_mul, hmul, slash_diag_diag, smul_smul, smul_smul, ← inv_pow_eq_real]
  congr 1
  rw [← _root_.zpow_neg, ← zpow_add₀ hℓ, ← zpow_add₀ hℓ, ← _root_.zpow_neg]
  congr 1; ring

variable (d : ALData M ℓ)

theorem alForm_γ₁'_alForm_γ₁ (f : ModularForm (Γt M H ℓ) k) :
    ⇑(alForm d.γ₁' d.γ₁'_mem_Gamma0 d.dvd_γ₁' (alForm d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ f)) =
      ((ℓ : ℂ) ^ k)⁻¹ • ⇑f :=
  alForm_alForm_of_mul_eq _ _ _ _ _ _ (d.alGL_γ₁_mul (NeZero.ne ℓ)) f

theorem alForm_γ₁_alForm_γ₁' (f : ModularForm (Γt M H ℓ) k) :
    ⇑(alForm d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ (alForm d.γ₁' d.γ₁'_mem_Gamma0 d.dvd_γ₁' f)) =
      ((ℓ : ℂ) ^ k)⁻¹ • ⇑f :=
  alForm_alForm_of_mul_eq _ _ _ _ _ _ (d.alGL_γ₁'_mul (NeZero.ne ℓ)) f

theorem top_le_conj_bot :
    Γt M H ℓ ≤ ConjAct.toConjAct (ModularForm.heckeDiagMatrix ℓ)⁻¹ • Γb M H := by
  rintro x ⟨δ, hδ, rfl⟩
  obtain ⟨hδH, hδ0⟩ := Subgroup.mem_inf.mp hδ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  exact ⟨_, conjSL_mem_GammaH hδH hδ0 (NeZero.ne ℓ),
    (heckeDiag_mul_mul_inv (dvd_of_mem_Gamma0_mul hδ0) (NeZero.ne ℓ)).symm⟩

def levelRaise (f : ModularForm (Γb M H) k) : ModularForm (Γt M H ℓ) k :=
  ((ℓ : ℂ) ^ (k - 1))⁻¹ •
    restrictForm top_le_conj_bot (ModularForm.translate f (ModularForm.heckeDiagMatrix ℓ))

theorem levelRaise_apply (f : ModularForm (Γb M H) k) (τ : ℍ) :
    levelRaise (ℓ := ℓ) f τ = f (ModularForm.heckeDiagMatrix ℓ • τ) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  show ((ℓ : ℂ) ^ (k - 1))⁻¹ • ((⇑f ∣[k] ModularForm.heckeDiagMatrix ℓ) τ) = _
  rw [ModularForm.slash_heckeDiagMatrix_apply k (NeZero.ne ℓ), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero _ hℓ), one_mul]

theorem coe_levelRaise (f : ModularForm (Γb M H) k) :
    ⇑(levelRaise (ℓ := ℓ) f) = fun τ => f (ModularForm.heckeDiagMatrix ℓ • τ) :=
  funext (levelRaise_apply f)

theorem coe_levelRaise_eq_smul_slash (f : ModularForm (Γb M H) k) :
    ⇑(levelRaise (ℓ := ℓ) f) = ((ℓ : ℂ) ^ (k - 1))⁻¹ • (⇑f ∣[k] ModularForm.heckeDiagMatrix ℓ) := rfl

theorem alForm_γ₁_levelRaise (f : ModularForm (Γb M H) k) :
    ⇑(alForm d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ (levelRaise f)) = ((ℓ : ℂ) ^ k)⁻¹ • (⇑f ∣[k] d.γ₄) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  rw [coe_alForm_eq_smul_slash, coe_levelRaise_eq_smul_slash, inv_pow_eq_real, real_smul_slash,
    ← SlashAction.slash_mul, d.heckeDiag_mul_alGL_γ₁ (NeZero.ne ℓ), SlashAction.slash_mul,
    slash_diag_diag, ModularForm.smul_slash, smul_smul, smul_smul, ← inv_pow_eq_real, ModularForm.SL_slash]
  have hσ : UpperHalfPlane.σ (Matrix.SpecialLinearGroup.mapGL ℝ d.γ₄) ((ℓ : ℂ) ^ (k - 2)) =
      (ℓ : ℂ) ^ (k - 2) := by
    have : ((ℓ : ℂ) ^ (k - 2)) = (((ℓ : ℝ) ^ (k - 2) : ℝ) : ℂ) := by push_cast; rfl
    rw [this, UpperHalfPlane.σ_ofReal]
  rw [hσ]
  congr 1
  · rw [← _root_.zpow_neg, ← zpow_add₀ hℓ, ← zpow_add₀ hℓ, ← _root_.zpow_neg]
    congr 1; ring

theorem alForm_γ₁_restrict (f : ModularForm (Γb M H) k) :
    ⇑(alForm d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ (restrictForm Γt_le_Γb f)) = ⇑(levelRaise (ℓ := ℓ) f) := by
  rw [coe_alForm, coe_levelRaise]
  have : (⇑(restrictForm Γt_le_Γb f : ModularForm (Γt M H ℓ) k) ∣[k] d.γ₁) = ⇑f := by
    rw [ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _
      (Subgroup.mem_map_of_mem _ (Gamma1_le_GammaH M H d.γ₁_mem_Gamma1))
  rw [this]

end Compose

end A2K1A

#print axioms A2K1A.alForm_γ₁_restrict
#print axioms A2K1A.alForm_γ₁_levelRaise
#print axioms A2K1A.alForm_γ₁_alForm_γ₁'
