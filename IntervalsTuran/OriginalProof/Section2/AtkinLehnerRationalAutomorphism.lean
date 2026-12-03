/-
Copyright 2026 Anthropic, PBC. Retained upstream notices apply.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem, fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_exists_algEquiv_atkinLehner_heckeAlphaHBar_heckeBetaHBar.
The rational-field automorphism is constructed on actual modular-form ratios.
-/
module
public import IntervalsTuran.OriginalProof.Section2.AtkinLehnerForms
public import IntervalsTuran.OriginalProof.Section2.AtkinLehnerIntegralFourier

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open scoped MatrixGroups ModularForm Pointwise
namespace A2K1A
open UpperHalfPlane CongruenceSubgroup ModularCurve Matrix IntermediateField HahnSeries
open scoped ALData
section QExp

variable {M : ℕ} {H : Subgroup (ZMod M)ˣ} {ℓ : ℕ}

def qC (F : ℍ → ℂ) : LaurentSeries ℂ := ofPowerSeries ℤ ℂ (qExpansion 1 F)

theorem qC_mul {k₁ k₂ : ℤ} (f : ModularForm (Γt M H ℓ) k₁) (g : ModularForm (Γt M H ℓ) k₂) :
    qC (⇑f * ⇑g) = qC f * qC g := by
  rw [qC, qC, qC, ← map_mul, ← ModularForm.coe_mul,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_top]

theorem qC_add {k : ℤ} (f g : ModularForm (Γt M H ℓ) k) : qC (⇑f + ⇑g) = qC f + qC g := by
  rw [qC, qC, qC, ← map_add, ModularForm.qExpansion_add one_pos one_mem_strictPeriods_top f g]

theorem qC_smul {k : ℤ} (c : ℂ) (f : ModularForm (Γt M H ℓ) k) : qC (c • ⇑f) = HahnSeries.C c * qC f := by
  rw [qC, qC, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_top c f,
    ← HahnSeries.ofPowerSeries_C, ← map_mul, PowerSeries.smul_eq_C_mul]

theorem qC_neg {k : ℤ} (f : ModularForm (Γt M H ℓ) k) : qC (-⇑f) = -qC f := by
  rw [qC, qC, ModularForm.qExpansion_neg one_pos one_mem_strictPeriods_top f, map_neg]

theorem qC_eq_zero_iff {k : ℤ} (f : ModularForm (Γt M H ℓ) k) : qC f = 0 ↔ f = 0 := by
  rw [qC, ← ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_top f]
  exact map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective

theorem qC_eq_zero_iff_bot {k : ℤ} (f : ModularForm (Γb M H) k) : qC f = 0 ↔ f = 0 := by
  rw [qC, ← ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_bot f]
  exact map_eq_zero_iff _ HahnSeries.ofPowerSeries_injective

theorem qC_zero : qC (0 : ℍ → ℂ) = 0 := by rw [qC, qExpansion_zero, map_zero]

theorem qC_one : qC (1 : ℍ → ℂ) = 1 := by rw [qC, qExpansion_one, map_one]

abbrev ιC : LaurentSeries ℚ →+* LaurentSeries ℂ := coeffMap (algebraMap ℚ ℂ)

theorem ιC_injective : Function.Injective ιC :=
  RingHom.injective _

theorem ιC_intSeriesC {F : ℍ → ℂ} {p : PowerSeries ℤ} (h : IsIntegralQExp F p) :
    ιC (intSeriesC ℚ p) = qC F := by
  rw [qC, ← h]
  ext n
  simp only [intSeriesC, coeffMap_coeff, PowerSeries.coeff_coe]
  split_ifs
  · exact map_zero _
  · simp [PowerSeries.coeff_map]

theorem ιC_C (c : ℚ) : ιC (HahnSeries.C c) = HahnSeries.C (c : ℂ) := by
  rw [ιC, coeffMap]
  ext n
  simp

theorem qC_ιC_ne_zero {k : ℤ} {g : ModularForm (Γt M H ℓ) k} {pg : PowerSeries ℤ} (hg : IsIntegralQExp g pg)
    (hg0 : intSeriesC ℚ pg ≠ 0) : qC g ≠ 0 := by
  rw [← ιC_intSeriesC hg]
  exact (map_ne_zero_iff _ ιC_injective).mpr hg0

theorem ne_zero_of_intSeriesC_ne_zero {k : ℤ} {g : ModularForm (Γt M H ℓ) k} {pg : PowerSeries ℤ}
    (hg : IsIntegralQExp g pg) (hg0 : intSeriesC ℚ pg ≠ 0) : g ≠ 0 :=
  fun h => qC_ιC_ne_zero hg hg0 ((qC_eq_zero_iff g).mpr h)

theorem intSeriesC_add' {K : Type*} [Field K] (p p' : PowerSeries ℤ) :
    intSeriesC K (p + p') = intSeriesC K p + intSeriesC K p' := by
  simp [intSeriesC]

theorem intSeriesC_neg' {K : Type*} [Field K] (p : PowerSeries ℤ) :
    intSeriesC K (-p) = -intSeriesC K p := by
  simp [intSeriesC]

theorem intSeriesC_C_mul (K : Type*) [Field K] (n : ℤ) (p : PowerSeries ℤ) :
    intSeriesC K (PowerSeries.C n * p) = HahnSeries.C (n : K) * intSeriesC K p := by
  rw [intSeriesC_mul, intSeriesC, PowerSeries.map_C, HahnSeries.ofPowerSeries_C, eq_intCast]

section RatioGen

variable {Γ : Subgroup SL(2, ℤ)}
  (hΓ : (1 : ℝ) ∈ ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods)

include hΓ

theorem mul_mem_ratios {a b : LaurentSeries ℚ} (ha : a ∈ intFormRatiosC ℚ Γ) (hb : b ∈ intFormRatiosC ℚ Γ) :
    a * b ∈ intFormRatiosC ℚ Γ := by
  obtain ⟨k₁, f₁, g₁, pf₁, pg₁, hf₁, hg₁, hg₁0, rfl⟩ := ha
  obtain ⟨k₂, f₂, g₂, pf₂, pg₂, hf₂, hg₂, hg₂0, rfl⟩ := hb
  refine ⟨k₁ + k₂, f₁.mul f₂, g₁.mul g₂, pf₁ * pf₂, pg₁ * pg₂, ?_, ?_, ?_, ?_⟩
  · rw [IsIntegralQExp, map_mul, hf₁, hf₂, ModularForm.coe_mul]
    exact (ModularForm.qExpansion_mul_coe one_pos hΓ f₁ f₂).symm
  · rw [IsIntegralQExp, map_mul, hg₁, hg₂, ModularForm.coe_mul]
    exact (ModularForm.qExpansion_mul_coe one_pos hΓ g₁ g₂).symm
  · rw [intSeriesC_mul]; exact mul_ne_zero hg₁0 hg₂0
  · rw [intSeriesC_mul, intSeriesC_mul, div_mul_div_comm]

theorem add_mem_ratios {a b : LaurentSeries ℚ} (ha : a ∈ intFormRatiosC ℚ Γ) (hb : b ∈ intFormRatiosC ℚ Γ) :
    a + b ∈ intFormRatiosC ℚ Γ := by
  obtain ⟨k₁, f₁, g₁, pf₁, pg₁, hf₁, hg₁, hg₁0, rfl⟩ := ha
  obtain ⟨k₂, f₂, g₂, pf₂, pg₂, hf₂, hg₂, hg₂0, rfl⟩ := hb
  refine ⟨k₁ + k₂, f₁.mul g₂ + (g₁.mul f₂), g₁.mul g₂, pf₁ * pg₂ + pg₁ * pf₂, pg₁ * pg₂, ?_, ?_, ?_, ?_⟩
  · rw [IsIntegralQExp, map_add, map_mul, map_mul, hf₁, hf₂, hg₁, hg₂, ModularForm.coe_add,
      ModularForm.qExpansion_add one_pos hΓ, ModularForm.coe_mul, ModularForm.coe_mul,
      ModularForm.qExpansion_mul_coe one_pos hΓ, ModularForm.qExpansion_mul_coe one_pos hΓ]
  · rw [IsIntegralQExp, map_mul, hg₁, hg₂, ModularForm.coe_mul]
    exact (ModularForm.qExpansion_mul_coe one_pos hΓ g₁ g₂).symm
  · rw [intSeriesC_mul]; exact mul_ne_zero hg₁0 hg₂0
  · rw [intSeriesC_add', intSeriesC_mul, intSeriesC_mul, intSeriesC_mul, div_add_div _ _ hg₁0 hg₂0]

theorem neg_mem_ratios {a : LaurentSeries ℚ} (ha : a ∈ intFormRatiosC ℚ Γ) : -a ∈ intFormRatiosC ℚ Γ := by
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩ := ha
  refine ⟨k, -f, g, -pf, pg, ?_, hg, hg0, ?_⟩
  · rw [IsIntegralQExp, map_neg, hf, ModularForm.coe_neg]
    exact (ModularForm.qExpansion_neg one_pos hΓ f).symm
  · rw [intSeriesC_neg', neg_div]

omit hΓ in
theorem inv_mem_ratios {a : LaurentSeries ℚ} (ha : a ∈ intFormRatiosC ℚ Γ) : a⁻¹ ∈ intFormRatiosC ℚ Γ := by
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩ := ha
  by_cases hf0 : intSeriesC ℚ pf = 0
  · rw [hf0, zero_div, _root_.inv_zero, ← zero_div (intSeriesC ℚ pg), ← hf0]
    exact ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩
  · refine ⟨k, g, f, pg, pf, hg, hf, hf0, ?_⟩
    rw [inv_div]

omit hΓ in
theorem coe_const_eq_smul_one (c : ℂ) :
    ((ModularForm.const c : ModularForm ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) 0) : ℍ → ℂ) =
      c • ((1 : ModularForm ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) 0) : ℍ → ℂ) := by
  funext z
  rw [Pi.smul_apply, ModularForm.const_apply, ModularForm.one_coe_eq_one, Pi.one_apply, smul_eq_mul,
    mul_one]

theorem isIntegralQExp_const (n : ℤ) :
    IsIntegralQExp ((ModularForm.const (n : ℂ) :
      ModularForm ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) 0) : ℍ → ℂ) (PowerSeries.C n) := by
  rw [IsIntegralQExp, PowerSeries.map_C, coe_const_eq_smul_one,
    ModularForm.qExpansion_smul one_pos hΓ, ModularForm.qExpansion_one,
    PowerSeries.smul_eq_C_mul, mul_one, eq_intCast]

theorem algebraMap_mem_ratios (c : ℚ) : algebraMap ℚ (LaurentSeries ℚ) c ∈ intFormRatiosC ℚ Γ := by
  have hden : ((c.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  refine ⟨0, ModularForm.const (c.num : ℂ), ModularForm.const (c.den : ℂ),
    PowerSeries.C (c.num : ℤ), PowerSeries.C (c.den : ℤ), isIntegralQExp_const hΓ _, ?_, ?_, ?_⟩
  · have := isIntegralQExp_const hΓ (c.den : ℤ)
    push_cast at this
    exact this
  · rw [intSeriesC, PowerSeries.map_C, HahnSeries.ofPowerSeries_C, eq_intCast]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr hden
  · rw [intSeriesC, intSeriesC, PowerSeries.map_C, PowerSeries.map_C, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_C, LaurentSeries.algebraMap_apply, eq_intCast,
      eq_intCast, eq_div_iff ((map_ne_zero_iff _ HahnSeries.C_injective).mpr hden), ← map_mul]
    congr 1
    push_cast
    exact Rat.mul_den_eq_num c

def SFieldGen : IntermediateField ℚ (LaurentSeries ℚ) where
  carrier := intFormRatiosC ℚ Γ
  mul_mem' ha hb := mul_mem_ratios hΓ ha hb
  one_mem' := by simpa using algebraMap_mem_ratios hΓ 1
  add_mem' ha hb := add_mem_ratios hΓ ha hb
  zero_mem' := by simpa using algebraMap_mem_ratios hΓ 0
  algebraMap_mem' c := algebraMap_mem_ratios hΓ c
  inv_mem' a ha := inv_mem_ratios ha

theorem mem_ratios_of_mem {y : LaurentSeries ℚ} (hy : y ∈ qExpFunctionFieldC ℚ Γ) : y ∈ intFormRatiosC ℚ Γ := by
  have hle : qExpFunctionFieldC ℚ Γ ≤ SFieldGen hΓ := IntermediateField.adjoin_le_iff.mpr (fun _ h => h)
  exact hle hy

end RatioGen
open scoped ALData

variable (M H ℓ) in

abbrev S : Set (LaurentSeries ℚ) := intFormRatiosC ℚ (ΓtSL M H ℓ)

theorem mem_S_of_mem {y : LaurentSeries ℚ} (hy : y ∈ xHTopFunctionFieldC ℚ M H (M * ℓ)) : y ∈ S M H ℓ :=
  mem_ratios_of_mem one_mem_strictPeriods_top hy

theorem mem_Sb_of_mem {y : LaurentSeries ℚ} (hy : y ∈ xHFunctionField M H) :
    y ∈ intFormRatiosC ℚ (CohCarrier.GammaH M H) :=
  mem_ratios_of_mem one_mem_strictPeriods_bot hy

theorem exists_even_rep {x : LaurentSeries ℚ} (hx : x ∈ S M H ℓ) :
    ∃ (k : ℤ) (f g : ModularForm (Γt M H ℓ) k) (pf pg : PowerSeries ℤ), Even k ∧
      IsIntegralQExp f pf ∧ IsIntegralQExp g pg ∧ intSeriesC ℚ pg ≠ 0 ∧
        x = intSeriesC ℚ pf / intSeriesC ℚ pg := by
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩ := hx
  refine ⟨k + k, f.mul g, g.mul g, pf * pg, pg * pg, ⟨k, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [IsIntegralQExp, map_mul, hf, hg, ModularForm.coe_mul]
    exact (ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_top f g).symm
  · rw [IsIntegralQExp, map_mul, hg, ModularForm.coe_mul]
    exact (ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_top g g).symm
  · rw [intSeriesC_mul]; exact mul_ne_zero hg0 hg0
  · rw [intSeriesC_mul, intSeriesC_mul, mul_div_mul_right _ _ hg0]

theorem mul_eq_mul_of_qC {k₁ k₂ k₃ k₄ : ℤ} (f₁ : ModularForm (Γt M H ℓ) k₁) (f₂ : ModularForm (Γt M H ℓ) k₂)
    (f₃ : ModularForm (Γt M H ℓ) k₃) (f₄ : ModularForm (Γt M H ℓ) k₄) (hk : k₃ + k₄ = k₁ + k₂)
    (h : qC f₁ * qC f₂ = qC f₃ * qC f₄) : (⇑f₁ * ⇑f₂ : ℍ → ℂ) = ⇑f₃ * ⇑f₄ := by
  set D : ModularForm (Γt M H ℓ) (k₁ + k₂) := f₁.mul f₂ - ModularForm.mcast hk (f₃.mul f₄) with hD
  have hcoe : (⇑D : ℍ → ℂ) = ⇑f₁ * ⇑f₂ - ⇑f₃ * ⇑f₄ := by
    rw [hD, ModularForm.coe_sub, ModularForm.coe_mul, ModularForm.coe_mcast, ModularForm.coe_mul]
  have hq : qC (⇑D) = 0 := by
    have hsub := ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_top (f₁.mul f₂)
      (ModularForm.mcast hk (f₃.mul f₄))
    rw [ModularForm.coe_mul, ModularForm.coe_mcast, ModularForm.coe_mul] at hsub
    rw [hcoe, qC, hsub, map_sub]
    change qC (⇑f₁ * ⇑f₂) - qC (⇑f₃ * ⇑f₄) = 0
    rw [qC_mul, qC_mul, h, sub_self]
  have hD0 : D = 0 := (qC_eq_zero_iff D).mp hq
  have : (⇑D : ℍ → ℂ) = 0 := by rw [hD0, ModularForm.coe_zero]
  rw [hcoe] at this
  exact sub_eq_zero.mp this

variable [NeZero ℓ] (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1)

theorem al_mul_eq {k₁ k₂ k₃ k₄ : ℤ} (f₁ : ModularForm (Γt M H ℓ) k₁) (f₂ : ModularForm (Γt M H ℓ) k₂)
    (f₃ : ModularForm (Γt M H ℓ) k₃) (f₄ : ModularForm (Γt M H ℓ) k₄) (hk : k₃ + k₄ = k₁ + k₂)
    (h : (⇑f₁ * ⇑f₂ : ℍ → ℂ) = ⇑f₃ * ⇑f₄) :
    (⇑(alForm γ hγ hγℓ f₁) * ⇑(alForm γ hγ hγℓ f₂) : ℍ → ℂ) =
      ⇑(alForm γ hγ hγℓ f₃) * ⇑(alForm γ hγ hγℓ f₄) := by
  have h' := congrArg (fun F : ℍ → ℂ => F ∣[k₁ + k₂] γ) h
  rw [ModularForm.mul_slash_SL2] at h'
  conv at h' => rhs; rw [← hk, ModularForm.mul_slash_SL2]
  funext τ
  have := congrFun h' (ModularForm.heckeDiagMatrix ℓ • τ)
  simpa only [coe_alForm, Pi.mul_apply] using this

end QExp
open scoped ALData

section Img

variable {M : ℕ} {H : Subgroup (ZMod M)ˣ} {ℓ : ℕ} [NeZero ℓ]
variable (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1)
variable (γ' : SL(2, ℤ)) (hγ' : γ' ∈ Gamma0 M) (hγ'ℓ : (ℓ : ℤ) ∣ γ' 1 1)

variable (H) in

def QuasiInv : Prop :=
  ∀ (k : ℤ) (f : ModularForm (Γt M H ℓ) k),
    ⇑(alForm γ' hγ' hγ'ℓ (alForm γ hγ hγℓ f)) = ((ℓ : ℂ) ^ k)⁻¹ • ⇑f

variable {γ hγ hγℓ γ' hγ' hγ'ℓ}

theorem alForm_ne_zero (hq : QuasiInv H γ hγ hγℓ γ' hγ' hγ'ℓ) {k : ℤ} {f : ModularForm (Γt M H ℓ) k}
    (hf : f ≠ 0) : alForm γ hγ hγℓ f ≠ 0 := by
  intro h
  apply hf
  have h1 := hq k f
  rw [h, alForm_zero, ModularForm.coe_zero] at h1
  have hc : ((ℓ : ℂ) ^ k)⁻¹ ≠ 0 := inv_ne_zero (zpow_ne_zero _ (by exact_mod_cast NeZero.ne ℓ))
  have : (⇑f : ℍ → ℂ) = 0 := by
    funext τ
    have := congrFun h1 τ
    simp only [Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at this
    exact (mul_eq_zero.mp this.symm).resolve_left hc
  exact DFunLike.ext' (by rw [this, ModularForm.coe_zero])

theorem qC_alForm_ne_zero (hq : QuasiInv H γ hγ hγℓ γ' hγ' hγ'ℓ) {k : ℤ} {g : ModularForm (Γt M H ℓ) k}
    {pg : PowerSeries ℤ} (hg : IsIntegralQExp g pg) (hg0 : intSeriesC ℚ pg ≠ 0) :
    qC (alForm γ hγ hγℓ g) ≠ 0 := fun h =>
  alForm_ne_zero hq (ne_zero_of_intSeriesC_ne_zero hg hg0) ((qC_eq_zero_iff _).mp h)

variable (H γ hγ hγℓ) in

def IsImg (x y : LaurentSeries ℚ) : Prop :=
  ∃ (k : ℤ) (f g : ModularForm (Γt M H ℓ) k) (pf pg : PowerSeries ℤ),
    IsIntegralQExp f pf ∧ IsIntegralQExp g pg ∧ intSeriesC ℚ pg ≠ 0 ∧
      x = intSeriesC ℚ pf / intSeriesC ℚ pg ∧
        ιC y * qC (alForm γ hγ hγℓ g) = qC (alForm γ hγ hγℓ f)

theorem IsImg.apply_rep (hq : QuasiInv H γ hγ hγℓ γ' hγ' hγ'ℓ) {x y : LaurentSeries ℚ}
    (h : IsImg H γ hγ hγℓ x y) {k : ℤ}
    (f g : ModularForm (Γt M H ℓ) k) (pf pg : PowerSeries ℤ) (hf : IsIntegralQExp f pf)
    (hg : IsIntegralQExp g pg) (hg0 : intSeriesC ℚ pg ≠ 0) (hx : x = intSeriesC ℚ pf / intSeriesC ℚ pg) :
    ιC y * qC (alForm γ hγ hγℓ g) = qC (alForm γ hγ hγℓ f) := by
  obtain ⟨k₂, f₂, g₂, pf₂, pg₂, hf₂, hg₂, hg₂0, hx₂, hy⟩ := h
  have hcross : intSeriesC ℚ pf * intSeriesC ℚ pg₂ = intSeriesC ℚ pf₂ * intSeriesC ℚ pg := by
    rw [← div_eq_div_iff hg0 hg₂0, ← hx, ← hx₂]
  have hqc : qC f * qC g₂ = qC f₂ * qC g := by
    have := congrArg ιC hcross
    rwa [map_mul, map_mul, ιC_intSeriesC hf, ιC_intSeriesC hg₂, ιC_intSeriesC hf₂,
      ιC_intSeriesC hg] at this
  have hfun := mul_eq_mul_of_qC f g₂ f₂ g (add_comm k₂ k) hqc
  have hsl := al_mul_eq γ hγ hγℓ f g₂ f₂ g (add_comm k₂ k) hfun
  have hqs : qC (alForm γ hγ hγℓ f) * qC (alForm γ hγ hγℓ g₂) =
      qC (alForm γ hγ hγℓ f₂) * qC (alForm γ hγ hγℓ g) := by
    rw [← qC_mul, ← qC_mul, hsl]
  have hne := qC_alForm_ne_zero hq hg₂ hg₂0
  apply mul_right_cancel₀ hne
  calc ιC y * qC (alForm γ hγ hγℓ g) * qC (alForm γ hγ hγℓ g₂)
      = ιC y * qC (alForm γ hγ hγℓ g₂) * qC (alForm γ hγ hγℓ g) := by ring
    _ = qC (alForm γ hγ hγℓ f₂) * qC (alForm γ hγ hγℓ g) := by rw [hy]
    _ = qC (alForm γ hγ hγℓ f) * qC (alForm γ hγ hγℓ g₂) := hqs.symm

theorem IsImg.unique (hq : QuasiInv H γ hγ hγℓ γ' hγ' hγ'ℓ) {x y y' : LaurentSeries ℚ}
    (h : IsImg H γ hγ hγℓ x y) (h' : IsImg H γ hγ hγℓ x y') : y = y' := by
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, hx, hy'⟩ := h'
  have hy := h.apply_rep hq f g pf pg hf hg hg0 hx
  rw [← hy'] at hy
  exact ιC_injective (mul_right_cancel₀ (qC_alForm_ne_zero hq hg hg0) hy)

omit [NeZero ℓ] in
theorem isIntegralQExp_mul' {k₁ k₂ : ℤ} {f : ModularForm (Γt M H ℓ) k₁} {g : ModularForm (Γt M H ℓ) k₂}
    {pf pg : PowerSeries ℤ} (hf : IsIntegralQExp f pf) (hg : IsIntegralQExp g pg) :
    IsIntegralQExp (f.mul g) (pf * pg) := by
  rw [IsIntegralQExp, map_mul, hf, hg, ModularForm.coe_mul]
  exact (ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_top f g).symm

theorem IsImg.mul {x₁ y₁ x₂ y₂ : LaurentSeries ℚ} (h₁ : IsImg H γ hγ hγℓ x₁ y₁)
    (h₂ : IsImg H γ hγ hγℓ x₂ y₂) : IsImg H γ hγ hγℓ (x₁ * x₂) (y₁ * y₂) := by
  obtain ⟨k₁, f₁, g₁, pf₁, pg₁, hf₁, hg₁, hg₁0, rfl, hy₁⟩ := h₁
  obtain ⟨k₂, f₂, g₂, pf₂, pg₂, hf₂, hg₂, hg₂0, rfl, hy₂⟩ := h₂
  refine ⟨k₁ + k₂, f₁.mul f₂, g₁.mul g₂, pf₁ * pf₂, pg₁ * pg₂, isIntegralQExp_mul' hf₁ hf₂,
    isIntegralQExp_mul' hg₁ hg₂, ?_, ?_, ?_⟩
  · rw [intSeriesC_mul]; exact mul_ne_zero hg₁0 hg₂0
  · rw [intSeriesC_mul, intSeriesC_mul, div_mul_div_comm]
  · rw [alForm_mul_apply, alForm_mul_apply, qC_mul, qC_mul, map_mul, ← hy₁, ← hy₂]
    ring

theorem IsImg.add {x₁ y₁ x₂ y₂ : LaurentSeries ℚ} (h₁ : IsImg H γ hγ hγℓ x₁ y₁)
    (h₂ : IsImg H γ hγ hγℓ x₂ y₂) : IsImg H γ hγ hγℓ (x₁ + x₂) (y₁ + y₂) := by
  obtain ⟨k₁, f₁, g₁, pf₁, pg₁, hf₁, hg₁, hg₁0, rfl, hy₁⟩ := h₁
  obtain ⟨k₂, f₂, g₂, pf₂, pg₂, hf₂, hg₂, hg₂0, rfl, hy₂⟩ := h₂
  refine ⟨k₁ + k₂, f₁.mul g₂ + (g₁.mul f₂), g₁.mul g₂, pf₁ * pg₂ + pg₁ * pf₂, pg₁ * pg₂,
    ?_, isIntegralQExp_mul' hg₁ hg₂, ?_, ?_, ?_⟩
  · rw [IsIntegralQExp, map_add, map_mul, map_mul, hf₁, hf₂, hg₁, hg₂, ModularForm.coe_add,
      ModularForm.qExpansion_add one_pos one_mem_strictPeriods_top, ModularForm.coe_mul, ModularForm.coe_mul,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_top,
      ModularForm.qExpansion_mul_coe one_pos one_mem_strictPeriods_top]
  · rw [intSeriesC_mul]; exact mul_ne_zero hg₁0 hg₂0
  · rw [intSeriesC_add', intSeriesC_mul, intSeriesC_mul, intSeriesC_mul, div_add_div _ _ hg₁0 hg₂0]
  · rw [alForm_add, ModularForm.coe_add, qC_add, alForm_mul_apply, alForm_mul_apply,
      alForm_mul_apply, qC_mul, qC_mul, qC_mul, map_add, ← hy₁, ← hy₂]
    ring

theorem IsImg.neg {x y : LaurentSeries ℚ} (h : IsImg H γ hγ hγℓ x y) : IsImg H γ hγ hγℓ (-x) (-y) := by
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, rfl, hy⟩ := h
  refine ⟨k, -f, g, -pf, pg, ?_, hg, hg0, ?_, ?_⟩
  · rw [IsIntegralQExp, map_neg, hf, ModularForm.coe_neg]
    exact (ModularForm.qExpansion_neg one_pos one_mem_strictPeriods_top f).symm
  · rw [intSeriesC_neg', neg_div]
  · rw [alForm_neg, qC_neg, map_neg, ← hy]
    ring

omit [NeZero ℓ] in
theorem isIntegralQExp_one' :
    IsIntegralQExp ((1 : ModularForm (Γt M H ℓ) 0) : ℍ → ℂ) 1 := by
  rw [ModularForm.one_coe_eq_one]; exact isIntegralQExp_one

theorem IsImg.one : IsImg H γ hγ hγℓ 1 1 := by
  refine ⟨0, 1, 1, 1, 1, isIntegralQExp_one', isIntegralQExp_one', by simp, by simp, ?_⟩
  rw [map_one, one_mul, alForm_one]

theorem IsImg.zero : IsImg H γ hγ hγℓ 0 0 := by
  refine ⟨0, 0, 1, 0, 1, ?_, isIntegralQExp_one', by simp, by simp, ?_⟩
  · rw [ModularForm.coe_zero]; exact isIntegralQExp_zero
  · rw [map_zero, zero_mul, alForm_zero, ModularForm.coe_zero, qC_zero]

theorem IsImg.symm (hq : QuasiInv H γ hγ hγℓ γ' hγ' hγ'ℓ) {x y : LaurentSeries ℚ}
    (h : IsImg H γ hγ hγℓ x y) (hyS : y ∈ S M H ℓ) : IsImg H γ' hγ' hγ'ℓ y x := by
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, hx, hy⟩ := h
  obtain ⟨kP, P, Q, pP, pQ, hP, hQ, hQ0, rfl⟩ := hyS
  refine ⟨kP, P, Q, pP, pQ, hP, hQ, hQ0, rfl, ?_⟩
  have hQ' : qC Q ≠ 0 := qC_ιC_ne_zero hQ hQ0
  have h1 : qC P * qC (alForm γ hγ hγℓ g) = qC (alForm γ hγ hγℓ f) * qC Q := by
    rw [← hy, map_div₀, ιC_intSeriesC hP, ιC_intSeriesC hQ, div_mul_eq_mul_div, div_mul_cancel₀ _ hQ']
  have hfun := mul_eq_mul_of_qC P (alForm γ hγ hγℓ g) (alForm γ hγ hγℓ f) Q (add_comm k kP) h1
  have hsl := al_mul_eq γ' hγ' hγ'ℓ P (alForm γ hγ hγℓ g) (alForm γ hγ hγℓ f) Q (add_comm k kP) hfun
  rw [hq k g, hq k f] at hsl
  have hc : ((ℓ : ℂ) ^ k)⁻¹ ≠ 0 := inv_ne_zero (zpow_ne_zero _ (by exact_mod_cast NeZero.ne ℓ))
  have hsl' : (⇑(alForm γ' hγ' hγ'ℓ P) * ⇑g : ℍ → ℂ) = ⇑f * ⇑(alForm γ' hγ' hγ'ℓ Q) := by
    funext τ
    have := congrFun hsl τ
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
    apply mul_left_cancel₀ hc
    linear_combination this
  have hqq : qC (alForm γ' hγ' hγ'ℓ P) * qC g = qC f * qC (alForm γ' hγ' hγ'ℓ Q) := by
    rw [← qC_mul, ← qC_mul, hsl']
  rw [hx, map_div₀, ιC_intSeriesC hf, ιC_intSeriesC hg]
  have hg' : qC g ≠ 0 := qC_ιC_ne_zero hg hg0
  rw [div_mul_eq_mul_div, div_eq_iff hg']
  exact hqq.symm

variable (H γ hγ hγℓ) in

def ALRational : Prop :=
  ∀ (k : ℤ) (f : ModularForm (Γt M H ℓ) k) (pf : PowerSeries ℤ), Even k → IsIntegralQExp f pf →
    ∃ D : ℤ, D ≠ 0 ∧ ∃ p : PowerSeries ℤ, IsIntegralQExp ((D : ℂ) • ⇑(alForm γ hγ hγℓ f)) p

omit [NeZero ℓ] in

theorem isIntegralQExp_smul_smul {k : ℤ} (F : ModularForm (Γt M H ℓ) k) {D : ℤ} (E : ℤ)
    {p : PowerSeries ℤ} (hp : IsIntegralQExp ((D : ℂ) • ⇑F) p) :
    IsIntegralQExp (⇑(((E : ℂ) * D) • F)) (PowerSeries.C E * p) := by
  rw [IsIntegralQExp] at hp ⊢
  rw [map_mul, PowerSeries.map_C, hp, ModularForm.IsGLPos.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_top _ F,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_top _ F, PowerSeries.smul_eq_C_mul,
    PowerSeries.smul_eq_C_mul, ← mul_assoc, ← map_mul, eq_intCast]

omit [NeZero ℓ] in
theorem ιC_intSeriesC_smul {k : ℤ} {F : ModularForm (Γt M H ℓ) k} {D : ℤ} {p : PowerSeries ℤ}
    (hp : IsIntegralQExp ((D : ℂ) • ⇑F) p) : ιC (intSeriesC ℚ p) = HahnSeries.C (D : ℂ) * qC F := by
  rw [ιC_intSeriesC hp, qC_smul]

theorem exists_isImg (hq : QuasiInv H γ hγ hγℓ γ' hγ' hγ'ℓ) (hW : ALRational H γ hγ hγℓ)
    {x : LaurentSeries ℚ} (hx : x ∈ S M H ℓ) : ∃ y ∈ S M H ℓ, IsImg H γ hγ hγℓ x y := by
  obtain ⟨k, f, g, pf, pg, hk, hf, hg, hg0, rfl⟩ := exists_even_rep hx
  obtain ⟨Df, hDf, pf', hpf'⟩ := hW k f pf hk hf
  obtain ⟨Dg, hDg, pg', hpg'⟩ := hW k g pg hk hg
  have hF' := isIntegralQExp_smul_smul (alForm γ hγ hγℓ f) Dg hpf'
  have hG' := isIntegralQExp_smul_smul (alForm γ hγ hγℓ g) Df hpg'
  have hv : qC (alForm γ hγ hγℓ g) ≠ 0 := qC_alForm_ne_zero hq hg hg0
  have hDf' : (HahnSeries.C (Df : ℂ) : LaurentSeries ℂ) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.C_injective).mpr (by exact_mod_cast hDf)
  have hDg' : (HahnSeries.C (Dg : ℂ) : LaurentSeries ℂ) ≠ 0 :=
    (map_ne_zero_iff _ HahnSeries.C_injective).mpr (by exact_mod_cast hDg)
  have hG'0 : intSeriesC ℚ (PowerSeries.C Df * pg') ≠ 0 := by
    intro h0
    have := congrArg ιC h0
    rw [intSeriesC_C_mul, map_mul, map_zero, ιC_intSeriesC_smul hpg', ιC_C] at this
    push_cast at this
    exact (mul_ne_zero hDf' (mul_ne_zero hDg' hv)) this
  refine ⟨_, ⟨k, _, _, _, _, hF', hG', hG'0, rfl⟩, k, f, g, pf, pg, hf, hg, hg0, rfl, ?_⟩
  rw [map_div₀, intSeriesC_C_mul, intSeriesC_C_mul, map_mul, map_mul, ιC_intSeriesC_smul hpf',
    ιC_intSeriesC_smul hpg', ιC_C, ιC_C]
  push_cast
  field_simp

variable (hq : QuasiInv H γ hγ hγℓ γ' hγ' hγ'ℓ) (hW : ALRational H γ hγ hγℓ)

def σfun (x : xHTopFunctionFieldC ℚ M H (M * ℓ)) : xHTopFunctionFieldC ℚ M H (M * ℓ) :=
  ⟨Classical.choose (exists_isImg hq hW (mem_S_of_mem x.2)),
    intFormRatiosC_subset ℚ _ (Classical.choose_spec (exists_isImg hq hW (mem_S_of_mem x.2))).1⟩

theorem isImg_σfun (x : xHTopFunctionFieldC ℚ M H (M * ℓ)) :
    IsImg H γ hγ hγℓ (x : LaurentSeries ℚ) (σfun hq hW x) :=
  (Classical.choose_spec (exists_isImg hq hW (mem_S_of_mem x.2))).2

def σHom : xHTopFunctionFieldC ℚ M H (M * ℓ) →+* xHTopFunctionFieldC ℚ M H (M * ℓ) where
  toFun := σfun hq hW
  map_one' := Subtype.ext ((isImg_σfun hq hW 1).unique hq IsImg.one)
  map_mul' x y := Subtype.ext
    ((isImg_σfun hq hW (x * y)).unique hq ((isImg_σfun hq hW x).mul (isImg_σfun hq hW y)))
  map_zero' := Subtype.ext ((isImg_σfun hq hW 0).unique hq IsImg.zero)
  map_add' x y := Subtype.ext
    ((isImg_σfun hq hW (x + y)).unique hq ((isImg_σfun hq hW x).add (isImg_σfun hq hW y)))

theorem isImg_σHom (x : xHTopFunctionFieldC ℚ M H (M * ℓ)) :
    IsImg H γ hγ hγℓ (x : LaurentSeries ℚ) (σHom hq hW x) :=
  isImg_σfun hq hW x

variable (hq' : QuasiInv H γ' hγ' hγ'ℓ γ hγ hγℓ) (hW' : ALRational H γ' hγ' hγ'ℓ)

theorem σHom_inv_apply (x : xHTopFunctionFieldC ℚ M H (M * ℓ)) :
    σHom hq' hW' (σHom hq hW x) = x := by
  apply Subtype.ext
  refine (isImg_σHom hq' hW' (σHom hq hW x)).unique hq' ?_
  exact (isImg_σHom hq hW x).symm hq (mem_S_of_mem (σHom hq hW x).2)

def σAlgEquiv : xHTopFunctionFieldC ℚ M H (M * ℓ) ≃ₐ[ℚ] xHTopFunctionFieldC ℚ M H (M * ℓ) :=
  AlgEquiv.ofRingEquiv (f :=
    { σHom hq hW with
      invFun := σHom hq' hW'
      left_inv := σHom_inv_apply hq hW hq' hW'
      right_inv := σHom_inv_apply hq' hW' hq hW }) fun c => by
    have := RingHom.ext_rat ((σHom hq hW).comp (algebraMap ℚ (xHTopFunctionFieldC ℚ M H (M * ℓ))))
      (algebraMap ℚ (xHTopFunctionFieldC ℚ M H (M * ℓ)))
    exact congrFun (congrArg DFunLike.coe this) c

theorem σAlgEquiv_apply (x : xHTopFunctionFieldC ℚ M H (M * ℓ)) :
    σAlgEquiv hq hW hq' hW' x = σHom hq hW x := rfl

theorem isImg_σAlgEquiv (x : xHTopFunctionFieldC ℚ M H (M * ℓ)) :
    IsImg H γ hγ hγℓ (x : LaurentSeries ℚ) (σAlgEquiv hq hW hq' hW' x) :=
  isImg_σfun hq hW x

end Img
open scoped ALData

section Inputs

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {ℓ : ℕ} [NeZero ℓ] (d : ALData M ℓ)

omit [NeZero M] in
theorem quasiInv_γ₁ : QuasiInv H d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ d.γ₁' d.γ₁'_mem_Gamma0 d.dvd_γ₁' :=
  fun _ f => alForm_γ₁'_alForm_γ₁ d f

omit [NeZero M] in
theorem quasiInv_γ₁' : QuasiInv H d.γ₁' d.γ₁'_mem_Gamma0 d.dvd_γ₁' d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ :=
  fun _ f => alForm_γ₁_alForm_γ₁' d f

omit [NeZero M] [NeZero ℓ] in
theorem Γ₁t_le : ((Gamma1 M ⊓ Gamma0 (M * ℓ) : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤ Γt M H ℓ :=
  Subgroup.map_mono (inf_le_inf_right _ (Gamma1_le_GammaH M H))

theorem alRational (γ : SL(2, ℤ)) (hγ : γ ∈ Gamma0 M) (hγℓ : (ℓ : ℤ) ∣ γ 1 1) :
    ALRational H γ hγ hγℓ := by
  intro k f pf hk hf
  obtain ⟨D, p₁, hD, hp₁⟩ :=
    ModularCurve.exists_isIntegralQExp_smul_atkinLehnerSlash_of_even M ℓ hk (restrictForm Γ₁t_le f) hf γ hγ hγℓ
  refine ⟨D, hD, p₁, ?_⟩
  rw [coe_alForm]
  exact hp₁

def σ₀ : xHTopFunctionFieldC ℚ M H (M * ℓ) ≃ₐ[ℚ] xHTopFunctionFieldC ℚ M H (M * ℓ) :=
  σAlgEquiv (quasiInv_γ₁ d) (alRational d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁)
    (quasiInv_γ₁' d) (alRational d.γ₁' d.γ₁'_mem_Gamma0 d.dvd_γ₁')

theorem isImg_σ₀ (x : xHTopFunctionFieldC ℚ M H (M * ℓ)) :
    IsImg H d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ (x : LaurentSeries ℚ) (σ₀ d x) :=
  isImg_σAlgEquiv _ _ _ _ x

theorem σ₀_spec {x : xHTopFunctionFieldC ℚ M H (M * ℓ)} {k : ℤ} (f g : ModularForm (Γt M H ℓ) k)
    (pf pg : PowerSeries ℤ) (hf : IsIntegralQExp f pf) (hg : IsIntegralQExp g pg)
    (hg0 : intSeriesC ℚ pg ≠ 0) (hx : (x : LaurentSeries ℚ) = intSeriesC ℚ pf / intSeriesC ℚ pg) :
    ιC (σ₀ d x : LaurentSeries ℚ) * qC (alForm d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ g) =
      qC (alForm d.γ₁ d.γ₁_mem_Gamma0 d.dvd_γ₁ f) :=
  (isImg_σ₀ d x).apply_rep (quasiInv_γ₁ d) f g pf pg hf hg hg0 hx

end Inputs
open scoped ALData

section Expand

variable {M : ℕ} {H : Subgroup (ZMod M)ˣ} {ℓ : ℕ} [NeZero ℓ] {k : ℤ}

theorem coeffMap_qExpand {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
    (x : LaurentSeries R) : coeffMap φ (qExpand R ℓ x) = qExpand T ℓ (coeffMap φ x) := by
  ext n
  by_cases hk : (ℓ : ℤ) ∣ n
  · obtain ⟨m, rfl⟩ := hk
    rw [coeffMap_coeff, qExpand_coeff_mul, qExpand_coeff_mul, coeffMap_coeff]
  · rw [coeffMap_coeff, qExpand_coeff_of_not_dvd ℓ _ hk, qExpand_coeff_of_not_dvd ℓ _ hk, map_zero]

def expandPS {R : Type*} [CommRing R] (ℓ : ℕ) (P : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => if ℓ ∣ n then PowerSeries.coeff (n / ℓ) P else 0

omit [NeZero ℓ] in
theorem coeff_expandPS {R : Type*} [CommRing R] (P : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (expandPS ℓ P) = if ℓ ∣ n then PowerSeries.coeff (n / ℓ) P else 0 := by
  rw [expandPS, PowerSeries.coeff_mk]

theorem ofPowerSeries_expandPS {R : Type*} [CommRing R] (P : PowerSeries R) :
    ofPowerSeries ℤ R (expandPS ℓ P) = qExpand R ℓ (ofPowerSeries ℤ R P) := by
  ext m
  by_cases hdvd : (ℓ : ℤ) ∣ m
  · obtain ⟨j, rfl⟩ := hdvd
    rw [qExpand_coeff_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    have hℓ0 : (0 : ℤ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
    by_cases hj : j < 0
    · rw [if_pos hj, if_pos (mul_neg_of_pos_of_neg hℓ0 hj)]
    · rw [if_neg hj, if_neg (by push Not at hj ⊢; positivity)]
      simp only [coeff_expandPS]
      have h1 : ((ℓ : ℤ) * j).natAbs = ℓ * j.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [h1, if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne ℓ))]
  · rw [qExpand_coeff_of_not_dvd ℓ _ hdvd, PowerSeries.coeff_coe]
    split_ifs with hm
    · rfl
    · rw [coeff_expandPS, if_neg]
      rintro ⟨c, hc⟩
      apply hdvd
      refine ⟨c, ?_⟩
      have : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (le_of_not_gt hm)
      rw [← this, hc]; push_cast; ring

omit [NeZero ℓ] in
theorem expandPS_map (P : PowerSeries ℤ) :
    expandPS ℓ (P.map (Int.castRingHom ℂ)) = (expandPS ℓ P).map (Int.castRingHom ℂ) := by
  ext n
  simp only [coeff_expandPS, PowerSeries.coeff_map]
  split_ifs <;> simp

theorem qExpansion_comp_heckeDiag (f : ModularForm (Γb M H) k) :
    qExpansion 1 (fun τ => f (ModularForm.heckeDiagMatrix ℓ • τ)) = expandPS ℓ (qExpansion 1 f) := by
  ext n
  rw [coeff_expandPS]
  exact ModularFormClass.qCoeff_comp_heckeDiagMatrix_smul f one_mem_strictPeriods_bot (NeZero.ne ℓ) n

theorem qC_levelRaise (f : ModularForm (Γb M H) k) :
    qC (levelRaise (ℓ := ℓ) f) = qExpand ℂ ℓ (qC f) := by
  rw [qC, coe_levelRaise, qExpansion_comp_heckeDiag, ofPowerSeries_expandPS, qC]

theorem isIntegralQExp_levelRaise {f : ModularForm (Γb M H) k} {pf : PowerSeries ℤ}
    (hf : IsIntegralQExp f pf) : IsIntegralQExp (levelRaise (ℓ := ℓ) f) (expandPS ℓ pf) := by
  rw [IsIntegralQExp, coe_levelRaise, qExpansion_comp_heckeDiag, ← hf, expandPS_map]

theorem intSeriesC_expandPS (K : Type*) [Field K] (p : PowerSeries ℤ) :
    intSeriesC K (expandPS ℓ p) = qExpand K ℓ (intSeriesC K p) := by
  rw [intSeriesC, intSeriesC, ← ofPowerSeries_expandPS]
  congr 1
  ext n
  simp only [coeff_expandPS, PowerSeries.coeff_map]
  split_ifs <;> simp

end Expand

end A2K1A

#print axioms A2K1A.σ₀
#print axioms A2K1A.σ₀_spec
