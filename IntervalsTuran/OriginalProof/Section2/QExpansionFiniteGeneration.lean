/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/jacobian-work/source/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LaurentFieldAlgebra
public import IntervalsTuran.OriginalProof.Section2.QExpansionLevelOne
public import IntervalsTuran.OriginalProof.Section2.QExpansionNorm

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite

namespace JOneESRat

open scoped JOneESNorm

open ModularForm UpperHalfPlane EisensteinSeries _root_.ModularCurve HahnSeries Polynomial
open scoped MatrixGroups ModularForm

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex]

noncomputable def P4 : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℤ)

noncomputable def P6 : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 m : ℤ)

omit [Γ.FiniteIndex] in
theorem isIntegralQExp_E4 : IsIntegralQExp (E₄ : ℍ → ℂ) P4 := by
  rw [isIntegralQExp_iff]
  intro n
  rw [E_qExpansion_coeff (by norm_num) (by decide) n, P4, PowerSeries.coeff_mk]
  split_ifs with h
  · simp
  · rw [show _root_.bernoulli 4 = -1 / 30 by decide +kernel]
    push_cast
    ring

omit [Γ.FiniteIndex] in
theorem isIntegralQExp_E6 : IsIntegralQExp (E₆ : ℍ → ℂ) P6 := by
  rw [isIntegralQExp_iff]
  intro n
  rw [E_qExpansion_coeff (by norm_num) (by decide) n, P6, PowerSeries.coeff_mk]
  split_ifs with h
  · simp
  · rw [show _root_.bernoulli 6 = 1 / 42 by decide +kernel]
    push_cast
    ring

variable (Γ) in

noncomputable def A12 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 12 :=
  restrictForm (Subgroup.map_le_range _ Γ) ((E₄.pow 3).mcast (by norm_num))

variable (Γ) in

noncomputable def B12 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 12 :=
  restrictForm (Subgroup.map_le_range _ Γ) ((E₆.pow 2).mcast (by norm_num))

omit [Γ.FiniteIndex] in
theorem isIntegralQExp_A12 : IsIntegralQExp (A12 Γ : ℍ → ℂ) (P4 ^ 3) := by
  rw [IsIntegralQExp, A12, coe_restrictForm, map_pow, isIntegralQExp_E4]
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

omit [Γ.FiniteIndex] in
theorem isIntegralQExp_B12 : IsIntegralQExp (B12 Γ : ℍ → ℂ) (P6 ^ 2) := by
  rw [IsIntegralQExp, B12, coe_restrictForm, map_pow, isIntegralQExp_E6]
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

omit [Γ.FiniteIndex] in
theorem constantCoeff_P4 : PowerSeries.constantCoeff P4 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, P4, PowerSeries.coeff_mk]; simp

omit [Γ.FiniteIndex] in
theorem constantCoeff_P6 : PowerSeries.constantCoeff P6 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, P6, PowerSeries.coeff_mk]; simp

omit [Γ.FiniteIndex] in
theorem coeff_one_P4 : PowerSeries.coeff 1 P4 = 240 := by
  rw [P4, PowerSeries.coeff_mk]; simp [ArithmeticFunction.sigma_one]

omit [Γ.FiniteIndex] in
theorem coeff_one_P6 : PowerSeries.coeff 1 P6 = -504 := by
  rw [P6, PowerSeries.coeff_mk]; simp [ArithmeticFunction.sigma_one]

omit [Γ.FiniteIndex] in
theorem intSeriesC_ne_zero_of_constantCoeff {K : Type*} [Field K] [CharZero K] {p : PowerSeries ℤ}
    (hp : PowerSeries.constantCoeff p = 1) : intSeriesC K p ≠ 0 := by
  intro h
  have := congrArg (fun z : LaurentSeries K => z.coeff 0) h
  simp only [intSeriesC, HahnSeries.coeff_zero] at this
  rw [PowerSeries.coeff_coe] at this
  simp only [lt_self_iff_false, ↓reduceIte, Int.natAbs_zero, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hp, map_one, one_ne_zero] at this

noncomputable def xq : LaurentSeries ℚ := intSeriesC ℚ (P6 ^ 2) / intSeriesC ℚ (P4 ^ 3)

omit [Γ.FiniteIndex] in
theorem intSeriesC_P4_cube_ne_zero : intSeriesC ℚ (P4 ^ 3) ≠ 0 :=
  intSeriesC_ne_zero_of_constantCoeff (by rw [map_pow, constantCoeff_P4, one_pow])

omit [Γ.FiniteIndex] in
theorem xq_mem : xq ∈ qExpFunctionFieldC ℚ Γ :=
  div_mem_qExpFunctionFieldC (B12 Γ) (A12 Γ) isIntegralQExp_B12 isIntegralQExp_A12
    intSeriesC_P4_cube_ne_zero

omit [Γ.FiniteIndex] in

theorem xq_transcendental : Transcendental ℚ xq := by
  intro halg
  obtain ⟨c, hc⟩ := JOneESAlg.eq_C_of_isAlgebraic halg
  have h1 : intSeriesC ℚ (P6 ^ 2) = HahnSeries.C c * intSeriesC ℚ (P4 ^ 3) := by
    rw [← hc, xq, div_mul_cancel₀ _ intSeriesC_P4_cube_ne_zero]

  have h2 : (P6 ^ 2).map (Int.castRingHom ℚ) = PowerSeries.C c * (P4 ^ 3).map (Int.castRingHom ℚ) := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_mul, HahnSeries.ofPowerSeries_C]
    exact h1
  have h0 := congrArg (PowerSeries.coeff 0) h2
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at h0
  simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_P4, constantCoeff_P6,
    one_pow, map_one, mul_one] at h0
  have h3 := congrArg (PowerSeries.coeff 1) h2
  rw [PowerSeries.coeff_map, PowerSeries.coeff_C_mul, PowerSeries.coeff_map] at h3
  simp only [PowerSeries.coeff_one_pow, coeff_one_P4, coeff_one_P6, constantCoeff_P4, constantCoeff_P6,
    ← h0] at h3
  norm_num at h3

omit [Γ.FiniteIndex] in
theorem intSeriesC_add {K : Type*} [Field K] (p p' : PowerSeries ℤ) :
    intSeriesC K (p + p') = intSeriesC K p + intSeriesC K p' := by
  simp [intSeriesC]

omit [Γ.FiniteIndex] in
theorem intSeriesC_neg {K : Type*} [Field K] (p : PowerSeries ℤ) :
    intSeriesC K (-p) = -intSeriesC K p := by
  simp [intSeriesC]

section Ratio
variable (hT : ModularGroup.T ∈ Γ)
include hT

omit [Γ.FiniteIndex] in
theorem hper : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := JOneESNorm.one_mem_strictPeriods hT

omit [Γ.FiniteIndex] in

theorem mul_mem_intFormRatiosC {a b : LaurentSeries ℚ} (ha : a ∈ intFormRatiosC ℚ Γ)
    (hb : b ∈ intFormRatiosC ℚ Γ) : a * b ∈ intFormRatiosC ℚ Γ := by
  obtain ⟨k₁, f₁, g₁, pf₁, pg₁, hf₁, hg₁, hg₁0, rfl⟩ := ha
  obtain ⟨k₂, f₂, g₂, pf₂, pg₂, hf₂, hg₂, hg₂0, rfl⟩ := hb
  refine ⟨k₁ + k₂, f₁.mul f₂, g₁.mul g₂, pf₁ * pf₂, pg₁ * pg₂, ?_, ?_, ?_, ?_⟩
  · rw [IsIntegralQExp, map_mul, hf₁, hf₂, ModularForm.coe_mul]
    exact (ModularForm.qExpansion_mul_coe one_pos (hper hT) f₁ f₂).symm
  · rw [IsIntegralQExp, map_mul, hg₁, hg₂, ModularForm.coe_mul]
    exact (ModularForm.qExpansion_mul_coe one_pos (hper hT) g₁ g₂).symm
  · rw [intSeriesC_mul]; exact mul_ne_zero hg₁0 hg₂0
  · rw [intSeriesC_mul, intSeriesC_mul, div_mul_div_comm]

omit [Γ.FiniteIndex] in

theorem add_mem_intFormRatiosC {a b : LaurentSeries ℚ} (ha : a ∈ intFormRatiosC ℚ Γ)
    (hb : b ∈ intFormRatiosC ℚ Γ) : a + b ∈ intFormRatiosC ℚ Γ := by
  obtain ⟨k₁, f₁, g₁, pf₁, pg₁, hf₁, hg₁, hg₁0, rfl⟩ := ha
  obtain ⟨k₂, f₂, g₂, pf₂, pg₂, hf₂, hg₂, hg₂0, rfl⟩ := hb
  refine ⟨k₁ + k₂, f₁.mul g₂ + (g₁.mul f₂), g₁.mul g₂, pf₁ * pg₂ + pg₁ * pf₂, pg₁ * pg₂, ?_, ?_, ?_, ?_⟩
  · rw [IsIntegralQExp, map_add, map_mul, map_mul, hf₁, hf₂, hg₁, hg₂, FunLike.coe_add,
      ModularForm.qExpansion_add one_pos (hper hT), ModularForm.coe_mul, ModularForm.coe_mul,
      ModularForm.qExpansion_mul_coe one_pos (hper hT), ModularForm.qExpansion_mul_coe one_pos (hper hT)]
  · rw [IsIntegralQExp, map_mul, hg₁, hg₂, ModularForm.coe_mul]
    exact (ModularForm.qExpansion_mul_coe one_pos (hper hT) g₁ g₂).symm
  · rw [intSeriesC_mul]; exact mul_ne_zero hg₁0 hg₂0
  · rw [intSeriesC_add, intSeriesC_mul, intSeriesC_mul, intSeriesC_mul, div_add_div _ _ hg₁0 hg₂0]

omit [Γ.FiniteIndex] in

theorem neg_mem_intFormRatiosC {a : LaurentSeries ℚ} (ha : a ∈ intFormRatiosC ℚ Γ) :
    -a ∈ intFormRatiosC ℚ Γ := by
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩ := ha
  refine ⟨k, -f, g, -pf, pg, ?_, hg, hg0, ?_⟩
  · rw [IsIntegralQExp, map_neg, hf, FunLike.coe_neg]
    exact (ModularForm.qExpansion_neg one_pos (hper hT) f).symm
  · rw [intSeriesC_neg, neg_div]

omit [Γ.FiniteIndex] hT in

theorem inv_mem_intFormRatiosC {a : LaurentSeries ℚ} (ha : a ∈ intFormRatiosC ℚ Γ) :
    a⁻¹ ∈ intFormRatiosC ℚ Γ := by
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩ := ha
  by_cases hf0 : intSeriesC ℚ pf = 0
  · rw [hf0, zero_div, inv_zero, ← zero_div (intSeriesC ℚ pg), ← hf0]
    exact ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩
  · refine ⟨k, g, f, pg, pf, hg, hf, hf0, ?_⟩
    rw [inv_div]

omit [Γ.FiniteIndex] in

theorem algebraMap_mem_intFormRatiosC (c : ℚ) :
    algebraMap ℚ (LaurentSeries ℚ) c ∈ intFormRatiosC ℚ Γ := by
  have hden : ((c.den : ℤ) : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  refine ⟨0, ModularForm.const (c.num : ℂ), ModularForm.const (c.den : ℂ),
    PowerSeries.C (c.num : ℤ), PowerSeries.C (c.den : ℤ), ?_, ?_, ?_, ?_⟩
  · rw [IsIntegralQExp, PowerSeries.map_C]
    have : ((ModularForm.const (c.num : ℂ) : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0) : ℍ → ℂ) =
        (c.num : ℂ) • ((1 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0) : ℍ → ℂ) := by
      funext z
      rw [Pi.smul_apply, ModularForm.const_apply, ModularForm.one_coe_eq_one, Pi.one_apply, smul_eq_mul,
        mul_one]
    rw [this, ModularForm.qExpansion_smul one_pos (hper hT), ModularForm.qExpansion_one,
      PowerSeries.smul_eq_C_mul, mul_one, eq_intCast]
  · rw [IsIntegralQExp, PowerSeries.map_C]
    have : ((ModularForm.const (c.den : ℂ) : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0) : ℍ → ℂ) =
        (c.den : ℂ) • ((1 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 0) : ℍ → ℂ) := by
      funext z
      rw [Pi.smul_apply, ModularForm.const_apply, ModularForm.one_coe_eq_one, Pi.one_apply, smul_eq_mul,
        mul_one]
    rw [this, ModularForm.qExpansion_smul one_pos (hper hT), ModularForm.qExpansion_one,
      PowerSeries.smul_eq_C_mul, mul_one, eq_intCast]
    push_cast
    rfl
  · rw [intSeriesC, PowerSeries.map_C, HahnSeries.ofPowerSeries_C, eq_intCast]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).mpr hden
  · rw [intSeriesC, intSeriesC, PowerSeries.map_C, PowerSeries.map_C, HahnSeries.ofPowerSeries_C,
      HahnSeries.ofPowerSeries_C, LaurentSeries.algebraMap_apply, eq_intCast,
      eq_intCast, eq_div_iff ((map_ne_zero_iff _ HahnSeries.C_injective).mpr hden), ← map_mul]
    congr 1
    push_cast
    exact Rat.mul_den_eq_num c

omit [Γ.FiniteIndex] in
theorem mem_qExpFunctionFieldC_iff {y : LaurentSeries ℚ} :
    y ∈ qExpFunctionFieldC ℚ Γ ↔ y ∈ intFormRatiosC ℚ Γ := by

  let R : IntermediateField ℚ (LaurentSeries ℚ) :=
    { carrier := intFormRatiosC ℚ Γ
      mul_mem' := fun ha hb => mul_mem_intFormRatiosC hT ha hb
      one_mem' := by simpa using algebraMap_mem_intFormRatiosC (Γ := Γ) hT 1
      add_mem' := fun ha hb => add_mem_intFormRatiosC hT ha hb
      zero_mem' := by simpa using algebraMap_mem_intFormRatiosC (Γ := Γ) hT 0
      algebraMap_mem' := fun c => algebraMap_mem_intFormRatiosC hT c
      inv_mem' := fun a ha => inv_mem_intFormRatiosC ha }
  have hle : qExpFunctionFieldC ℚ Γ ≤ R := IntermediateField.adjoin_le_iff.mpr (fun _ h => h)
  exact ⟨fun h => hle h, fun h => intFormRatiosC_subset ℚ Γ h⟩

end Ratio

section Relation

variable (hT : ModularGroup.T ∈ Γ)
include hT

local notation "μ" => Nat.card (JOneESNorm.Cos Γ)

omit [Γ.FiniteIndex] hT in

theorem coeffEmb_intSeriesC (p : PowerSeries ℤ) :
    coeffEmb ℂ (intSeriesC ℚ p) = HahnSeries.ofPowerSeries ℤ ℂ (p.map (Int.castRingHom ℂ)) := by
  ext n
  rw [coeffEmb_coeff, intSeriesC, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
  split_ifs
  · simp
  · simp

omit [Γ.FiniteIndex] hT in
theorem coeffEmb_eq_map (z : LaurentSeries ℚ) : coeffEmb ℂ z = HahnSeries.map z (algebraMap ℚ ℂ) := by
  ext n; rw [coeffEmb_coeff]; rfl

omit [Γ.FiniteIndex] hT in

theorem sum_div_pow_eq {K : Type*} [Field K] {n : ℕ} (a : ℕ → K) (F G : K) (hG : G ≠ 0)
    (h : ∑ i ∈ Finset.range (n + 1), a i * F ^ i * G ^ (n - i) = 0) :
    ∑ i ∈ Finset.range (n + 1), a i * (F / G) ^ i = 0 := by
  have hGn : G ^ n ≠ 0 := pow_ne_zero _ hG
  have key : ∀ i ∈ Finset.range (n + 1), a i * F ^ i * G ^ (n - i) = (a i * (F / G) ^ i) * G ^ n := by
    intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [div_pow, mul_assoc, mul_assoc]
    congr 1
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero _ hG), mul_assoc, ← _root_.pow_add,
      Nat.sub_add_cancel hi']
  rw [Finset.sum_congr rfl key, ← Finset.sum_mul] at h
  exact (mul_eq_zero.mp h).resolve_right hGn

omit [Γ.FiniteIndex] hT in

theorem monomial_eq {K : Type*} [Field K] {m b : ℕ} (hb : b ≤ m) (Q4 Q6 : K) (h4 : Q4 ≠ 0) :
    Q4 ^ (3 * (m - b)) * Q6 ^ (2 * b) = Q4 ^ (3 * m) * (Q6 ^ 2 / Q4 ^ 3) ^ b := by
  rw [show 3 * m = 3 * (m - b) + 3 * b by omega, _root_.pow_add, div_pow, ← pow_mul, ← pow_mul, mul_assoc]
  congr 1
  rw [mul_div_assoc', mul_comm (Q4 ^ (3 * b)), mul_div_assoc, div_self (pow_ne_zero _ h4), mul_one]

theorem exists_rat_relation {k : ℤ} (f g : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    {pf pg : PowerSeries ℤ} (hf : IsIntegralQExp f pf) (hg : IsIntegralQExp g pg)
    (hg0 : intSeriesC ℚ pg ≠ 0) :
    ∃ (m : ℕ) (d : Fin (μ + 1) × Fin (m + 1) → ℚ),
      (∃ ib, d ib ≠ 0) ∧
      ∑ ib, d ib • (xq ^ (ib.2 : ℕ) * (intSeriesC ℚ pf / intSeriesC ℚ pg) ^ (ib.1 : ℕ)) = 0 := by
  classical

  have hgne : g ≠ 0 := by
    intro h0
    apply hg0
    have : pg = 0 := by
      apply PowerSeries.map_injective (Int.castRingHom ℂ) Int.cast_injective
      rw [hg, h0, FunLike.coe_zero, qExpansion_zero, map_zero]
    rw [this, intSeriesC_zero]
  have hk : 0 ≤ k := by
    by_contra hlt
    exact hgne (ModularForm.isZero_of_neg_weight (not_le.mp hlt) g)

  have hw : (11 : ℕ) * k + k = 12 * k := by ring
  let f' : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (12 * k) := ((g.pow 11).mul f).mcast hw
  let g' : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) (12 * k) := ((g.pow 11).mul g).mcast hw
  have hqf' : qExpansion 1 (f' : ℍ → ℂ) = qExpansion 1 (g : ℍ → ℂ) ^ 11 * qExpansion 1 (f : ℍ → ℂ) := by
    simp only [f', ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos (hper hT),
      ModularForm.qExpansion_pow one_pos (hper hT)]
  have hqg' : qExpansion 1 (g' : ℍ → ℂ) = qExpansion 1 (g : ℍ → ℂ) ^ 11 * qExpansion 1 (g : ℍ → ℂ) := by
    simp only [g', ModularForm.qExpansion_mcast, ModularForm.qExpansion_mul one_pos (hper hT),
      ModularForm.qExpansion_pow one_pos (hper hT)]
  have hqg : qExpansion 1 (g : ℍ → ℂ) ≠ 0 := by
    rwa [Ne, ModularForm.qExpansion_eq_zero_iff one_pos (hper hT)]
  have hg'ne : g' ≠ 0 := by
    intro h0
    have : qExpansion 1 (g' : ℍ → ℂ) = 0 := by rw [h0, FunLike.coe_zero, qExpansion_zero]
    rw [hqg'] at this
    exact (mul_ne_zero (pow_ne_zero _ hqg) hqg) this

  have hrel := JOneESNorm.sum_qExpansion_coeffForm_mul_pow_eq_zero f' g' hT
  have htop := JOneESNorm.qExpansion_coeffForm_card_ne_zero f' g' hg'ne
  set m : ℕ := k.toNat * μ with hm
  have hkm : 12 * k * (μ : ℤ) = 12 * (m : ℤ) := by
    rw [hm]; push_cast; rw [Int.toNat_of_nonneg hk]; ring
  have hspan : ∀ i, qExpansion 1 (JOneESNorm.coeffForm f' g' i : ℍ → ℂ) ∈ JOneESLevelOne.monomialSpan m :=
    fun i => JOneESLevelOne.qExpansion_mem_monomialSpan m _ hkm _
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan i)

  let Φ : PowerSeries ℂ →+* LaurentSeries ℂ := HahnSeries.ofPowerSeries ℤ ℂ
  have hΦ : Function.Injective Φ := HahnSeries.ofPowerSeries_injective
  set Q4 : LaurentSeries ℂ := Φ JOneESLevelOne.q4 with hQ4
  set Q6 : LaurentSeries ℂ := Φ JOneESLevelOne.q6 with hQ6
  set QF : LaurentSeries ℂ := Φ (qExpansion 1 (f : ℍ → ℂ)) with hQF
  set QG : LaurentSeries ℂ := Φ (qExpansion 1 (g : ℍ → ℂ)) with hQG
  set QE : ℕ → LaurentSeries ℂ := fun i => Φ (qExpansion 1 (JOneESNorm.coeffForm f' g' i : ℍ → ℂ)) with hQE
  have hQG0 : QG ≠ 0 := fun h => hqg (hΦ (by rw [map_zero]; exact h))
  have hQ40 : Q4 ≠ 0 := by
    intro h
    have : JOneESLevelOne.q4 = 0 := hΦ (by rw [map_zero]; exact h)
    have h0 := congrArg (PowerSeries.coeff 0) this
    rw [JOneESLevelOne.q4_coeff_zero, map_zero] at h0
    exact one_ne_zero h0

  have hrel' : ∑ i ∈ Finset.range (μ + 1), QE i * (QG ^ 11 * QF) ^ i * (QG ^ 11 * QG) ^ (μ - i) = 0 := by
    have := congrArg Φ hrel
    rw [map_sum, map_zero] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hQE, hQF, hQG, map_mul, map_pow, hqf', hqg']
  have hdiv := sum_div_pow_eq (n := μ) QE (QG ^ 11 * QF) (QG ^ 11 * QG)
    (mul_ne_zero (pow_ne_zero _ hQG0) hQG0) hrel'
  have hratio : (QG ^ 11 * QF) / (QG ^ 11 * QG) = QF / QG :=
    mul_div_mul_left _ _ (pow_ne_zero _ hQG0)
  rw [hratio] at hdiv

  set Xh : LaurentSeries ℂ := Q6 ^ 2 / Q4 ^ 3 with hXh
  have hQEi : ∀ i, QE i = Q4 ^ (3 * m) * ∑ b : Fin (m + 1), HahnSeries.C (c i b) * Xh ^ (b : ℕ) := by
    intro i
    simp only [hQE]
    rw [← hc i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [PowerSeries.smul_eq_C_mul, map_mul, map_mul, map_pow, map_pow, monomial_eq (Nat.lt_succ_iff.mp b.2) _ _ hQ40]
    simp only [Φ, HahnSeries.ofPowerSeries_C]
    ring

  have hsum : ∑ ib : Fin (μ + 1) × Fin (m + 1),
      c ib.1 ib.2 • (Xh ^ (ib.2 : ℕ) * (QF / QG) ^ (ib.1 : ℕ)) = 0 := by
    have h1 : Q4 ^ (3 * m) * ∑ i : Fin (μ + 1),
        (∑ b : Fin (m + 1), HahnSeries.C (c i b) * Xh ^ (b : ℕ)) * (QF / QG) ^ (i : ℕ) = 0 := by
      rw [Finset.mul_sum, ← hdiv, Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hQEi, mul_assoc]
    have h2 := (mul_eq_zero.mp h1).resolve_left (pow_ne_zero _ hQ40)
    rw [Fintype.sum_prod_type, ← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← HahnSeries.C_mul_eq_smul, mul_assoc]

  have hnz : ∃ b, c μ b ≠ 0 := by
    by_contra hall
    push Not at hall
    apply htop
    rw [← hc μ]
    exact Finset.sum_eq_zero fun b _ => by rw [hall b, zero_smul]

  obtain ⟨b₀, hb₀⟩ := hnz
  let v : Fin (μ + 1) × Fin (m + 1) → LaurentSeries ℚ :=
    fun ib => xq ^ (ib.2 : ℕ) * (intSeriesC ℚ pf / intSeriesC ℚ pg) ^ (ib.1 : ℕ)
  have hvmap : ∀ ib, HahnSeries.map (v ib) (algebraMap ℚ ℂ) = Xh ^ (ib.2 : ℕ) * (QF / QG) ^ (ib.1 : ℕ) := by
    intro ib
    rw [← coeffEmb_eq_map, map_mul, map_pow, map_pow, xq, map_div₀, map_div₀,
      coeffEmb_intSeriesC, coeffEmb_intSeriesC, coeffEmb_intSeriesC, coeffEmb_intSeriesC]
    have h4 : P4.map (Int.castRingHom ℂ) = JOneESLevelOne.q4 := isIntegralQExp_E4
    have h6 : P6.map (Int.castRingHom ℂ) = JOneESLevelOne.q6 := isIntegralQExp_E6
    have hf' : pf.map (Int.castRingHom ℂ) = qExpansion 1 (f : ℍ → ℂ) := hf
    have hg' : pg.map (Int.castRingHom ℂ) = qExpansion 1 (g : ℍ → ℂ) := hg
    simp only [map_pow, h4, h6, hf', hg']
    rfl
  have hdep : ¬ LinearIndependent ℂ (fun ib => HahnSeries.map (v ib) (algebraMap ℚ ℂ)) := by
    rw [Fintype.not_linearIndependent_iff]
    refine ⟨fun ib => c ib.1 ib.2, ?_, ⟨(Fin.last μ, b₀), by simpa using hb₀⟩⟩
    simp_rw [hvmap]
    exact hsum
  have hdepQ : ¬ LinearIndependent ℚ v := fun h => hdep (JOneESAlg.linearIndependent_map h)
  rw [Fintype.not_linearIndependent_iff] at hdepQ
  obtain ⟨d, hd, ib₁, hib₁⟩ := hdepQ
  exact ⟨m, d, ⟨ib₁, hib₁⟩, hd⟩

end Relation

theorem exists_transcendental_finiteDimensional (hT : ModularGroup.T ∈ Γ) :
    ∃ x : qExpFunctionFieldC ℚ Γ, Transcendental ℚ x ∧
      FiniteDimensional (IntermediateField.adjoin ℚ ({x} : Set (qExpFunctionFieldC ℚ Γ)))
        (qExpFunctionFieldC ℚ Γ) := by
  classical
  let F := qExpFunctionFieldC ℚ Γ
  let X₀ : F := ⟨xq, xq_mem⟩

  let φ : F →+* LaurentSeries ℚ := algebraMap F (LaurentSeries ℚ)
  have hφ : ∀ y : F, φ y = (y : LaurentSeries ℚ) := fun _ => rfl
  have hφQ : φ.comp (algebraMap ℚ F) = algebraMap ℚ (LaurentSeries ℚ) := Subsingleton.elim _ _
  have hX₀ : Transcendental ℚ X₀ := by
    rintro ⟨r, hr0, hr⟩
    refine xq_transcendental ⟨r, hr0, ?_⟩
    have := Polynomial.hom_eval₂ r (algebraMap ℚ F) φ X₀
    rw [hφQ] at this
    rw [Polynomial.aeval_def, show xq = φ X₀ from rfl, ← this, ← Polynomial.aeval_def, hr, map_zero]
  refine ⟨X₀, hX₀, ?_⟩
  let K₀ := IntermediateField.adjoin ℚ ({X₀} : Set F)
  let Xk : K₀ := ⟨X₀, IntermediateField.mem_adjoin_simple_self ℚ X₀⟩
  have hrat : ∀ e : ℚ, (((algebraMap ℚ K₀ e : K₀) : F) : LaurentSeries ℚ) = algebraMap ℚ (LaurentSeries ℚ) e := by
    intro e
    have h := RingHom.congr_fun (Subsingleton.elim
      ((φ.comp (algebraMap K₀ F)).comp (algebraMap ℚ K₀)) (algebraMap ℚ (LaurentSeries ℚ))) e
    rw [← h]
    rfl
  have : PerfectField K₀ := PerfectField.ofCharZero
  refine JOneESAlg.finiteDimensional_of_forall_aeval_eq_zero (Nat.card (JOneESNorm.Cos Γ)) ?_
  intro Y
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, hY⟩ := (mem_qExpFunctionFieldC_iff hT).mp Y.2
  obtain ⟨m, d, ⟨ib₀, hib₀⟩, hd⟩ := exists_rat_relation hT f g hf hg hg0

  let coef : Fin (Nat.card (JOneESNorm.Cos Γ) + 1) → K₀ :=
    fun i => ∑ b : Fin (m + 1), algebraMap ℚ K₀ (d (i, b)) * Xk ^ (b : ℕ)
  have hcoef : ∀ i, (((coef i : K₀) : F) : LaurentSeries ℚ) =
      ∑ b : Fin (m + 1), algebraMap ℚ (LaurentSeries ℚ) (d (i, b)) * xq ^ (b : ℕ) := by
    intro i
    simp only [coef]
    rw [IntermediateField.coe_sum, IntermediateField.coe_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [MulMemClass.coe_mul, MulMemClass.coe_mul, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow, hrat]
  let p : K₀[X] := ∑ i : Fin (Nat.card (JOneESNorm.Cos Γ) + 1), Polynomial.monomial (i : ℕ) (coef i)
  have hcoeff : ∀ i : Fin (Nat.card (JOneESNorm.Cos Γ) + 1), p.coeff i = coef i := by
    intro i
    simp only [p, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hji
      rw [ite_eq_right]
      exact fun h => hji (Fin.ext h)
  refine ⟨p, ?_, ?_, ?_⟩
  ·
    intro hp
    have h1 : coef ib₀.1 = 0 := by rw [← hcoeff, hp, Polynomial.coeff_zero]
    apply xq_transcendental
    let r : ℚ[X] := ∑ b : Fin (m + 1), Polynomial.monomial (b : ℕ) (d (ib₀.1, b))
    have hr0 : r ≠ 0 := by
      intro hr
      have := congrArg (fun q : ℚ[X] => q.coeff ib₀.2) hr
      simp only [r, finsetSum_coeff, coeff_monomial, Polynomial.coeff_zero] at this
      rw [Finset.sum_eq_single_of_mem ib₀.2 (Finset.mem_univ _)] at this
      · simp only [↓reduceIte] at this; exact hib₀ this
      · intro j _ hji; rw [ite_eq_right]; exact fun h => hji (Fin.ext h)
    refine ⟨r, hr0, ?_⟩
    have h2 : (((coef ib₀.1 : K₀) : F) : LaurentSeries ℚ) = 0 := by rw [h1]; rfl
    rw [hcoef] at h2
    rw [← h2]
    simp only [r, map_sum, Polynomial.aeval_monomial]
  ·
    exact natDegree_sum_le_of_forall_le _ _ fun i _ =>
      (natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp i.2)
  ·
    apply Subtype.val_injective
    rw [ZeroMemClass.coe_zero]
    have hd' : ∑ ib : Fin (Nat.card (JOneESNorm.Cos Γ) + 1) × Fin (m + 1),
        algebraMap ℚ (LaurentSeries ℚ) (d ib) *
          (xq ^ (ib.2 : ℕ) * (intSeriesC ℚ pf / intSeriesC ℚ pg) ^ (ib.1 : ℕ)) = 0 := by
      rw [← hd]
      refine Finset.sum_congr rfl fun ib _ => ?_
      rw [← HahnSeries.C_mul_eq_smul, HahnSeries.C_eq_algebraMap]
      congr 1
      exact RingHom.congr_fun (Subsingleton.elim _ _) _
    rw [← hd']
    simp only [p, map_sum, Polynomial.aeval_monomial]
    rw [IntermediateField.coe_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MulMemClass.coe_mul, SubmonoidClass.coe_pow, ← hY, IntermediateField.algebraMap_apply, hcoef,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring

end JOneESRat

end IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite

namespace ModularCurve.JOneES

open scoped MatrixGroups in

theorem exists_transcendental_finiteDimensional_qExpFunctionFieldC
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) [Γ.FiniteIndex]
    (hT : ModularGroup.T ∈ Γ) :
    ∃ x : ModularCurve.qExpFunctionFieldC ℚ Γ, Transcendental ℚ x ∧
      FiniteDimensional
        (IntermediateField.adjoin ℚ ({x} : Set (ModularCurve.qExpFunctionFieldC ℚ Γ)))
        (ModularCurve.qExpFunctionFieldC ℚ Γ) :=
  IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESRat.exists_transcendental_finiteDimensional hT

end ModularCurve.JOneES
