/-
Copyright 2026 Anthropic, PBC. Retained upstream notices apply.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem, fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_qExpand_norm_heckeBetaHBar.
This specialization uses the actual Gamma-zero degeneracy maps and the
proved Atkin-Lehner involution and relative degree; no operator inputs remain.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionAtkinLehner
public import IntervalsTuran.OriginalProof.Section2.GammaZeroHeckeDegree

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
open ModularCurve HahnSeries
open ModularCurve.HeckeCorrespondence
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace KroneckerNormTop
local notation "Qb" => AlgebraicClosure ℚ
local instance normBaseChangeAlgebra (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra Qb (laurentBaseChange Qb F₀) :=
  (laurentBaseChange Qb F₀).toSubalgebra.algebra
section TestElement

open ModularForm UpperHalfPlane EisensteinSeries
open scoped MatrixGroups ModularForm

def P4 : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else 240 * (ArithmeticFunction.sigma 3 m : ℤ)

def P6 : PowerSeries ℤ :=
  PowerSeries.mk fun m => if m = 0 then 1 else -504 * (ArithmeticFunction.sigma 5 m : ℤ)

theorem isIntegralQExp_E4 : IsIntegralQExp (E₄ : ℍ → ℂ) P4 := by
  rw [isIntegralQExp_iff]
  intro n
  rw [E_qExpansion_coeff (by norm_num) (by decide) n, P4, PowerSeries.coeff_mk]
  split_ifs with h
  · simp
  · rw [show _root_.bernoulli 4 = -1 / 30 by decide +kernel]
    push_cast
    ring

theorem isIntegralQExp_E6 : IsIntegralQExp (E₆ : ℍ → ℂ) P6 := by
  rw [isIntegralQExp_iff]
  intro n
  rw [E_qExpansion_coeff (by norm_num) (by decide) n, P6, PowerSeries.coeff_mk]
  split_ifs with h
  · simp
  · rw [show _root_.bernoulli 6 = 1 / 42 by decide +kernel]
    push_cast
    ring

variable (Γ : Subgroup SL(2, ℤ))

def A12 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 12 :=
  restrictForm (Subgroup.map_le_range _ Γ) ((E₄.pow 3).mcast (by norm_num))

def B12 : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) 12 :=
  restrictForm (Subgroup.map_le_range _ Γ) ((E₆.pow 2).mcast (by norm_num))

theorem isIntegralQExp_A12 : IsIntegralQExp (A12 Γ : ℍ → ℂ) (P4 ^ 3) := by
  rw [IsIntegralQExp, A12, coe_restrictForm, map_pow, isIntegralQExp_E4]
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

theorem isIntegralQExp_B12 : IsIntegralQExp (B12 Γ : ℍ → ℂ) (P6 ^ 2) := by
  rw [IsIntegralQExp, B12, coe_restrictForm, map_pow, isIntegralQExp_E6]
  rw [ModularForm.qExpansion_mcast, ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]

theorem constantCoeff_P4 : PowerSeries.constantCoeff P4 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, P4, PowerSeries.coeff_mk]; simp

theorem constantCoeff_P6 : PowerSeries.constantCoeff P6 = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, P6, PowerSeries.coeff_mk]; simp

theorem coeff_one_P4 : PowerSeries.coeff 1 P4 = 240 := by
  rw [P4, PowerSeries.coeff_mk]; simp [ArithmeticFunction.sigma_one]

theorem coeff_one_P6 : PowerSeries.coeff 1 P6 = -504 := by
  rw [P6, PowerSeries.coeff_mk]; simp [ArithmeticFunction.sigma_one]

def A4Q : PowerSeries ℚ := (P4 ^ 3).map (Int.castRingHom ℚ)

def B6Q : PowerSeries ℚ := (P6 ^ 2).map (Int.castRingHom ℚ)

theorem constantCoeff_A4Q : PowerSeries.constantCoeff A4Q = 1 := by
  rw [A4Q, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_P4, one_pow, map_one]

theorem constantCoeff_B6Q : PowerSeries.constantCoeff B6Q = 1 := by
  rw [B6Q, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_P6, one_pow, map_one]

theorem coeff_one_A4Q : PowerSeries.coeff 1 A4Q = 720 := by
  rw [A4Q, PowerSeries.coeff_map, PowerSeries.coeff_one_pow, coeff_one_P4, constantCoeff_P4]
  norm_num

theorem coeff_one_B6Q : PowerSeries.coeff 1 B6Q = -1008 := by
  rw [B6Q, PowerSeries.coeff_map, PowerSeries.coeff_one_pow, coeff_one_P6, constantCoeff_P6]
  norm_num

theorem isUnit_A4Q : IsUnit A4Q :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_A4Q]; exact isUnit_one)

def XQ : PowerSeries ℚ := B6Q * ↑(isUnit_A4Q.unit⁻¹)

theorem XQ_mul_A : XQ * A4Q = B6Q := by
  rw [XQ, mul_assoc, IsUnit.val_inv_mul, mul_one]

theorem coeff_one_XQ : PowerSeries.coeff 1 XQ = -1728 := by
  have h0 : PowerSeries.constantCoeff XQ = 1 := by
    have h := congrArg PowerSeries.constantCoeff XQ_mul_A
    rw [map_mul, constantCoeff_A4Q, mul_one, constantCoeff_B6Q] at h
    exact h
  have h1 := congrArg (PowerSeries.coeff 1) XQ_mul_A
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton] at h1
  simp only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff_apply, h0, one_mul, coeff_one_A4Q,
    constantCoeff_A4Q, mul_one, coeff_one_B6Q] at h1
  linarith

def xq : LaurentSeries ℚ := intSeriesC ℚ (P6 ^ 2) / intSeriesC ℚ (P4 ^ 3)

theorem intSeriesC_ne_zero_of_constantCoeff {K : Type*} [Field K] [CharZero K] {p : PowerSeries ℤ}
    (hp : PowerSeries.constantCoeff p = 1) : intSeriesC K p ≠ 0 := by
  intro h
  have := congrArg (fun z : LaurentSeries K => z.coeff 0) h
  simp only [intSeriesC, HahnSeries.coeff_zero] at this
  rw [PowerSeries.coeff_coe] at this
  simp only [lt_self_iff_false, ↓reduceIte, Int.natAbs_zero, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, hp, map_one, one_ne_zero] at this

theorem intSeriesC_P4_cube_ne_zero : intSeriesC ℚ (P4 ^ 3) ≠ 0 :=
  intSeriesC_ne_zero_of_constantCoeff (by rw [map_pow, constantCoeff_P4, one_pow])

theorem xq_mem : xq ∈ qExpFunctionFieldC ℚ Γ :=
  div_mem_qExpFunctionFieldC (B12 Γ) (A12 Γ) (isIntegralQExp_B12 Γ) (isIntegralQExp_A12 Γ)
    intSeriesC_P4_cube_ne_zero

theorem xq_eq : xq = HahnSeries.ofPowerSeries ℤ ℚ XQ := by
  rw [xq, div_eq_iff intSeriesC_P4_cube_ne_zero, intSeriesC, intSeriesC, ← map_mul]
  change _ = HahnSeries.ofPowerSeries ℤ ℚ (XQ * A4Q)
  rw [XQ_mul_A]
  rfl

theorem xq_coeff_one : xq.coeff 1 = -1728 := by
  rw [xq_eq, show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, HahnSeries.ofPowerSeries_apply_coeff, coeff_one_XQ]

end TestElement

section Bar
variable (M : ℕ) [NeZero M] (ℓ : ℕ) [Fact ℓ.Prime]
abbrev KK : Type _ := xHFunctionFieldBar M ⊤
abbrev EEt : Type _ := laurentBaseChange Qb (xHTopFunctionFieldC ℚ M ⊤ (M * ℓ))
variable {M ℓ}
def ALSpec (_hℓM : ¬ ℓ ∣ M) (w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ) : Prop :=
  (∀ x : KK M, w (alpha Qb M ⊤ ℓ x) = beta Qb M ⊤ ℓ x) ∧
    (∀ x : KK M, w (beta Qb M ⊤ ℓ x) = alpha Qb M ⊤ ℓ x)
theorem exists_AL (hℓM : ¬ ℓ ∣ M) :
    ∃ w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ, ALSpec hℓM w :=
  exists_atkinLehner_top M ℓ hℓM
end Bar

section Norm

def Om (_ℓ : ℕ) : Type := AlgebraicClosure (LaurentSeries Qb)

variable (ℓ : ℕ) in
scoped instance : Field (Om ℓ) := inferInstanceAs (Field (AlgebraicClosure (LaurentSeries Qb)))

variable (ℓ : ℕ) in
scoped instance : IsAlgClosed (Om ℓ) := inferInstanceAs (IsAlgClosed (AlgebraicClosure (LaurentSeries Qb)))

def ιE (ℓ : ℕ) : LaurentSeries Qb →+* Om ℓ :=
  algebraMap (LaurentSeries Qb) (AlgebraicClosure (LaurentSeries Qb))

theorem ιE_injective (ℓ : ℕ) : Function.Injective (ιE ℓ) :=
  (algebraMap (LaurentSeries Qb) (AlgebraicClosure (LaurentSeries Qb))).injective

variable (M : ℕ) [NeZero M] (ℓ : ℕ) [Fact ℓ.Prime]

@[reducible] def algAlongAlpha : Algebra (KK M) (EEt M ℓ) :=
  algebraAlong (alpha Qb M ⊤ ℓ)

@[reducible] def algAlphaOm : Algebra (KK M) (Om ℓ) :=
  (((ιE ℓ).comp (algebraMap (EEt M ℓ) (LaurentSeries Qb))).comp
    (beta Qb M ⊤ ℓ).toRingHom).toAlgebra

attribute [local instance] algAlongAlpha algAlphaOm

theorem finrank_alpha (hℓM : ¬ ℓ ∣ M) : Module.finrank (KK M) (EEt M ℓ) = ℓ + 1 :=
  gammaZero_finrankAlong_alpha Qb M ℓ hℓM

theorem finiteDimensional_alpha (hℓM : ¬ ℓ ∣ M) : FiniteDimensional (KK M) (EEt M ℓ) :=
  alpha_finite Qb M ⊤ ℓ

theorem algebraMap_KE_apply (f : KK M) :
    algebraMap (KK M) (EEt M ℓ) f = alpha Qb M ⊤ ℓ f := rfl

omit [NeZero M] [Fact ℓ.Prime] in
theorem algebraMap_ELS_apply (x : EEt M ℓ) :
    algebraMap (EEt M ℓ) (LaurentSeries Qb) x = ↑x := rfl

theorem algebraMap_KOm_apply (f : KK M) :
    algebraMap (KK M) (Om ℓ) f = ιE ℓ ((beta Qb M ⊤ ℓ f : EEt M ℓ) : LaurentSeries Qb) := rfl

theorem sigmaLast_comm (f : KK M) :
    ((ιE ℓ).comp ((qExpand Qb ℓ).comp (algebraMap (EEt M ℓ) (LaurentSeries Qb))))
      (algebraMap (KK M) (EEt M ℓ) f) = algebraMap (KK M) (Om ℓ) f := by
  rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_KE_apply, algebraMap_ELS_apply,
    algebraMap_KOm_apply, coe_alpha, coe_beta Qb M ⊤ ℓ]

variable {M ℓ}

def sigmaTwist {hℓM : ¬ ℓ ∣ M} (w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ)
    (hw : ALSpec hℓM w) (c : Qbˣ) (hc : c ^ ℓ = 1) : EEt M ℓ →ₐ[KK M] Om ℓ where
  toRingHom := (ιE ℓ).comp ((qTwist c).comp
    ((algebraMap (EEt M ℓ) (LaurentSeries Qb)).comp w.toAlgHom.toRingHom))
  commutes' f := by
    show ιE ℓ (qTwist c ((w (alpha Qb M ⊤ ℓ f) : EEt M ℓ) : LaurentSeries Qb)) =
      ιE ℓ ((beta Qb M ⊤ ℓ f : EEt M ℓ) : LaurentSeries Qb)
    rw [hw.1, coe_beta Qb M ⊤ ℓ, qTwist_qExpand, zpow_natCast, hc, qTwist_one_apply]

theorem sigmaTwist_apply {hℓM : ¬ ℓ ∣ M} (w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ)
    (hw : ALSpec hℓM w) (c : Qbˣ) (hc : c ^ ℓ = 1) (v : EEt M ℓ) :
    sigmaTwist w hw c hc v = ιE ℓ (qTwist c ((w v : EEt M ℓ) : LaurentSeries Qb)) := rfl

variable (M ℓ) in

def sigmaLast : EEt M ℓ →ₐ[KK M] Om ℓ where
  toRingHom := (ιE ℓ).comp ((qExpand Qb ℓ).comp (algebraMap (EEt M ℓ) (LaurentSeries Qb)))
  commutes' := sigmaLast_comm M ℓ

theorem sigmaLast_apply (v : EEt M ℓ) :
    sigmaLast M ℓ v = ιE ℓ (qExpand Qb ℓ (v : LaurentSeries Qb)) := by
  show ((ιE ℓ).comp ((qExpand Qb ℓ).comp (algebraMap (EEt M ℓ) (LaurentSeries Qb)))) v = _
  rw [RingHom.comp_apply, RingHom.comp_apply, algebraMap_ELS_apply]

theorem zeta_pow_pow {ζ : Qbˣ} (hζ : IsPrimitiveRoot ζ ℓ) (j : ℕ) : (ζ ^ j) ^ ℓ = 1 := by
  rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]

def emb {ζ : Qbˣ} (hζ : IsPrimitiveRoot ζ ℓ) {hℓM : ¬ ℓ ∣ M}
    (w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ) (hw : ALSpec hℓM w) :
    Option (Fin ℓ) → (EEt M ℓ →ₐ[KK M] Om ℓ)
  | none => sigmaLast M ℓ
  | some j => sigmaTwist w hw (ζ ^ (j : ℕ)) (zeta_pow_pow hζ j)

theorem emb_none_apply {ζ : Qbˣ} (hζ : IsPrimitiveRoot ζ ℓ)
    {hℓM : ¬ ℓ ∣ M} (w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ) (hw : ALSpec hℓM w) (v : EEt M ℓ) :
    emb hζ w hw none v = ιE ℓ (qExpand Qb ℓ (v : LaurentSeries Qb)) :=
  sigmaLast_apply v

theorem emb_some_apply {ζ : Qbˣ} (hζ : IsPrimitiveRoot ζ ℓ)
    {hℓM : ¬ ℓ ∣ M} (w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ) (hw : ALSpec hℓM w) (j : Fin ℓ) (v : EEt M ℓ) :
    emb hζ w hw (some j) v = ιE ℓ (qTwist (ζ ^ (j : ℕ)) ((w v : EEt M ℓ) : LaurentSeries Qb)) :=
  rfl

variable (M) in

def x1 : KK M :=
  ⟨coeffEmb Qb xq, coeffEmb_mem_laurentBaseChange Qb (xq_mem (CohCarrier.GammaH M ⊤))⟩

omit [Fact ℓ.Prime] in
theorem coe_x1_coeff_one : ((x1 M : KK M) : LaurentSeries Qb).coeff 1 = -1728 := by
  show (coeffEmb Qb xq).coeff 1 = -1728
  rw [coeffEmb_coeff, xq_coeff_one, map_neg]
  norm_num

def x0 (_hℓM : ¬ ℓ ∣ M) : KK M := x1 M

theorem w_beta_x0 {hℓM : ¬ ℓ ∣ M} {w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ} (hw : ALSpec hℓM w) :
    ((w (beta Qb M ⊤ ℓ (x0 hℓM)) : EEt M ℓ) : LaurentSeries Qb) =
      ((x1 M : KK M) : LaurentSeries Qb) := by
  rw [hw.2, coe_alpha, x0]

theorem emb_injective {ζ : Qbˣ} (hζ : IsPrimitiveRoot ζ ℓ)
    {hℓM : ¬ ℓ ∣ M} (w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ) (hw : ALSpec hℓM w) :
    Function.Injective (emb hζ w hw) := by
  have hprime : ℓ.Prime := Fact.out
  have hζ' : IsPrimitiveRoot (ζ : Qb) ℓ := IsPrimitiveRoot.coe_units_iff.mpr hζ

  let cf : Option (Fin ℓ) → Qb := fun o => Option.elim o (0 : Qb) (fun j => ((ζ : Qb) ^ (j : ℕ)) * (-1728))
  have key : ∀ o : Option (Fin ℓ), ∃ s : LaurentSeries Qb,
      emb hζ w hw o (beta Qb M ⊤ ℓ (x0 hℓM)) = ιE ℓ s ∧ s.coeff 1 = cf o := by
    rintro (_ | j)
    · refine ⟨qExpand Qb ℓ (qExpand Qb ℓ ((x0 hℓM : KK M) : LaurentSeries Qb)), ?_, ?_⟩
      · rw [emb_none_apply, coe_beta Qb M ⊤ ℓ]
      · show (qExpand Qb ℓ (qExpand Qb ℓ _)).coeff 1 = 0
        refine qExpand_coeff_of_not_dvd ℓ _ fun h => ?_
        have h2 : (ℓ : ℤ) = 1 := Int.eq_one_of_dvd_one (by positivity) h
        exact hprime.one_lt.ne' (by exact_mod_cast h2)
    · refine ⟨qTwist (ζ ^ (j : ℕ)) ((x1 M : KK M) : LaurentSeries Qb), ?_, ?_⟩
      · rw [emb_some_apply, w_beta_x0 hw]
      · show (qTwist (ζ ^ (j : ℕ)) _).coeff 1 = (ζ : Qb) ^ (j : ℕ) * (-1728)
        rw [qTwist_coeff, coe_x1_coeff_one, zpow_one, Units.val_pow_eq_pow_val]
  intro o₁ o₂ h
  obtain ⟨s₁, hs₁, hc₁⟩ := key o₁
  obtain ⟨s₂, hs₂, hc₂⟩ := key o₂
  have hs : s₁ = s₂ := ιE_injective ℓ (by rw [← hs₁, ← hs₂, h])
  rw [hs] at hc₁
  have hc : cf o₁ = cf o₂ := hc₁.symm.trans hc₂
  have hz : ∀ j : ℕ, (ζ : Qb) ^ j * (-1728) ≠ 0 := fun j =>
    mul_ne_zero (pow_ne_zero _ (Units.ne_zero ζ)) (by norm_num)
  rcases o₁ with _ | j₁ <;> rcases o₂ with _ | j₂
  · rfl
  · exact absurd hc.symm (hz _)
  · exact absurd hc (hz _)
  · have hv : (ζ : Qb) ^ (j₁ : ℕ) = (ζ : Qb) ^ (j₂ : ℕ) :=
      mul_right_cancel₀ (by norm_num : (-1728 : Qb) ≠ 0) hc
    exact congrArg some (Fin.ext (hζ'.pow_inj j₁.2 j₂.2 hv))

theorem emb_bijective {ζ : Qbˣ} (hζ : IsPrimitiveRoot ζ ℓ)
    {hℓM : ¬ ℓ ∣ M} (w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ) (hw : ALSpec hℓM w) :
    Function.Bijective (emb hζ w hw) := by
  haveI := finiteDimensional_alpha M ℓ hℓM
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨emb_injective hζ w hw, ?_⟩
  rw [Fintype.card_option, Fintype.card_fin, AlgHom.card, finrank_alpha M ℓ hℓM]

theorem qExpand_norm {ζ : Qbˣ} (hζ : IsPrimitiveRoot ζ ℓ)
    {hℓM : ¬ ℓ ∣ M} (w : EEt M ℓ ≃ₐ[Qb] EEt M ℓ) (hw : ALSpec hℓM w) (v : EEt M ℓ) :
    qExpand Qb ℓ ((Algebra.norm (KK M) v : KK M) : LaurentSeries Qb)
      = (∏ j ∈ Finset.range ℓ, qTwist (ζ ^ j) ((w v : EEt M ℓ) : LaurentSeries Qb))
        * qExpand Qb ℓ (v : LaurentSeries Qb) := by
  haveI := finiteDimensional_alpha M ℓ hℓM
  apply ιE_injective ℓ
  have h1 := Algebra.norm_eq_prod_embeddings (K := KK M) (L := EEt M ℓ) (E := Om ℓ) v
  have h2 : algebraMap (KK M) (Om ℓ) (Algebra.norm (KK M) v)
      = ιE ℓ (qExpand Qb ℓ ((Algebra.norm (KK M) v : KK M) : LaurentSeries Qb)) := by
    rw [algebraMap_KOm_apply, coe_beta Qb M ⊤ ℓ]
  rw [← h2, h1, ← (emb_bijective hζ w hw).prod_comp (fun σ => σ v), Fintype.prod_option,
    map_mul, map_prod, Finset.prod_range]
  simp only [emb_none_apply, emb_some_apply]
  exact mul_comm _ _

end Norm

end KroneckerNormTop

namespace ModularCurve.HeckeCorrespondence
open KroneckerNormTop
local notation "Qb" => AlgebraicClosure ℚ
local instance rootNormBaseChangeAlgebra (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra Qb (laurentBaseChange Qb F₀) :=
  (laurentBaseChange Qb F₀).toSubalgebra.algebra
/-- The literal norm of beta(f) along alpha on the original Gamma-zero
q-expansion fields. Its p+1 embeddings have all been constructed. -/
theorem qExpand_norm_beta_top (M : ℕ) [NeZero M] (p : ℕ) [Fact p.Prime]
    (hpM : ¬ p ∣ M) (ζ : Qbˣ) (hζ : IsPrimitiveRoot ζ p)
    (f : xHFunctionFieldBar M ⊤) :
    qExpand Qb p
        ((letI := algebraAlong (alpha Qb M ⊤ p)
          Algebra.norm (xHFunctionFieldBar M ⊤) (beta Qb M ⊤ p f) :
            xHFunctionFieldBar M ⊤) : LaurentSeries Qb) =
      (∏ b ∈ Finset.range p, qTwist (ζ ^ b) (f : LaurentSeries Qb)) *
        qExpand Qb p (qExpand Qb p (f : LaurentSeries Qb)) := by
  obtain ⟨w, hw⟩ := KroneckerNormTop.exists_AL (M := M) (ℓ := p) hpM
  have hn := KroneckerNormTop.qExpand_norm hζ w hw (beta Qb M ⊤ p f)
  rw [hw.2, coe_alpha, coe_beta] at hn
  exact hn
end ModularCurve.HeckeCorrespondence

#print axioms ModularCurve.HeckeCorrespondence.qExpand_norm_beta_top
