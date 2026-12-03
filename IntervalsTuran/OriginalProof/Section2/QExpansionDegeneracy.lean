/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptation and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Group conjugation and integral level raising adapt the fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a of TianyiPeng/fermats-last-theorem.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionJacobian
public import IntervalsTuran.OriginalProof.Section2.LaurentQExpansion
public import IntervalsTuran.OriginalProof.Vendor.TianyiHecke.HeckeOperator

@[expose] public section

/-! # Actual q-expansion degeneracy maps

The normalized translate f(z) ↦ f(ℓz) is a modular form for
ΓH(M) ∩ Γ₀(Mℓ). Its coefficients are proved by convergence and uniqueness
of the q-expansion, and its integral coefficients stay integral. Therefore
q ↦ q^ℓ really maps the original q-expansion field to the auxiliary field.
-/

set_option autoImplicit false
noncomputable section
open scoped MatrixGroups ModularForm Pointwise

namespace ModularCurve.HeckeDegeneracy

open UpperHalfPlane CongruenceSubgroup ModularCurve Matrix IntermediateField HahnSeries

section Group

variable {M : ℕ} {H : Subgroup (ZMod M)ˣ} {ℓ : ℕ}

def conjMat (ℓ : ℕ) (γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![γ 0 0, (ℓ : ℤ) * γ 0 1; γ 1 0 / ℓ, γ 1 1]

theorem det_conjMat (γ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ γ 1 0) : (conjMat ℓ γ).det = 1 := by
  obtain ⟨c, hc⟩ := h
  have hdet := Matrix.SpecialLinearGroup.det_coe γ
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

def conjSL (γ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ γ 1 0) : SL(2, ℤ) := ⟨conjMat ℓ γ, det_conjMat γ h⟩

@[scoped simp] theorem conjSL_apply_00 (γ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ γ 1 0) : conjSL γ h 0 0 = γ 0 0 := rfl
@[scoped simp] theorem conjSL_apply_01 (γ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ γ 1 0) :
    conjSL γ h 0 1 = (ℓ : ℤ) * γ 0 1 := rfl
@[scoped simp] theorem conjSL_apply_10 (γ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ γ 1 0) :
    conjSL γ h 1 0 = γ 1 0 / ℓ := rfl
@[scoped simp] theorem conjSL_apply_11 (γ : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ γ 1 0) : conjSL γ h 1 1 = γ 1 1 := rfl

theorem dvd_of_mem_Gamma0_mul {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (M * ℓ)) : (ℓ : ℤ) ∣ γ 1 0 := by
  rw [Gamma0_mem] at hγ
  have : ((M * ℓ : ℕ) : ℤ) ∣ γ 1 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hγ
  exact (show (ℓ : ℤ) ∣ ((M * ℓ : ℕ) : ℤ) from ⟨M, by push_cast; ring⟩).trans this

theorem conjSL_mem_Gamma0 {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 (M * ℓ)) (hℓ : ℓ ≠ 0) :
    conjSL γ (dvd_of_mem_Gamma0_mul hγ) ∈ Gamma0 M := by
  rw [Gamma0_mem]
  have hd : ((M * ℓ : ℕ) : ℤ) ∣ γ 1 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (Gamma0_mem.mp hγ)
  obtain ⟨c, hc⟩ := hd
  have hℓ' : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ
  have : (conjSL γ (dvd_of_mem_Gamma0_mul hγ)) 1 0 = M * c := by
    show γ 1 0 / ℓ = M * c
    rw [hc]; push_cast
    rw [show (M : ℤ) * ℓ * c = ℓ * (M * c) by ring]
    exact Int.mul_ediv_cancel_left _ hℓ'
  rw [this]; push_cast
  simp

theorem conjSL_mem_GammaH {γ : SL(2, ℤ)} (hγH : γ ∈ CohCarrier.GammaH M H)
    (hγ : γ ∈ Gamma0 (M * ℓ)) (hℓ : ℓ ≠ 0) :
    conjSL γ (dvd_of_mem_Gamma0_mul hγ) ∈ CohCarrier.GammaH M H := by
  rw [CohCarrier.mem_GammaH_iff] at hγH ⊢
  obtain ⟨hγ0, hH⟩ := hγH
  refine ⟨conjSL_mem_Gamma0 hγ hℓ, ?_⟩
  convert hH using 1
  rfl

theorem heckeDiag_mul_mul_inv {γ : SL(2, ℤ)} (h : (ℓ : ℤ) ∣ γ 1 0) (hℓ : ℓ ≠ 0) :
    ModularForm.heckeDiagMatrix ℓ * (γ : GL (Fin 2) ℝ) * (ModularForm.heckeDiagMatrix ℓ)⁻¹ =
      ((conjSL γ h : SL(2, ℤ)) : GL (Fin 2) ℝ) := by
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  obtain ⟨c, hc⟩ := h
  have hℓ' : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ
  have h10 : (conjSL γ ⟨c, hc⟩ : SL(2, ℤ)) 1 0 = c := by
    show γ 1 0 / ℓ = c
    rw [hc]; exact Int.mul_ediv_cancel_left _ hℓ'
  simp only [Matrix.GeneralLinearGroup.coe_mul, ModularForm.val_heckeDiagMatrix hℓ]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h10, hc] <;> ring

theorem inf_le_conj (hℓ : ℓ ≠ 0) :
    ((CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ) : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤
      ConjAct.toConjAct (ModularForm.heckeDiagMatrix ℓ)⁻¹ •
        (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) := by
  rintro x ⟨γ, hγ, rfl⟩
  obtain ⟨hγH, hγ0⟩ := Subgroup.mem_inf.mp hγ
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← ConjAct.toConjAct_inv, inv_inv,
    ConjAct.toConjAct_smul]
  exact ⟨_, conjSL_mem_GammaH hγH hγ0 hℓ, (heckeDiag_mul_mul_inv (dvd_of_mem_Gamma0_mul hγ0) hℓ).symm⟩

theorem T_mem_inf : ModularGroup.T ∈ CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ) := by
  refine Subgroup.mem_inf.mpr ⟨translation_mem_GammaH M H, ?_⟩
  rw [Gamma0_mem]
  simp [ModularGroup.T]

theorem one_mem_strictPeriods : (1 : ℝ) ∈ ((CohCarrier.GammaH M H : Subgroup SL(2, ℤ)) :
    Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (translation_mem_GammaH M H)]
  exact AddSubgroup.mem_zmultiples _

end Group

section LevelRaise

variable {M : ℕ} {H : Subgroup (ZMod M)ˣ} {ℓ : ℕ} [NeZero ℓ]

def levelRaise {k : ℤ} (f : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k) :
    ModularForm ((CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ) : Subgroup SL(2, ℤ)) :
      Subgroup (GL (Fin 2) ℝ)) k :=
  ((ℓ : ℂ) ^ (k - 1))⁻¹ •
    restrictForm (inf_le_conj (NeZero.ne ℓ)) (ModularForm.translate f (ModularForm.heckeDiagMatrix ℓ))

theorem levelRaise_apply {k : ℤ} (f : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k)
    (τ : ℍ) : levelRaise (ℓ := ℓ) f τ = f (ModularForm.heckeDiagMatrix ℓ • τ) := by
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  show ((ℓ : ℂ) ^ (k - 1))⁻¹ • ((⇑f ∣[k] ModularForm.heckeDiagMatrix ℓ) τ) = _
  rw [ModularForm.slash_heckeDiagMatrix_apply k (NeZero.ne ℓ), smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ (zpow_ne_zero _ hℓ), one_mul]

theorem coe_levelRaise {k : ℤ} (f : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k) :
    ⇑(levelRaise (ℓ := ℓ) f) = fun τ => f (ModularForm.heckeDiagMatrix ℓ • τ) :=
  funext (levelRaise_apply f)

theorem coeff_qExpansion_levelRaise {k : ℤ}
    (f : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k) (n : ℕ) :
    PowerSeries.coeff n (qExpansion 1 (levelRaise (ℓ := ℓ) f)) =
      if ℓ ∣ n then PowerSeries.coeff (n / ℓ) (qExpansion 1 f) else 0 := by
  have hp' : (1 : ℝ) ∈ (((CohCarrier.GammaH M H ⊓ Gamma0 (M * ℓ) :
      Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem T_mem_inf]
    exact AddSubgroup.mem_zmultiples _
  have : Fact (IsCusp OnePoint.infty
      (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods⟩
  apply (ModularFormClass.qExpansion_coeff_unique one_pos hp'
    (f := levelRaise (ℓ := ℓ) f) ?_ n).symm
  intro τ
  rw [levelRaise_apply]
  have hq : Function.Periodic.qParam 1 ((ModularForm.heckeDiagMatrix ℓ • τ : ℍ) : ℂ) =
      Function.Periodic.qParam 1 τ ^ ℓ := by
    simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul,
      ModularForm.coe_heckeDiagMatrix_smul (NeZero.ne ℓ)]
    congr 1
    push_cast
    ring
  have hs := hasSum_qExpansion one_pos
    (SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods)
    (ModularFormClass.holo f) (ModularFormClass.bdd_at_infty f)
    (ModularForm.heckeDiagMatrix ℓ • τ)
  simp_rw [hq, ← pow_mul] at hs
  have hinj : Function.Injective (fun m : ℕ => ℓ * m) := mul_right_injective₀ (NeZero.ne ℓ)
  have hsupp : ∀ x ∉ Set.range (fun m : ℕ => ℓ * m),
      (if ℓ ∣ x then (qExpansion 1 f).coeff (x / ℓ) else 0) •
        Function.Periodic.qParam 1 τ ^ x = 0 := by
    intro x hx
    have hdiv : ¬ ℓ ∣ x := by
      rintro ⟨e, rfl⟩
      exact hx ⟨e, rfl⟩
    simp [hdiv]
  refine (hinj.hasSum_iff hsupp).mp ?_
  convert hs using 1
  ext m
  simp [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne ℓ))]

def expandInt (ℓ : ℕ) (p : PowerSeries ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => if ℓ ∣ n then PowerSeries.coeff (n / ℓ) p else 0

omit [NeZero ℓ] in
theorem coeff_expandInt (p : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n (expandInt ℓ p) = if ℓ ∣ n then PowerSeries.coeff (n / ℓ) p else 0 := by
  rw [expandInt, PowerSeries.coeff_mk]

theorem isIntegralQExp_levelRaise {k : ℤ}
    {f : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k} {pf : PowerSeries ℤ}
    (hf : IsIntegralQExp f pf) : IsIntegralQExp (levelRaise (ℓ := ℓ) f) (expandInt ℓ pf) := by
  rw [isIntegralQExp_iff]
  intro n
  rw [coeff_expandInt, coeff_qExpansion_levelRaise]
  split_ifs with h
  · exact hf.coeff _
  · simp

theorem intSeriesC_expandInt (K : Type*) [Field K] (p : PowerSeries ℤ) :
    intSeriesC K (expandInt ℓ p) = qExpand K ℓ (intSeriesC K p) := by
  ext m
  simp only [intSeriesC]
  by_cases hdvd : (ℓ : ℤ) ∣ m
  · obtain ⟨j, rfl⟩ := hdvd
    rw [qExpand_coeff_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    have hℓ0 : (0 : ℤ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
    by_cases hj : j < 0
    · rw [if_pos hj, if_pos (mul_neg_of_pos_of_neg hℓ0 hj)]
    · rw [if_neg hj, if_neg (by push Not at hj ⊢; positivity)]
      simp only [PowerSeries.coeff_map, coeff_expandInt]
      have hj' : 0 ≤ j := le_of_not_gt hj
      have h1 : ((ℓ : ℤ) * j).natAbs = ℓ * j.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [h1, if_pos (Dvd.intro _ rfl), Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne ℓ))]
  · rw [qExpand_coeff_of_not_dvd ℓ _ hdvd, PowerSeries.coeff_coe]
    split_ifs with hm
    · rfl
    · rw [PowerSeries.coeff_map, coeff_expandInt, if_neg, map_zero]
      rintro ⟨c, hc⟩
      apply hdvd
      refine ⟨c, ?_⟩
      have : (m.natAbs : ℤ) = m := Int.natAbs_of_nonneg (le_of_not_gt hm)
      rw [← this, hc]; push_cast; ring

/-- Substitution q ↦ q^ℓ maps the original field into the actual auxiliary level. -/
theorem qExpand_mem_xHTopFunctionFieldC (K : Type*) [Field K]
    {y : LaurentSeries K} (hy : y ∈ xHFunctionFieldC K M H) :
    qExpand K ℓ y ∈ xHTopFunctionFieldC K M H (M * ℓ) := by
  suffices h : xHFunctionFieldC K M H ≤
      (xHTopFunctionFieldC K M H (M * ℓ)).comap (qExpandAlgHomC K ℓ) from h hy
  change IntermediateField.adjoin K (intFormRatiosC K (CohCarrier.GammaH M H)) ≤ _
  rw [IntermediateField.adjoin_le_iff]
  rintro _ ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩
  change qExpand K ℓ (intSeriesC K pf / intSeriesC K pg) ∈ xHTopFunctionFieldC K M H (M * ℓ)
  rw [map_div₀, ← intSeriesC_expandInt, ← intSeriesC_expandInt]
  have hg0' : intSeriesC K (expandInt ℓ pg) ≠ 0 := by
    rw [intSeriesC_expandInt]
    exact fun h => hg0 (qExpand_injective ℓ (by rw [h, map_zero]))
  exact div_mem_qExpFunctionFieldC (levelRaise (ℓ := ℓ) f) (levelRaise (ℓ := ℓ) g)
    (isIntegralQExp_levelRaise hf) (isIntegralQExp_levelRaise hg) hg0'

end LevelRaise

end ModularCurve.HeckeDegeneracy
