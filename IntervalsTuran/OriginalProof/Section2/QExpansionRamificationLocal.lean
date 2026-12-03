/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Complete fixed upstream source and source hashes are retained under
verification/resume-work/abel/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionComplexPlaces
public import IntervalsTuran.OriginalProof.Section2.AnalyticJOrbifoldMultiplicity
public import IntervalsTuran.OriginalProof.Section2.HolomorphicQuotientIntegralOverJ
public import IntervalsTuran.OriginalProof.Section2.QExpansionJFinite
public import IntervalsTuran.OriginalProof.Section2.OrbitStabilizerIndex

/-! # Local orders of the actual j element at analytic places

The same Laurent-series j element is realized by the classical modular
function. Its normalized valuation order times the analytic ramification
factor equals half the full modular stabilizer cardinal.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

open IntervalsTuran.OriginalProof.Section2
open UpperHalfPlane AlgebraicCurve Filter
open scoped MatrixGroups Topology Manifold

namespace ModularCurve.ComplexPlaceDictionaryOf.RamEqCard

abbrev pm (Γ : Subgroup SL(2, ℤ)) : Subgroup SL(2, ℤ) := Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ))

theorem le_pm (Γ : Subgroup SL(2, ℤ)) : Γ ≤ pm Γ := le_sup_left

theorem neg_one_mem_pm (Γ : Subgroup SL(2, ℤ)) : (-1 : SL(2, ℤ)) ∈ pm Γ :=
  Subgroup.mem_sup_right (Subgroup.mem_zpowers _)

scoped instance normal_zpowers_neg_one : (Subgroup.zpowers (-1 : SL(2, ℤ))).Normal := by
  refine ⟨fun a ha g => ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  have hc : g * (-1 : SL(2, ℤ)) ^ k * g⁻¹ = (-1) ^ k := by
    rw [((Commute.neg_one_right g).zpow_right k).eq, mul_assoc, mul_inv_cancel, mul_one]
  rw [hc]
  exact Subgroup.zpow_mem _ (Subgroup.mem_zpowers _) k

theorem mem_zpowers_neg_one_iff (a : SL(2, ℤ)) :
    a ∈ Subgroup.zpowers (-1 : SL(2, ℤ)) ↔ a = 1 ∨ a = -1 := by
  constructor
  · intro ha
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
    rcases Int.even_or_odd k with hk | hk
    · left; rw [hk.neg_one_zpow]
    · right; rw [hk.neg_one_zpow]
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact Subgroup.mem_zpowers _

theorem mem_pm_iff (Γ : Subgroup SL(2, ℤ)) (γ : SL(2, ℤ)) : γ ∈ pm Γ ↔ γ ∈ Γ ∨ -γ ∈ Γ := by
  constructor
  · intro h
    have h' : γ ∈ ((pm Γ : Subgroup SL(2, ℤ)) : Set SL(2, ℤ)) := h
    rw [pm, Subgroup.mul_normal] at h'
    obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h'
    rcases (mem_zpowers_neg_one_iff b).mp hb with rfl | rfl
    · left; simpa using ha
    · right; simpa using ha
  · rintro (h | h)
    · exact le_pm Γ h
    · have : γ = -γ * (-1) := by simp
      rw [this]
      exact mul_mem (le_pm Γ h) (neg_one_mem_pm Γ)

scoped instance (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] : (pm Γ).FiniteIndex :=
  Subgroup.finiteIndex_of_le (le_pm Γ)

scoped instance finite_stabilizer_SL (σ : ℍ) : Finite (MulAction.stabilizer SL(2, ℤ) σ) := by
  have hfin := ProperlyDiscontinuousSMul.finite_stabilizer (Γ := 𝒮ℒ) σ
  have : Finite (MulAction.stabilizer (𝒮ℒ) σ) := hfin
  refine Finite.of_injective
    (fun γ => (⟨⟨Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)), ⟨γ, rfl⟩⟩, γ.2⟩ :
      MulAction.stabilizer (𝒮ℒ) σ)) ?_
  intro a b h
  have := congrArg (fun x : MulAction.stabilizer (𝒮ℒ) σ => ((x : 𝒮ℒ) : GL (Fin 2) ℝ)) h
  exact Subtype.ext (Matrix.SpecialLinearGroup.mapGL_injective this)

scoped instance finite_stabilizer_sub (Γ' : Subgroup SL(2, ℤ)) (σ : ℍ) :
    Finite (MulAction.stabilizer Γ' σ) := by
  refine Finite.of_injective
    (fun γ => (⟨((γ : Γ') : SL(2, ℤ)), γ.2⟩ : MulAction.stabilizer SL(2, ℤ) σ)) ?_
  intro a b h
  have := congrArg (fun x : MulAction.stabilizer SL(2, ℤ) σ => (x : SL(2, ℤ))) h
  exact Subtype.ext (Subtype.ext this)

def jfun : ℍ → ℂ := fun z => (ModularForm.E₄ : ℍ → ℂ) z ^ 3 / ModularForm.discriminant z

theorem jfun_smul (g : SL(2, ℤ)) (z : ℍ) : jfun (g • z) = jfun z :=
  HolomorphicModularFunctions.j_smul_eq g z

theorem exists_smul_eq_of_jfun_eq {σ τ : ℍ} (h : jfun σ = jfun τ) : ∃ g : SL(2, ℤ), g • τ = σ :=
  ModularCurve.exists_smul_eq_of_E4_cube_div_discriminant_eq τ σ h.symm

variable {Γ : Subgroup SL(2, ℤ)} {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}

abbrev CF (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) : Type := ↥(laurentBaseChange ℂ F₀)

theorem exists_coe_eq_jqModC (Γ : Subgroup SL(2, ℤ)) (F₀ : IntermediateField ℚ (LaurentSeries ℚ))
    (hF : F₀ = qExpFunctionFieldC ℚ Γ) : ∃ x : CF F₀, (x : LaurentSeries ℂ) = jqModC ℂ := by
  have hmem : jqModC ℚ ∈ F₀ := by
    rw [hF]
    exact intFormRatiosC_subset ℚ Γ (jqModC_mem_intFormRatiosC ℚ Γ)
  refine ⟨⟨coeffEmb ℂ (jqModC ℚ), coeffEmb_mem_laurentBaseChange ℂ hmem⟩, ?_⟩
  show coeffEmb ℂ (jqModC ℚ) = jqModC ℂ
  exact map_jqModC (algebraMap ℚ ℂ)

theorem sub_algebraMap_ne_zero (x : CF F₀) (hx : (x : LaurentSeries ℂ) = jqModC ℂ) (c : ℂ) :
    x - algebraMap ℂ (CF F₀) c ≠ 0 := by
  intro h
  have h1 : ((x - algebraMap ℂ (CF F₀) c : CF F₀) : LaurentSeries ℂ) = 0 := by rw [h]; rfl
  have h2 : ((x - algebraMap ℂ (CF F₀) c : CF F₀) : LaurentSeries ℂ) =
      jqModC ℂ - algebraMap ℂ (LaurentSeries ℂ) c := by
    rw [← hx]; rfl
  have h3 := congrArg (fun y : LaurentSeries ℂ => y.coeff (-1)) (h1.symm.trans h2)
  simp only [HahnSeries.coeff_zero, HahnSeries.coeff_sub', Pi.sub_apply,
    algebraMap_laurentSeries_eq_single, HahnSeries.coeff_single_of_ne (show (-1 : ℤ) ≠ 0 by decide),
    sub_zero] at h3

  have h4 : (jqModC ℂ).coeff (-1) = 1 := by
    rw [show (jqModC ℂ).coeff (-1) = (jqModC ℂ).coeff (((0 : ℕ) : ℤ) + (-1)) by simp, jqModC,
      HahnSeries.coeff_single_mul_add, one_mul, HahnSeries.ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_jNum, map_one]
  rw [h4] at h3
  exact one_ne_zero h3.symm

section Forms

variable (Γ : Subgroup SL(2, ℤ))

def restrict {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ₁ k) (h : Γ₂ ≤ Γ₁) :
    ModularForm Γ₂ k where
  toFun := f
  slash_action_eq' A hA := by
    simpa using f.slash_action_eq' A (h hA)
  holo' := f.holo'
  bdd_at_cusps' hc := f.bdd_at_cusps' (hc.mono h)

@[scoped simp] theorem restrict_apply {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ} (f : ModularForm Γ₁ k)
    (h : Γ₂ ≤ Γ₁) (τ : ℍ) : restrict f h τ = f τ := rfl

theorem le_SL : ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) ≤ 𝒮ℒ :=
  Subgroup.map_le_range _ _

def res {k : ℤ} (f : ModularForm 𝒮ℒ k) : ModularForm (Γ : Subgroup SL(2, ℤ)) k :=
  restrict f (le_SL Γ)

@[scoped simp] theorem res_apply {k : ℤ} (f : ModularForm 𝒮ℒ k) (τ : ℍ) : res Γ f τ = f τ := rfl

abbrev qL {k : ℤ} (f : ModularForm (Γ : Subgroup SL(2, ℤ)) k) : LaurentSeries ℂ :=
  ((qExpansion 1 (f : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)

abbrev qL₁ {k : ℤ} (f : ModularForm 𝒮ℒ k) : LaurentSeries ℂ :=
  ((qExpansion 1 (f : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)

variable {Γ}

theorem one_mem_strictPeriods (hT : ModularGroup.T ∈ Γ) :
    (1 : ℝ) ∈ ((Γ : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
  exact AddSubgroup.mem_zmultiples _

theorem qL_mul (hT : ModularGroup.T ∈ Γ) {a b : ℤ} (f : ModularForm (Γ : Subgroup SL(2, ℤ)) a)
    (g : ModularForm (Γ : Subgroup SL(2, ℤ)) b) : qL Γ (f.mul g) = qL Γ f * qL Γ g := by
  simp only [qL, ModularForm.coe_mul,
    ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods hT), PowerSeries.coe_mul]

theorem qL_sub (hT : ModularGroup.T ∈ Γ) {a : ℤ} (f g : ModularForm (Γ : Subgroup SL(2, ℤ)) a) :
    qL Γ (f - g) = qL Γ f - qL Γ g := by
  simp only [qL, ModularForm.coe_sub,
    ModularForm.qExpansion_sub one_pos (one_mem_strictPeriods hT), PowerSeries.coe_sub]

theorem algebraMap_laurentSeries_eq_C (c : ℂ) :
    algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

theorem qL_smul (hT : ModularGroup.T ∈ Γ) {a : ℤ} (c : ℂ) (f : ModularForm (Γ : Subgroup SL(2, ℤ)) a) :
    qL Γ (c • f) = HahnSeries.C c * qL Γ f := by
  rw [qL, ModularForm.IsGLPos.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods hT), Algebra.smul_def,
    PowerSeries.algebraMap_eq, PowerSeries.coe_mul, HahnSeries.ofPowerSeries_C]

theorem qL_mcast {a b : ℤ} (h : a = b) (f : ModularForm (Γ : Subgroup SL(2, ℤ)) a) :
    qL Γ (ModularForm.mcast h f) = qL Γ f := rfl

variable (Γ) in
theorem qL_res {k : ℤ} (f : ModularForm 𝒮ℒ k) : qL Γ (res Γ f) = qL₁ f := rfl

variable (Γ) in

def numer (A : ModularForm (Γ : Subgroup SL(2, ℤ)) 4) (B : ModularForm (Γ : Subgroup SL(2, ℤ)) 12)
    (c : ℂ) : ModularForm (Γ : Subgroup SL(2, ℤ)) 12 :=
  ModularForm.mcast (by norm_num) (A.mul (A.mul A)) - c • B

theorem numer_apply (A : ModularForm (Γ : Subgroup SL(2, ℤ)) 4)
    (B : ModularForm (Γ : Subgroup SL(2, ℤ)) 12) (c : ℂ) (τ : ℍ) :
    numer Γ A B c τ = A τ ^ 3 - c * B τ := by
  simp only [numer, ModularForm.sub_apply, ModularForm.coe_mcast, ModularForm.coe_mul,
    Pi.mul_apply, ModularForm.IsGLPos.smul_apply, smul_eq_mul]
  ring

theorem qL_numer (hT : ModularGroup.T ∈ Γ) (A : ModularForm (Γ : Subgroup SL(2, ℤ)) 4)
    (B : ModularForm (Γ : Subgroup SL(2, ℤ)) 12) (c : ℂ) :
    qL Γ (numer Γ A B c) = qL Γ A ^ 3 - HahnSeries.C c * qL Γ B := by
  rw [numer, qL_sub hT, qL_mcast, qL_mul hT, qL_mul hT, qL_smul hT]
  ring

theorem pres_numer (hT : ModularGroup.T ∈ Γ) (A : ModularForm (Γ : Subgroup SL(2, ℤ)) 4)
    (B : ModularForm (Γ : Subgroup SL(2, ℤ)) 12) (hB : qL Γ B ≠ 0) (c : ℂ) :
    (qL Γ A ^ 3 / qL Γ B - algebraMap ℂ (LaurentSeries ℂ) c) * qL Γ B = qL Γ (numer Γ A B c) := by
  rw [qL_numer hT, sub_mul, div_mul_cancel₀ _ hB, algebraMap_laurentSeries_eq_C]

variable (Γ) in

def A4 : ModularForm (Γ : Subgroup SL(2, ℤ)) 4 := res Γ ModularForm.E₄

variable (Γ) in

def B12 : ModularForm (Γ : Subgroup SL(2, ℤ)) 12 :=
  res Γ ((CuspForm.discriminant : CuspForm 𝒮ℒ 12) : ModularForm 𝒮ℒ 12)

@[scoped simp] theorem A4_apply (τ : ℍ) : A4 Γ τ = ModularForm.E₄ τ := rfl
@[scoped simp] theorem B12_apply (τ : ℍ) : B12 Γ τ = ModularForm.discriminant τ := rfl

theorem B12_ne (τ : ℍ) : (B12 Γ : ℍ → ℂ) τ ≠ 0 := ModularForm.discriminant_ne_zero τ

theorem qL_ne_zero (hT : ModularGroup.T ∈ Γ) {k : ℤ} (f : ModularForm (Γ : Subgroup SL(2, ℤ)) k)
    (hf : f ≠ 0) : qL Γ f ≠ 0 := by
  intro h
  apply hf
  rw [← ModularForm.qExpansion_eq_zero_iff one_pos (one_mem_strictPeriods hT)]
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ))
  simpa [qL] using h

theorem qL_B12_ne (hT : ModularGroup.T ∈ Γ) : qL Γ (B12 Γ) ≠ 0 :=
  qL_ne_zero hT _ (fun h => B12_ne (Γ := Γ) UpperHalfPlane.I (by rw [h]; rfl))

theorem jqModC_eq : jqModC ℂ = qL Γ (A4 Γ) ^ 3 / qL Γ (B12 Γ) := by
  rw [jqModC_eq_qExpansion_E4_cube_div_discriminant]
  rfl

end Forms

theorem coe_algebraMap (c : ℂ) :
    ((algebraMap ℂ (CF F₀) c : CF F₀) : LaurentSeries ℂ) = algebraMap ℂ (LaurentSeries ℂ) c := rfl

theorem realizeOf_sub (hT : ModularGroup.T ∈ Γ) (x : CF F₀) (hx : (x : LaurentSeries ℂ) = jqModC ℂ)
    (c : ℂ) (z : ℍ) :
    realizeOf Γ ((x - algebraMap ℂ (CF F₀) c : CF F₀) : LaurentSeries ℂ) z = jfun z - c := by
  have hx' : ((x - algebraMap ℂ (CF F₀) c : CF F₀) : LaurentSeries ℂ) =
      qL Γ (A4 Γ) ^ 3 / qL Γ (B12 Γ) - algebraMap ℂ (LaurentSeries ℂ) c := by
    rw [← jqModC_eq, ← hx]; rfl
  rw [hx', realizeOf_eq_div Γ hT (numer Γ (A4 Γ) (B12 Γ) c) (B12 Γ) _
    (pres_numer hT _ _ (qL_B12_ne hT) c) z (B12_ne z)]
  simp only [numer_apply, A4_apply, B12_apply, jfun]
  show _ / ModularForm.discriminant z = _
  rw [sub_div, mul_div_cancel_right₀ _ (ModularForm.discriminant_ne_zero z)]

theorem ord_mul_ramification (hT : ModularGroup.T ∈ Γ) (D : ComplexPlaceDictionaryOf Γ F₀) (x : CF F₀)
    (hx : (x : LaurentSeries ℂ) = jqModC ℂ) (σ : ℍ) :
    (D.pt σ).ord (x - algebraMap ℂ (CF F₀) (jfun σ)) * (D.ramification σ : ℤ) =
      ((Nat.card (MulAction.stabilizer SL(2, ℤ) σ) / 2 : ℕ) : ℤ) := by
  have hne := sub_algebraMap_ne_zero x hx (jfun σ)
  have h := D.meromorphicOrderAt_realizeOf σ _ hne
  have hfun : (fun z : ℂ => realizeOf Γ ((x - algebraMap ℂ (CF F₀) (jfun σ) : CF F₀) : LaurentSeries ℂ)
      (ofComplex z)) = fun z : ℂ => (ModularForm.E₄ : ℍ → ℂ) (ofComplex z) ^ 3 /
            ModularForm.discriminant (ofComplex z)
          - (ModularForm.E₄ : ℍ → ℂ) σ ^ 3 / ModularForm.discriminant σ := by
    funext z; exact realizeOf_sub hT x hx (jfun σ) (ofComplex z)
  rw [hfun] at h
  have hjord := AnalyticJOrbifoldMultiplicity.meromorphicOrderAt_j_sub_eq_card_stabilizer_div_two σ
  change meromorphicOrderAt (fun z : ℂ => (ModularForm.E₄ : ℍ → ℂ) (ofComplex z) ^ 3 /
      ModularForm.discriminant (ofComplex z) -
      (ModularForm.E₄ : ℍ → ℂ) σ ^ 3 / ModularForm.discriminant σ) (σ : ℂ) = _ at hjord
  rw [hjord] at h
  have h' : (((Nat.card (MulAction.stabilizer SL(2, ℤ) σ) / 2 : ℕ) : ℤ) : WithTop ℤ) =
      (((D.ramification σ : ℤ) * (D.pt σ).ord (x - algebraMap ℂ (CF F₀) (jfun σ)) : ℤ) : WithTop ℤ) := h
  have h'' := WithTop.coe_injective h'
  rw [mul_comm]
  exact_mod_cast h''.symm

def negOne (σ : ℍ) : MulAction.stabilizer SL(2, ℤ) σ :=
  ⟨-1, by rw [MulAction.mem_stabilizer_iff, ModularGroup.SL_neg_smul, one_smul]⟩

theorem orderOf_negOne (σ : ℍ) : orderOf (negOne σ) = 2 := by
  apply orderOf_eq_prime
  · apply Subtype.ext
    simp [negOne]
  · intro h
    have := congrArg (fun γ : MulAction.stabilizer SL(2, ℤ) σ => ((γ : SL(2, ℤ)) 0 0)) h
    simp [negOne] at this

theorem two_dvd_card_stabilizer (σ : ℍ) : 2 ∣ Nat.card (MulAction.stabilizer SL(2, ℤ) σ) := by
  have h := orderOf_dvd_natCard (negOne σ)
  rwa [orderOf_negOne] at h

theorem two_le_card_stabilizer (σ : ℍ) : 2 ≤ Nat.card (MulAction.stabilizer SL(2, ℤ) σ) :=
  Nat.le_of_dvd Nat.card_pos (two_dvd_card_stabilizer σ)

theorem ord_pos_of_jfun_eq (hT : ModularGroup.T ∈ Γ) (D : ComplexPlaceDictionaryOf Γ F₀) (x : CF F₀)
    (hx : (x : LaurentSeries ℂ) = jqModC ℂ) {σ : ℍ} {c : ℂ} (h : jfun σ = c) :
    0 < (D.pt σ).ord (x - algebraMap ℂ (CF F₀) c) := by
  subst h
  have h1 := ord_mul_ramification hT D x hx σ
  have h2 : (1 : ℤ) ≤ ((Nat.card (MulAction.stabilizer SL(2, ℤ) σ) / 2 : ℕ) : ℤ) := by
    have := two_le_card_stabilizer σ
    have : 1 ≤ Nat.card (MulAction.stabilizer SL(2, ℤ) σ) / 2 := by omega
    exact_mod_cast this
  have h3 : (0 : ℤ) < (D.ramification σ : ℤ) := by exact_mod_cast D.ramification_pos σ
  by_contra hle
  push_neg at hle
  have : (D.pt σ).ord (x - algebraMap ℂ (CF F₀) (jfun σ)) * (D.ramification σ : ℤ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hle h3.le
  omega

theorem jfun_eq_of_ord_pos (hT : ModularGroup.T ∈ Γ) (D : ComplexPlaceDictionaryOf Γ F₀) (x : CF F₀)
    (hx : (x : LaurentSeries ℂ) = jqModC ℂ) {σ : ℍ} {c : ℂ}
    (h : 0 < (D.pt σ).ord (x - algebraMap ℂ (CF F₀) c)) : jfun σ = c := by
  have hne := sub_algebraMap_ne_zero x hx c
  have hord := D.meromorphicOrderAt_realizeOf σ _ hne
  set F : ℂ → ℂ := fun z : ℂ =>
    realizeOf Γ ((x - algebraMap ℂ (CF F₀) c : CF F₀) : LaurentSeries ℂ) (ofComplex z) with hFdef
  have hF : F = fun z : ℂ => jfun (ofComplex z) - c := by
    funext z; exact realizeOf_sub hT x hx c (ofComplex z)

  have hpos : 0 < meromorphicOrderAt F (σ : ℂ) := by
    rw [hord]
    have : (0 : ℤ) < (D.ramification σ : ℤ) * (D.pt σ).ord (x - algebraMap ℂ (CF F₀) c) :=
      mul_pos (by exact_mod_cast D.ramification_pos σ) h
    exact_mod_cast this
  have hlim0 : Tendsto F (𝓝[≠] (σ : ℂ)) (𝓝 0) := tendsto_zero_of_meromorphicOrderAt_pos hpos

  have hmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jfun :=
    (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo' ModularForm.discriminant_ne_zero
  have hdiff : DifferentiableOn ℂ (jfun ∘ ofComplex) {w : ℂ | 0 < w.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp hmd
  have hcont : ContinuousAt (jfun ∘ ofComplex) (σ : ℂ) :=
    (hdiff.differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds σ.im_pos)).continuousAt
  have hlim1 : Tendsto F (𝓝[≠] (σ : ℂ)) (𝓝 (jfun σ - c)) := by
    rw [hF]
    have : Tendsto (fun z : ℂ => (jfun ∘ ofComplex) z - c) (𝓝 (σ : ℂ)) (𝓝 (jfun σ - c)) := by
      have h1 := hcont.tendsto
      simp only [Function.comp_apply, ofComplex_apply] at h1
      exact h1.sub_const c
    exact this.mono_left nhdsWithin_le_nhds
  have := tendsto_nhds_unique hlim1 hlim0
  exact sub_eq_zero.mp this

theorem pt_smul_of_mem_pm (D : ComplexPlaceDictionaryOf Γ F₀) {γ : SL(2, ℤ)} (hγ : γ ∈ pm Γ) (σ : ℍ) :
    D.pt (γ • σ) = D.pt σ := by
  rcases (mem_pm_iff Γ γ).mp hγ with h | h
  · exact D.pt_smul_of_mem h σ
  · have hγ' : γ = (-1 : SL(2, ℤ)) * (-γ) := by simp
    rw [hγ', mul_smul, ModularGroup.SL_neg_smul, one_smul]
    exact D.pt_smul_of_mem h σ

end ModularCurve.ComplexPlaceDictionaryOf.RamEqCard
