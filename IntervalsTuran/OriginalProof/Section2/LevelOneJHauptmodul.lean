/-
Copyright 2026 Anthropic, PBC. See the accompanying upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The level-one complex Hauptmodul proofs are extracted and adapted from
TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Source and exact adaptation records:
external-audit/adapter-v0.13/level-one-j-hauptmodul/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AnalyticJBasic
public import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
public import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
public import Mathlib.Geometry.Manifold.Notation

/-!
# The actual level-one complex Hauptmodul

Every full-modular-group invariant holomorphic function whose product with
`Δ ^ m` is bounded at imaginary infinity is a polynomial in the actual
`AnalyticJBasic.j`, of degree at most `m`. The same actual `j` is surjective
onto `ℂ`. The module also constructs the weight-`12 * m` modular form used
in the representation proof.

These are the complex coefficient branches of the fixed upstream package.
The rational and general coefficient-field branches are outside this module.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LevelOneJHauptmodul

open Complex Real
open UpperHalfPlane ModularForm SlashInvariantForm SlashInvariantFormClass
  ModularFormClass CuspForm EisensteinSeries OnePoint
  Matrix.SpecialLinearGroup Filter
open scoped MatrixGroups Manifold Topology
open AnalyticJBasic

theorem modularForm_eq_poly_j_mul_discriminant_pow (m : ℕ) (F : ModularForm 𝒮ℒ (12 * m)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧
      ⇑F = fun z => Polynomial.eval (j z) P * ModularForm.discriminant z ^ m := by
  induction m with
  | zero =>
    obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
      (ModularForm.mcast (by norm_num) F : ModularForm 𝒮ℒ 0)
    have hcoe : ⇑F = Function.const ℍ c := by rw [← hc]; rfl
    refine ⟨Polynomial.C c, by simp, funext fun z => ?_⟩
    rw [show F z = Function.const ℍ c z from congrFun hcoe z]
    simp
  | succ m IH =>
    set G : ModularForm 𝒮ℒ (12 * ((m + 1 : ℕ) : ℤ)) :=
      ModularForm.mcast (by push_cast; ring) (E₄.pow (3 * (m + 1))) with hGdef
    have hG0 : (qExpansion 1 G).coeff 0 = 1 := by
      rw [hGdef, ModularForm.qExpansion_mcast,
        ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
        PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff,
        E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩, one_pow]
    set c₀ := (qExpansion 1 F).coeff 0 with hc₀
    have hcoe_sub : (⇑(F - c₀ • G) : ℍ → ℂ) = ⇑F - ⇑(c₀ • G) :=
      ModularForm.coe_sub F (c₀ • G)
    have hcusp : (qExpansion 1 (⇑(F - c₀ • G) : ℍ → ℂ)).coeff 0 = 0 := by
      rw [hcoe_sub, ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
        ModularForm.IsGLPos.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
        map_sub, PowerSeries.coeff_smul, hG0, ← hc₀]
      simp
    set F' : ModularForm 𝒮ℒ (12 * (m : ℤ)) :=
      ModularForm.mcast (by push_cast; ring)
        (CuspForm.discriminantEquiv (ModularForm.toCuspForm (F - c₀ • G) hcusp)) with hF'def
    obtain ⟨P', hP'deg, hP'⟩ := IH F'
    refine ⟨Polynomial.C c₀ * Polynomial.X ^ (m + 1) + P', ?_, funext fun z => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (hP'deg.trans (by omega)))
      exact Polynomial.natDegree_C_mul_X_pow_le c₀ (m + 1)
    · have hdecomp : F z = c₀ * G z + (F - c₀ • G) z := by
        rw [sub_apply, smul_apply]
        simp
      have hGcoe : (⇑G : ℍ → ℂ) = (⇑E₄) ^ (3 * (m + 1)) := by
        rw [show (⇑G : ℍ → ℂ) = ⇑(E₄.pow (3 * (m + 1))) from rfl, ModularForm.coe_pow]
      have hGz : G z = E₄ z ^ (3 * (m + 1)) :=
        (congrFun hGcoe z).trans (Pi.pow_apply _ _ _)
      have hcusppart : (F - c₀ • G) z =
          ModularForm.discriminant z * (Polynomial.eval (j z) P' *
            ModularForm.discriminant z ^ m) := by
        have hF'z : (CuspForm.discriminantEquiv
            (ModularForm.toCuspForm (F - c₀ • G) hcusp)) z =
            Polynomial.eval (j z) P' * ModularForm.discriminant z ^ m := by
          rw [show (CuspForm.discriminantEquiv
              (ModularForm.toCuspForm (F - c₀ • G) hcusp)) z = F' z from rfl]
          exact congrFun hP' z
        calc (F - c₀ • G) z
            = (ModularForm.toCuspForm (F - c₀ • G) hcusp) z := rfl
          _ = ModularForm.discriminant z * (CuspForm.discriminantEquiv
              (ModularForm.toCuspForm (F - c₀ • G) hcusp)) z :=
            (ModularForm.discriminant_mul_discriminantEquiv_apply _ z).symm
          _ = _ := by rw [hF'z]
      rw [hdecomp, hGz, hcusppart, pow_mul, show E₄ z ^ 3 = j z * ModularForm.discriminant z from
        (j_mul_discriminant z).symm]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      ring

def discPowForm (m : ℕ) : ModularForm 𝒮ℒ (12 * m) :=
  ModularForm.mcast (by ring) ((CuspForm.toModularFormₗ CuspForm.discriminant).pow m)

lemma discPowForm_coe (m : ℕ) : ⇑(discPowForm m) = ⇑CuspForm.discriminant ^ m := by
  funext z
  simp [discPowForm, ModularForm.coe_mcast, ModularForm.coe_pow,
    CuspForm.toModularFormₗ_apply]

lemma holMulDiscPow_slash (m : ℕ) (h : ℍ → ℂ)
    (hinv : ∀ γ : SL(2, ℤ), h ∣[(0 : ℤ)] γ = h) (γ : SL(2, ℤ)) :
    (h * ⇑CuspForm.discriminant ^ m) ∣[(12 * m : ℤ)] γ =
      h * ⇑CuspForm.discriminant ^ m := by
  have hD : (⇑(discPowForm m) : ℍ → ℂ) ∣[(12 * m : ℤ)] (γ : GL (Fin 2) ℝ) = ⇑(discPowForm m) :=
    (discPowForm m).slash_action_eq' _ ⟨γ, rfl⟩
  rw [discPowForm_coe] at hD
  calc (h * ⇑CuspForm.discriminant ^ m) ∣[(12 * m : ℤ)] γ
      = (h * ⇑CuspForm.discriminant ^ m) ∣[((0 : ℤ) + 12 * m)] γ := by rw [zero_add]
    _ = h ∣[(0 : ℤ)] γ * (⇑CuspForm.discriminant ^ m) ∣[(12 * m : ℤ)] γ :=
        mul_slash_SL2 0 (12 * m) γ h _
    _ = h * ⇑CuspForm.discriminant ^ m := by rw [hinv γ, SL_slash, hD]

def holMulDiscPow (m : ℕ) (h : ℍ → ℂ) (hol : MDiff h)
    (hinv : ∀ γ : SL(2, ℤ), h ∣[(0 : ℤ)] γ = h)
    (hbd : IsBoundedAtImInfty (h * ⇑CuspForm.discriminant ^ m)) :
    ModularForm 𝒮ℒ (12 * m) where
  toFun := h * ⇑CuspForm.discriminant ^ m
  slash_action_eq' := fun _ hγ => by
    obtain ⟨γ, rfl⟩ := hγ
    have h1 := holMulDiscPow_slash m h hinv γ
    rw [SL_slash, show ((γ : GL (Fin 2) ℝ)) = mapGL ℝ γ from rfl] at h1
    exact h1
  holo' := hol.mul (by rw [← discPowForm_coe]; exact (discPowForm m).holo')
  bdd_at_cusps' := fun {c} hc => by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    rw [holMulDiscPow_slash m h hinv γ]
    exact hbd

theorem levelOne_holFn_eq_polynomial_j (m : ℕ) (h : ℍ → ℂ) (hol : MDiff h)
    (hinv : ∀ γ : SL(2, ℤ), h ∣[(0 : ℤ)] γ = h)
    (hbd : IsBoundedAtImInfty (h * ⇑CuspForm.discriminant ^ m)) :
    ∃ P : Polynomial ℂ, P.natDegree ≤ m ∧ h = fun z => Polynomial.eval (j z) P := by
  obtain ⟨P, hdeg, hP⟩ := modularForm_eq_poly_j_mul_discriminant_pow m
    (holMulDiscPow m h hol hinv hbd)
  refine ⟨P, hdeg, funext fun z => ?_⟩
  have hz := congrFun hP z
  have hΔ : ModularForm.discriminant z ^ m ≠ 0 :=
    pow_ne_zero _ (ModularForm.discriminant_ne_zero z)
  have hcancel : h z * ModularForm.discriminant z ^ m =
      Polynomial.eval (j z) P * ModularForm.discriminant z ^ m := hz
  exact mul_right_cancel₀ hΔ hcancel


lemma discriminant_qExpansion_coeff_zero :
    (qExpansion 1 ModularForm.discriminant).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL


lemma toModularFormDisc_coe :
    (⇑(CuspForm.toModularFormₗ CuspForm.discriminant) : ℍ → ℂ) = ModularForm.discriminant := by
  funext z
  rw [CuspForm.toModularFormₗ_apply]
  exact congrFun CuspForm.coe_discriminant z

theorem j_surjective : Function.Surjective j := by
  intro c
  by_contra hc
  push Not at hc
  set Fc : ModularForm 𝒮ℒ 12 :=
    ModularForm.mcast (by decide) (E₄.pow 3) -
      c • CuspForm.toModularFormₗ CuspForm.discriminant with hFdef
  have hFapp : ∀ z : ℍ, Fc z = E₄ z ^ 3 - c * ModularForm.discriminant z := by
    intro z
    rw [hFdef, ModularForm.sub_apply, ModularForm.IsGLPos.smul_apply, smul_eq_mul,
      CuspForm.toModularFormₗ_apply, congrFun CuspForm.coe_discriminant z,
      show (ModularForm.mcast (by decide) (E₄.pow 3) : ModularForm 𝒮ℒ 12) z = E₄ z ^ 3 from
        (congrFun (ModularForm.coe_pow E₄ 3) z).trans (Pi.pow_apply _ _ _)]
  have hnv : ∀ z : ℍ, Fc z ≠ 0 := by
    intro z h0
    rw [hFapp z, sub_eq_zero] at h0
    refine hc z ?_
    show E₄ z ^ 3 / ModularForm.discriminant z = c
    rw [h0, mul_div_cancel_right₀ _ (ModularForm.discriminant_ne_zero z)]
  have hF0 : (qExpansion 1 Fc).coeff 0 = 1 := by
    rw [hFdef, ModularForm.coe_sub,
      ModularForm.qExpansion_sub one_pos one_mem_strictPeriods_SL,
      ModularForm.IsGLPos.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
      map_sub, PowerSeries.coeff_smul, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL,
      PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩, one_pow]
    rw [show (qExpansion 1 (⇑(CuspForm.toModularFormₗ CuspForm.discriminant) : ℍ → ℂ)).coeff 0
        = 0 from toModularFormDisc_coe ▸ discriminant_qExpansion_coeff_zero]
    simp
  set hfn : ℍ → ℂ := ⇑CuspForm.discriminant / ⇑Fc with hhdef
  have hol : MDiff hfn := CuspForm.discriminant.holo'.div Fc.holo' hnv
  have hinv : ∀ γ : SL(2, ℤ), hfn ∣[(0 : ℤ)] γ = hfn := by
    intro γ
    have hγ : (γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
    rw [hhdef, show (0 : ℤ) = 12 - 12 by norm_num, div_slash_SL2, SL_slash, SL_slash,
      slash_action_eqn _ _ hγ, slash_action_eqn _ _ hγ]
  have hper := periodic_comp_ofComplex Fc one_mem_strictPeriods_SL
  have hanal := ModularFormClass.analyticAt_cuspFunction_zero Fc one_pos one_mem_strictPeriods_SL
  have htends : Tendsto ⇑Fc atImInfty (𝓝 (cuspFunction 1 ⇑Fc 0)) :=
    (hanal.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)).congr
      (fun τ => SlashInvariantFormClass.eq_cuspFunction Fc τ one_mem_strictPeriods_SL one_ne_zero)
  have hcusp0 : cuspFunction 1 ⇑Fc 0 = 1 := by
    have h1 := qExpansion_coeff_zero one_pos hanal hper
    have h2 := cuspFunction_apply_zero one_pos hanal hper
    rw [h2, ← h1]
    exact hF0
  rw [hcusp0] at htends
  have hbd : IsBoundedAtImInfty hfn := by
    have hΔ0 : IsZeroAtImInfty (⇑CuspForm.discriminant : ℍ → ℂ) :=
      CuspFormClass.zero_at_infty CuspForm.discriminant
    have hFinv : Tendsto (fun z : ℍ => (Fc z)⁻¹) atImInfty (𝓝 (1 : ℂ)⁻¹) :=
      htends.inv₀ one_ne_zero
    have h1 : ((⇑CuspForm.discriminant : ℍ → ℂ)) =O[atImInfty] (fun _ => (1 : ℝ)) :=
      hΔ0.boundedAtFilter
    have h2 : (fun z : ℍ => (Fc z)⁻¹) =O[atImInfty] (fun _ => (1 : ℝ)) :=
      hFinv.isBigO_one ℝ
    have h3 : hfn = fun z => CuspForm.discriminant z * (Fc z)⁻¹ := by
      funext z
      rw [hhdef]
      exact div_eq_mul_inv _ _
    rw [IsBoundedAtImInfty, BoundedAtFilter, h3]
    have h4 := h1.mul h2
    simp only [one_mul] at h4
    exact h4
  have hbd' : IsBoundedAtImInfty (hfn * ⇑CuspForm.discriminant ^ 0) := by
    rw [show hfn * ⇑CuspForm.discriminant ^ 0 = hfn from by funext z; simp]
    exact hbd
  obtain ⟨c', hc'⟩ := ModularFormClass.levelOne_weight_zero_const
    (ModularForm.mcast (by norm_num) (holMulDiscPow 0 hfn hol hinv hbd') : ModularForm 𝒮ℒ 0)
  have hconst : ∀ z : ℍ, CuspForm.discriminant z / Fc z = c' := by
    intro z
    have := congrFun hc' z
    rw [show (ModularForm.mcast (by norm_num) (holMulDiscPow 0 hfn hol hinv hbd') :
        ModularForm 𝒮ℒ 0) z = (hfn * ⇑CuspForm.discriminant ^ 0) z from rfl] at this
    simpa [hhdef] using this
  have hΔI : CuspForm.discriminant UpperHalfPlane.I ≠ 0 := by
    rw [congrFun CuspForm.coe_discriminant UpperHalfPlane.I]
    exact ModularForm.discriminant_ne_zero _
  have hc'0 : c' ≠ 0 := by
    intro h0
    rw [h0] at hconst
    exact hΔI (by
      have := hconst UpperHalfPlane.I
      rwa [div_eq_zero_iff, or_iff_left (hnv UpperHalfPlane.I)] at this)
  have hFceq : (⇑Fc : ℍ → ℂ) = c'⁻¹ • ⇑CuspForm.discriminant := by
    funext z
    have := hconst z
    rw [div_eq_iff (hnv z)] at this
    rw [Pi.smul_apply, smul_eq_mul]
    field_simp [hc'0]
    linear_combination -this
  have hcontra : (qExpansion 1 Fc).coeff 0 = 0 := by
    rw [hFceq, qExpansion_smul (ModularFormClass.analyticAt_cuspFunction_zero
        CuspForm.discriminant one_pos one_mem_strictPeriods_SL) c'⁻¹,
      PowerSeries.coeff_smul, CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant
        one_pos one_mem_strictPeriods_SL]
    simp
  rw [hF0] at hcontra
  exact one_ne_zero hcontra


end IntervalsTuran.OriginalProof.Section2.LevelOneJHauptmodul
