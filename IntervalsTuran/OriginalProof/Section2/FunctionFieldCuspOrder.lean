/-
Copyright 2026 Anthropic, PBC. See the accompanying upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected cusp order constructions from TianyiPeng/fermats-last-theorem,
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a. Full attribution and changes:
external-audit/adapter-v0.16/function-field-cusp-order/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldMeromorphicRealization
public import IntervalsTuran.OriginalProof.Section2.LevelNFixedField
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Local orders at every cusp of the actual Fricke function field

The q-coordinate representative uses the same fraction numerator and denominator
as the finite-point realization. Pole bounds are supplied by the already proved
actual ring theorem. The resulting order map is trivial on nonzero constants,
nontrivial on the actual jField, and independent of the fraction presentation.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspOrder

open UpperHalfPlane Filter Topology Function Complex Function.Complex
open LevelNFunctionRing LevelNFunctionField FunctionFieldMeromorphicRealization
open scoped Manifold MatrixGroups ModularForm LevelNFunctionField LevelNFunctionAction

variable (N : ℕ) [NeZero N]
local notation "𝕢" => Function.Periodic.qParam

theorem mdifferentiable_of_mem {F : ℍ → ℂ} (hF : F ∈ ring N) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F := ring_mdifferentiable N ⟨F, hF⟩

def precomp (g : SL(2, ℤ)) : (ℍ → ℂ) →ₐ[ℂ] (ℍ → ℂ) :=
  AlgHom.pi (fun τ => Pi.evalAlgHom ℂ (fun _ : ℍ => ℂ) (g • τ))

@[scoped simp] theorem precomp_apply (g : SL(2, ℤ)) (F : ℍ → ℂ) (τ : ℍ) :
    precomp g F τ = F (g • τ) := rfl

theorem precomp_mem (g : SL(2, ℤ)) {F : ℍ → ℂ} (hF : F ∈ ring N) :
    precomp g F ∈ ring N := by
  have h := LevelNFunctionAction.smul_mem_levelRing g⁻¹ hF
  change (fun τ ↦ F (g • τ)) ∈ ring N
  simpa only [LevelNFunctionAction.sl_smul_def, inv_inv] using h

theorem precomp_precomp_inv (g : SL(2, ℤ)) (F : ℍ → ℂ) : precomp g⁻¹ (precomp g F) = F := by
  funext τ
  simp [precomp_apply, smul_smul]

theorem precomp_ne_zero (g : SL(2, ℤ)) {F : ℍ → ℂ} (hF : F ≠ 0) : precomp g F ≠ 0 := fun h =>
  hF (by rw [← precomp_precomp_inv g F, h, map_zero])

theorem apply_smul_of_mem {γ : SL(2, ℤ)} (hγ : γ ∈ CongruenceSubgroup.Gamma N) {F : ℍ → ℂ}
    (hF : F ∈ ring N) (τ : ℍ) : F (γ • τ) = F τ := by
  have hfix := (LevelNFunctionAction.mem_levelFixer_iff (N := N) γ⁻¹).mp
    (LevelNFunctionAction.Gamma_le_levelFixer N ((CongruenceSubgroup.Gamma N).inv_mem hγ)) ⟨F, hF⟩
  have h := congrArg (fun a : ring N => (a : ℍ → ℂ) τ) hfix
  simpa only [LevelNFunctionAction.levelRing_smul_apply, inv_inv] using h

theorem exists_isBoundedAtImInfty {F : ℍ → ℂ} (hF : F ∈ ring N) :
    ∃ m : ℕ, IsBoundedAtImInfty (F * ModularForm.discriminant ^ m) :=
  (LevelNFixedField.ring_poleBounded N ⟨F, hF⟩).2


theorem T_pow_mem_Gamma : ModularGroup.T ^ (N : ℤ) ∈ CongruenceSubgroup.Gamma N := by
  rw [CongruenceSubgroup.Gamma_mem, ModularGroup.coe_T_zpow]
  simp

theorem hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))

theorem periodic_of_mem {F : ℍ → ℂ} (hF : F ∈ ring N) : Periodic (F ∘ ofComplex) (N : ℝ) := by
  intro w
  by_cases hw : 0 < w.im
  · have hw' : 0 < (w + (N : ℝ)).im := by simpa using hw
    simp only [comp_apply, ofComplex_apply_of_im_pos hw, ofComplex_apply_of_im_pos hw']
    have h := apply_smul_of_mem N (T_pow_mem_Gamma N) hF ⟨w, hw⟩
    rw [modular_T_zpow_smul] at h
    convert h using 2; try with_reducible_and_instances rfl
    ext
    simp [UpperHalfPlane.coe_vadd, add_comm]
  · have hw0 : w.im ≤ 0 := not_lt.mp hw
    have hw' : (w + ((N : ℝ) : ℂ)).im ≤ 0 := by simpa using hw0
    simp only [comp_apply]
    rw [ofComplex_apply_of_im_nonpos hw', ofComplex_apply_of_im_nonpos hw0]


theorem isBoundedAtImInfty_discriminant : IsBoundedAtImInfty ModularForm.discriminant :=
  ModularForm.discriminant_isZeroAtImInfty.boundedAtFilter


abbrev cf (P : ℍ → ℂ) : ℂ → ℂ := UpperHalfPlane.cuspFunction (N : ℝ) P

def T (q : ℂ) : ℍ := ofComplex (Periodic.invQParam (N : ℝ) q)

theorem cf_eq_T (P : ℍ → ℂ) {q : ℂ} (hq : q ≠ 0) : cf N P q = P (T N q) := by
  rw [cf, UpperHalfPlane.cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ hq]
  rfl

theorem cf_qParam {P : ℍ → ℂ} (hP : P ∈ ring N) (τ : ℍ) : cf N P (𝕢 N τ) = P τ :=
  UpperHalfPlane.eq_cuspFunction τ (hN N).ne' (periodic_of_mem N hP)

theorem tendsto_qParam : Tendsto (fun τ : ℍ => 𝕢 N (τ : ℂ)) atImInfty (𝓝[≠] 0) :=
  (Periodic.qParam_tendsto (hN N)).comp tendsto_coe_atImInfty

theorem cf_mul_of_ne (P Q : ℍ → ℂ) {q : ℂ} (hq : q ≠ 0) : cf N (P * Q) q = cf N P q * cf N Q q := by
  simp only [cf_eq_T N _ hq, Pi.mul_apply]

theorem cf_pow_of_ne (P : ℍ → ℂ) (m : ℕ) {q : ℂ} (hq : q ≠ 0) : cf N (P ^ m) q = cf N P q ^ m := by
  simp only [cf_eq_T N _ hq, Pi.pow_apply]

theorem periodic_discriminant : Periodic (ModularForm.discriminant ∘ ofComplex) (N : ℝ) := by
  have hΓ : ((N : ℕ) : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact ⟨N, by simp⟩
  exact SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant hΓ

theorem analyticAt_cf_discriminant : AnalyticAt ℂ (cf N ModularForm.discriminant) 0 :=
  UpperHalfPlane.analyticAt_cuspFunction_zero (hN N) (periodic_discriminant N)
    CuspForm.discriminant.holo' isBoundedAtImInfty_discriminant

theorem cf_discriminant_zero : cf N ModularForm.discriminant 0 = 0 := by
  rw [cf, UpperHalfPlane.cuspFunction_apply_zero (hN N) (analyticAt_cf_discriminant N)
    (periodic_discriminant N)]
  exact ModularForm.discriminant_isZeroAtImInfty.valueAtInfty_eq_zero

theorem eventually_cf_discriminant_ne_zero : ∀ᶠ q in 𝓝[≠] (0 : ℂ), cf N ModularForm.discriminant q ≠ 0 := by
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [cf_eq_T N _ hq]
  exact ModularForm.discriminant_ne_zero _

theorem analyticAt_cf_mul_pow {P : ℍ → ℂ} (hP : P ∈ ring N) {m : ℕ}
    (hb : IsBoundedAtImInfty (P * ModularForm.discriminant ^ m)) :
    AnalyticAt ℂ (cf N (P * ModularForm.discriminant ^ m)) 0 := by
  refine UpperHalfPlane.analyticAt_cuspFunction_zero (hN N) ?_ ?_ hb
  · intro w
    have h1 := periodic_of_mem N hP w
    have h2 := (periodic_discriminant N) w
    simp only [comp_apply] at h1 h2
    simp only [comp_apply, Pi.mul_apply, Pi.pow_apply, h1, h2]
  · exact (mdifferentiable_of_mem N hP).mul (CuspForm.discriminant.holo'.pow m)

theorem meromorphicAt_cf {P : ℍ → ℂ} (hP : P ∈ ring N) : MeromorphicAt (cf N P) 0 := by
  obtain ⟨m, hb⟩ := exists_isBoundedAtImInfty N hP
  have hev : cf N P =ᶠ[𝓝[≠] (0 : ℂ)]
      fun q => cf N (P * ModularForm.discriminant ^ m) q / cf N ModularForm.discriminant q ^ m := by
    filter_upwards [eventually_cf_discriminant_ne_zero N, self_mem_nhdsWithin] with q hq hq0
    rw [cf_mul_of_ne N _ _ hq0, cf_pow_of_ne N _ _ hq0, mul_div_assoc, div_self (pow_ne_zero m hq),
      mul_one]
  exact (((analyticAt_cf_mul_pow N hP hb).meromorphicAt).div
    ((analyticAt_cf_discriminant N).meromorphicAt.pow m)).congr hev.symm

theorem meromorphicOrderAt_cf_ne_top {P : ℍ → ℂ} (hP : P ∈ ring N) (hP0 : P ≠ 0) :
    meromorphicOrderAt (cf N P) 0 ≠ ⊤ := by
  intro htop
  rw [meromorphicOrderAt_eq_top_iff] at htop

  have hev : ∀ᶠ τ : ℍ in atImInfty, P τ = 0 := by
    filter_upwards [(tendsto_qParam N).eventually htop] with τ hτ
    rwa [cf_qParam N hP] at hτ

  rw [atImInfty, eventually_comap] at hev
  obtain ⟨A, hA⟩ := (Filter.eventually_atTop.mp hev)
  set z₀ : ℂ := Complex.I * ((max A 0 : ℝ) + 1) with hz₀
  have hz₀im : z₀.im = max A 0 + 1 := by simp [hz₀]
  have hz₀pos : 0 < z₀.im := by rw [hz₀im]; positivity
  have hopen : IsOpen {z : ℂ | max A 0 + 1 / 2 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hmem : z₀ ∈ {z : ℂ | max A 0 + 1 / 2 < z.im} := by
    show max A 0 + 1 / 2 < z₀.im
    rw [hz₀im]; linarith
  have hzero : ∀ᶠ z in 𝓝 z₀, (P ∘ ofComplex) z = 0 := by
    filter_upwards [hopen.mem_nhds hmem] with z hz
    have hzpos : 0 < z.im := by
      have : (0 : ℝ) ≤ max A 0 := le_max_right _ _
      change max A 0 + 1 / 2 < z.im at hz
      linarith
    have hA' : A ≤ (⟨z, hzpos⟩ : ℍ).im := by
      change A ≤ z.im
      change max A 0 + 1 / 2 < z.im at hz
      have : A ≤ max A 0 := le_max_left _ _
      linarith
    have := hA _ hA' ⟨z, hzpos⟩ rfl
    simpa [comp_apply, ofComplex_apply_of_im_pos hzpos] using this
  have hanal : AnalyticOnNhd ℂ (P ∘ ofComplex) {z : ℂ | 0 < z.im} := by
    intro z hz
    exact (UpperHalfPlane.mdifferentiable_iff.mp (mdifferentiable_of_mem N hP)).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds hz)
  have hall := hanal.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz₀pos hzero
  apply hP0
  funext τ
  have := hall τ.im_pos
  simpa [comp_apply, ofComplex_apply] using this


variable (δ : SL(2, ℤ))

abbrev cfδ (P : ℍ → ℂ) : ℂ → ℂ := cf N (precomp δ P)

theorem meromorphicAt_cfδ {P : ℍ → ℂ} (hP : P ∈ ring N) : MeromorphicAt (cfδ N δ P) 0 :=
  meromorphicAt_cf N (precomp_mem N δ hP)

theorem eventually_cfδ_ne_zero {P : ℍ → ℂ} (hP : P ∈ ring N) (hP0 : P ≠ 0) :
    ∀ᶠ q in 𝓝[≠] (0 : ℂ), cfδ N δ P q ≠ 0 :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero (meromorphicAt_cfδ N δ hP)).mp
    (meromorphicOrderAt_cf_ne_top N (precomp_mem N δ hP) (precomp_ne_zero δ hP0))

def realq (k : (FunctionField N)) : ℂ → ℂ :=
  fun q => cfδ N δ (num N k : ℍ → ℂ) q / cfδ N δ (den N k : ℍ → ℂ) q

theorem meromorphicAt_realq (k : (FunctionField N)) : MeromorphicAt (realq N δ k) 0 :=
  (meromorphicAt_cfδ N δ (num N k).2).div (meromorphicAt_cfδ N δ (den N k).2)

theorem realq_eventuallyEq {k : (FunctionField N)} {a b : ring N} (hb : (b : ℍ → ℂ) ≠ 0)
    (h : algebraMap (ring N) (FunctionField N) a / algebraMap (ring N) (FunctionField N) b = k) :
    realq N δ k =ᶠ[𝓝[≠] (0 : ℂ)] fun q => cfδ N δ (a : ℍ → ℂ) q / cfδ N δ (b : ℍ → ℂ) q := by
  have hx := cross_mul_eq N (den_ne_zero N k) hb ((num_div_den N k).trans h.symm)
  filter_upwards [eventually_cfδ_ne_zero N δ (den N k).2 (den_ne_zero N k),
    eventually_cfδ_ne_zero N δ b.2 hb, self_mem_nhdsWithin] with q h1 h2 hq
  have := congrFun hx (δ • T N q)
  simp only [Pi.mul_apply] at this
  simp only [realq, cf_eq_T N _ hq, precomp_apply] at h1 h2 ⊢
  field_simp
  linear_combination this

theorem realq_algebraMap (a : ring N) :
    realq N δ (algebraMap (ring N) (FunctionField N) a) =ᶠ[𝓝[≠] (0 : ℂ)] cfδ N δ (a : ℍ → ℂ) := by
  have h : algebraMap (ring N) (FunctionField N) a / algebraMap (ring N) (FunctionField N) 1 = algebraMap (ring N) (FunctionField N) a := by simp
  filter_upwards [realq_eventuallyEq N δ (a := a) (b := 1) (by simp) h, self_mem_nhdsWithin]
    with q hq hq0
  rw [hq]
  simp [cf_eq_T N _ hq0]

theorem realq_const (c : ℂ) : realq N δ (algebraMap ℂ (FunctionField N) c) =ᶠ[𝓝[≠] (0 : ℂ)] fun _ => c := by
  rw [IsScalarTower.algebraMap_apply ℂ (ring N) (FunctionField N)]
  filter_upwards [realq_algebraMap N δ (algebraMap ℂ (ring N) c), self_mem_nhdsWithin]
    with q hq hq0
  rw [hq]
  simp only [cfδ, cf_eq_T N _ hq0, precomp_apply]
  simp [Algebra.algebraMap_eq_smul_one]

theorem realq_mul (k l : (FunctionField N)) :
    realq N δ (k * l) =ᶠ[𝓝[≠] (0 : ℂ)] fun q => realq N δ k q * realq N δ l q := by
  have hb := mul_ne_zero_of_mem N (den N k).2 (den N l).2 (den_ne_zero N k)
    (den_ne_zero N l)
  have h : algebraMap (ring N) (FunctionField N) (num N k * num N l) /
      algebraMap (ring N) (FunctionField N) (den N k * den N l) = k * l := by
    rw [map_mul, map_mul, mul_div_mul_comm, num_div_den, num_div_den]
  filter_upwards [realq_eventuallyEq N δ (a := num N k * num N l)
    (b := den N k * den N l) hb h, self_mem_nhdsWithin] with q hq hq0
  rw [hq]
  simp only [realq, Subalgebra.coe_mul, cf_eq_T N _ hq0, precomp_apply, Pi.mul_apply]
  rw [mul_div_mul_comm]

theorem realq_add (k l : (FunctionField N)) :
    realq N δ (k + l) =ᶠ[𝓝[≠] (0 : ℂ)] fun q => realq N δ k q + realq N δ l q := by
  have hb := mul_ne_zero_of_mem N (den N k).2 (den N l).2 (den_ne_zero N k)
    (den_ne_zero N l)
  have hk := algebraMap_ne_zero N (den_ne_zero N k)
  have hl := algebraMap_ne_zero N (den_ne_zero N l)
  have h : algebraMap (ring N) (FunctionField N) (num N k * den N l + num N l * den N k) /
      algebraMap (ring N) (FunctionField N) (den N k * den N l) = k + l := by
    conv_rhs => rw [← num_div_den N k, ← num_div_den N l]
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  filter_upwards [realq_eventuallyEq N δ (a := num N k * den N l + num N l * den N k)
    (b := den N k * den N l) hb h,
    eventually_cfδ_ne_zero N δ (den N k).2 (den_ne_zero N k),
    eventually_cfδ_ne_zero N δ (den N l).2 (den_ne_zero N l), self_mem_nhdsWithin]
    with q hq h1 h2 hq0
  rw [hq]
  simp only [realq, cf_eq_T N _ hq0, precomp_apply] at h1 h2 ⊢
  simp only [Subalgebra.coe_mul, Subalgebra.coe_add, Pi.mul_apply, Pi.add_apply]
  field_simp

def ν (k : (FunctionField N)) : WithTop ℤ := meromorphicOrderAt (realq N δ k) 0

theorem ν_mul (x y : (FunctionField N)) : ν N δ (x * y) = ν N δ x + ν N δ y := by
  rw [ν, meromorphicOrderAt_congr (realq_mul N δ x y)]
  exact meromorphicOrderAt_mul (meromorphicAt_realq N δ x) (meromorphicAt_realq N δ y)

theorem ν_add (x y : (FunctionField N)) : min (ν N δ x) (ν N δ y) ≤ ν N δ (x + y) := by
  rw [ν, ν, ν, meromorphicOrderAt_congr (realq_add N δ x y)]
  exact meromorphicOrderAt_add (meromorphicAt_realq N δ x) (meromorphicAt_realq N δ y)

theorem ν_const (c : ℂ) (hc : c ≠ 0) : ν N δ (algebraMap ℂ (FunctionField N) c) = 0 := by
  rw [ν, meromorphicOrderAt_congr (realq_const N δ c)]
  classical
  rw [meromorphicOrderAt_const]
  simp [hc]

theorem ν_eq_top_iff (x : (FunctionField N)) : ν N δ x = ⊤ ↔ x = 0 := by
  constructor
  · intro h
    rw [ν, meromorphicOrderAt_eq_top_iff] at h
    have hden := eventually_cfδ_ne_zero N δ (den N x).2 (den_ne_zero N x)
    have hnum : ∀ᶠ q in 𝓝[≠] (0 : ℂ), cfδ N δ (num N x : ℍ → ℂ) q = 0 := by
      filter_upwards [h, hden] with q hq hd
      simp only [realq, div_eq_zero_iff] at hq
      exact hq.resolve_right hd
    by_contra hx
    have hnum0 : ((num N x : ring N) : ℍ → ℂ) ≠ 0 := by
      intro h0
      apply hx
      rw [← num_div_den N x]
      have : num N x = 0 := Subtype.ext h0
      rw [this, map_zero, zero_div]
    exact meromorphicOrderAt_cf_ne_top N (precomp_mem N δ (num N x).2) (precomp_ne_zero δ hnum0)
      (meromorphicOrderAt_eq_top_iff.mpr hnum)
  · rintro rfl
    have h := realq_const N δ 0
    rw [map_zero] at h
    rw [ν, meromorphicOrderAt_congr h, meromorphicOrderAt_eq_top_iff]
    exact Filter.Eventually.of_forall fun _ => rfl

theorem ν_ne_top {x : (FunctionField N)} (hx : x ≠ 0) : ν N δ x ≠ ⊤ := fun h => hx ((ν_eq_top_iff N δ x).mp h)

theorem tendsto_E4_atImInfty : Tendsto (fun τ : ℍ => ModularForm.E₄ τ) atImInfty (𝓝 1) := by
  have hana := ModularFormClass.analyticAt_cuspFunction_zero ModularForm.E₄ one_pos
    one_mem_strictPeriods_SL
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄
    one_mem_strictPeriods_SL
  have h0 : UpperHalfPlane.cuspFunction 1 (⇑ModularForm.E₄) 0 = 1 := by
    rw [UpperHalfPlane.cuspFunction_apply_zero one_pos hana hper,
      ← qExpansion_coeff_zero one_pos hana hper]
    exact EisensteinSeries.E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩
  have h1 := hana.continuousAt.tendsto.comp (qParam_tendsto_atImInfty one_pos)
  rw [h0] at h1
  refine h1.congr fun τ => ?_
  simp only [comp_apply]
  exact SlashInvariantFormClass.eq_cuspFunction ModularForm.E₄ τ one_mem_strictPeriods_SL
    one_ne_zero

def G : ℍ → ℂ := fun τ => ModularForm.E₄ τ ^ 3

theorem periodic_G : Periodic (G ∘ ofComplex) (N : ℝ) := by
  have hΓ : ((N : ℕ) : ℝ) ∈ (𝒮ℒ).strictPeriods := by
    rw [Subgroup.strictPeriods_SL2Z]
    exact ⟨N, by simp⟩
  have h := SlashInvariantFormClass.periodic_comp_ofComplex ModularForm.E₄ hΓ
  intro w
  have := h w
  simp only [comp_apply] at this ⊢
  simp only [G, this]

theorem analyticAt_cf_G : AnalyticAt ℂ (cf N G) 0 := by
  refine UpperHalfPlane.analyticAt_cuspFunction_zero (hN N) (periodic_G N) ?_ ?_
  · exact ModularForm.E₄.holo'.pow 3
  · have h1 : IsBoundedAtImInfty (⇑ModularForm.E₄) := by
      have : Fact (IsCusp OnePoint.infty 𝒮ℒ) :=
        ⟨Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL⟩
      exact ModularFormClass.bdd_at_infty ModularForm.E₄
    have : G = (⇑ModularForm.E₄) * (⇑ModularForm.E₄) * (⇑ModularForm.E₄) := by
      funext τ; simp [G]; ring
    rw [this]
    exact (h1.mul h1).mul h1

theorem cf_G_zero : cf N G 0 = 1 := by
  rw [cf, UpperHalfPlane.cuspFunction_apply_zero (hN N) (analyticAt_cf_G N) (periodic_G N)]
  have : Tendsto G atImInfty (𝓝 1) := by
    unfold G
    convert (tendsto_E4_atImInfty).pow 3 using 1
    norm_num
  exact this.limUnder_eq

theorem meromorphicOrderAt_cf_G : meromorphicOrderAt (cf N G) 0 = 0 := by
  apply (tendsto_ne_zero_iff_meromorphicOrderAt_eq_zero (analyticAt_cf_G N).meromorphicAt).mp
  refine ⟨1, one_ne_zero, ?_⟩
  have h := ((analyticAt_cf_G N).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  rwa [cf_G_zero] at h

theorem meromorphicOrderAt_cf_discriminant_pos : 0 < meromorphicOrderAt (cf N ModularForm.discriminant) 0 := by
  apply (tendsto_zero_iff_meromorphicOrderAt_pos (analyticAt_cf_discriminant N).meromorphicAt).mp
  have h := ((analyticAt_cf_discriminant N).continuousAt.tendsto).mono_left
    (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))
  rwa [cf_discriminant_zero] at h


theorem jField_ne_zero : jField N ≠ 0 := (transcendental_jField N).ne_zero


theorem ν_jField_neg : ν N δ (jField N) < 0 := by
  have hev : realq N δ (jField N) =ᶠ[𝓝[≠] (0 : ℂ)]
      (cf N G * (cf N ModularForm.discriminant)⁻¹) := by
    filter_upwards [realq_algebraMap N δ (jGen N), self_mem_nhdsWithin] with q hq hq0
    rw [jField, hq]
    simp only [cfδ, Pi.mul_apply, Pi.inv_apply, cf_eq_T N _ hq0, precomp_apply, coe_jGen,
      HolomorphicModularFunctions.j_smul_eq]
    rw [AnalyticJBasic.j, G, div_eq_mul_inv]
  rw [ν, meromorphicOrderAt_congr hev,
    meromorphicOrderAt_mul (analyticAt_cf_G N).meromorphicAt
      (analyticAt_cf_discriminant N).meromorphicAt.inv,
    meromorphicOrderAt_inv, meromorphicOrderAt_cf_G, zero_add]
  have hpos := meromorphicOrderAt_cf_discriminant_pos N
  have hne : meromorphicOrderAt (cf N ModularForm.discriminant) 0 ≠ ⊤ := by
    intro h
    rw [meromorphicOrderAt_eq_top_iff] at h
    obtain ⟨q, hq1, hq2⟩ := (h.and self_mem_nhdsWithin).exists
    exact (ModularForm.discriminant_ne_zero _) (by rwa [cf_eq_T N _ hq2] at hq1)
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hne
  rw [← hm] at hpos ⊢
  rw [← WithTop.coe_zero, WithTop.coe_lt_coe] at hpos
  rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  omega

theorem exists_ν_pos : ∃ x : (FunctionField N), 0 < ν N δ x ∧ ν N δ x ≠ ⊤ := by
  have hXt := ν_ne_top N δ (jField_ne_zero N)
  have hneg := ν_jField_neg N δ
  refine ⟨(jField N)⁻¹, ?_, ν_ne_top N δ (inv_ne_zero (jField_ne_zero N))⟩
  have hsum : ν N δ (jField N)⁻¹ + ν N δ (jField N) = 0 := by
    rw [← ν_mul, inv_mul_cancel₀ (jField_ne_zero N)]
    have := ν_const N δ 1 one_ne_zero
    rwa [map_one] at this
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hXt
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (ν_ne_top N δ (inv_ne_zero (jField_ne_zero N)))
  rw [← hm, ← hn, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hsum
  rw [← hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
  rw [← hn, ← WithTop.coe_zero, WithTop.coe_lt_coe]
  omega


end IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspOrder
