/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptation and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Four exact suppliers retained in verification/torsion-work/analytic/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AbelCircleIntegrals
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Group.Integral

/-! # Compact-support analytic residues for the Abel necessity theorem

The proof establishes holomorphic Stokes, the fundamental solution of dbar,
the compact-support residue identity, and local integrability of simple poles.
The singular kernel is controlled by radial cutoffs and explicit shrinking
error bounds, rather than assuming a residue theorem on a modular curve.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AbelCompactResidues


open MeasureTheory Filter Complex Metric Set
open scoped Topology

namespace HolomorphicStokes

theorem continuous_mul_of_tsupport_subset {V : Set ℂ} {f g : ℂ → ℂ} (hV : IsOpen V)
    (hf : ContinuousOn f V) (hg : Continuous g) (hgV : tsupport g ⊆ V) :
    Continuous fun z => f z * g z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ V
  · exact (hf.continuousAt (hV.mem_nhds hz)).mul hg.continuousAt
  · have hz' : z ∉ tsupport g := fun h' => hz (hgV h')
    have h0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    have : (fun w => f w * g w) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h0] with w hw
      simp [hw]
    exact (continuousAt_congr this).2 continuousAt_const

theorem integrable_mul_of_tsupport_subset {V : Set ℂ} {f g : ℂ → ℂ} (hV : IsOpen V)
    (hf : ContinuousOn f V) (hg : Continuous g) (hgs : HasCompactSupport g)
    (hgV : tsupport g ⊆ V) : Integrable fun z => f z * g z :=
  (continuous_mul_of_tsupport_subset hV hf hg hgV).integrable_of_hasCompactSupport hgs.mul_left

theorem main (V : Set ℂ) (hV : IsOpen V) (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G V)
    (h : ℂ → ℂ) (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (hV' : tsupport h ⊆ V) :
    ∫ z, G z * ((fderiv ℝ h z 1 + I * fderiv ℝ h z I) / 2) = 0 := by

  have hGa : AnalyticOnNhd ℂ G V := hG.analyticOnNhd hV
  have hGcont : ContinuousOn G V := hG.continuousOn
  have hGc1 : ContDiffOn ℝ 1 G V := (hGa.contDiffOn (n := 1) hV.uniqueDiffOn).restrict_scalars ℝ
  have hdGcont : ∀ v : ℂ, ContinuousOn (fun z => fderiv ℝ G z v) V := fun v =>
    (hGc1.continuousOn_fderiv_of_isOpen hV le_rfl).clm_apply continuousOn_const
  have hhd : Differentiable ℝ h := hh.differentiable one_ne_zero
  have hdh : ∀ v : ℂ, Continuous fun z => fderiv ℝ h z v := fun v =>
    (hh.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdh_supp : ∀ v : ℂ, HasCompactSupport fun z => fderiv ℝ h z v := fun v =>
    hsupp.fderiv_apply ℝ v
  have hdh_tsupp : ∀ v : ℂ, tsupport (fun z => fderiv ℝ h z v) ⊆ V := fun v =>
    (tsupport_fderiv_apply_subset ℝ v).trans hV'
  have hI2 : ∀ v : ℂ, Integrable fun z => G z * fderiv ℝ h z v := fun v =>
    integrable_mul_of_tsupport_subset hV hGcont (hdh v) (hdh_supp v) (hdh_tsupp v)

  have hibp : ∀ v : ℂ, ∫ z, G z * fderiv ℝ h z v = -∫ z, fderiv ℝ G z v * h z := by
    intro v
    apply integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    · exact integrable_mul_of_tsupport_subset hV (hdGcont v) hh.continuous hsupp hV'
    · exact hI2 v
    · exact integrable_mul_of_tsupport_subset hV hGcont hh.continuous hsupp hV'
    · intro x hx
      exact (hG.differentiableAt (hV.mem_nhds (hV' hx))).restrictScalars ℝ
    · intro x _
      exact hhd x

  have hCR : ∀ z ∈ V, fderiv ℝ G z 1 + I * fderiv ℝ G z I = 0 := by
    intro z hz
    have hd : DifferentiableAt ℂ G z := hG.differentiableAt (hV.mem_nhds hz)
    rw [hd.hasDerivAt.complexToReal_fderiv.fderiv]
    simp only [smul_apply, one_apply_eq_self, smul_eq_mul]
    linear_combination deriv G z * I_mul_I
  have hA : ∫ z, fderiv ℝ G z 1 * h z = ∫ z, (-I) * (fderiv ℝ G z I * h z) := by
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    by_cases hz : z ∈ tsupport h
    · have := hCR z (hV' hz)
      show fderiv ℝ G z 1 * h z = (-I) * (fderiv ℝ G z I * h z)
      linear_combination (h z) * this
    · simp [image_eq_zero_of_notMem_tsupport hz]
  calc ∫ z, G z * ((fderiv ℝ h z 1 + I * fderiv ℝ h z I) / 2)
      = ∫ z, ((1 / 2 : ℂ) * (G z * fderiv ℝ h z 1) + (I / 2) * (G z * fderiv ℝ h z I)) := by
        congr 1
        funext z
        ring
    _ = (1 / 2 : ℂ) * (∫ z, G z * fderiv ℝ h z 1) + (I / 2) * (∫ z, G z * fderiv ℝ h z I) := by
        rw [integral_add ((hI2 1).const_mul _) ((hI2 I).const_mul _), integral_const_mul,
          integral_const_mul]
    _ = 0 := by
        rw [hibp 1, hibp I, hA, integral_const_mul]
        ring

end HolomorphicStokes

open Complex MeasureTheory in
theorem integral_mul_dbar_eq_zero_of_differentiableOn
    (V : Set ℂ) (hV : IsOpen V) (G : ℂ → ℂ) (hG : DifferentiableOn ℂ G V)
    (h : ℂ → ℂ) (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (hV' : tsupport h ⊆ V) :
    ∫ z, G z * ((fderiv ℝ h z 1 + I * fderiv ℝ h z I) / 2) = 0 :=
  HolomorphicStokes.main V hV G hG h hh hsupp hV'


open MeasureTheory Filter Complex Metric Set
open scoped Topology Real InnerProductSpace

namespace DbarFundamental

noncomputable def D (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

noncomputable def φ (t : ℝ) : ℝ := Real.smoothTransition (2 - t)

theorem φ_contDiff : ContDiff ℝ 2 φ :=
  (Real.smoothTransition.contDiff (n := 2)).comp (contDiff_const.sub contDiff_id)

theorem φ_of_le_one {t : ℝ} (ht : t ≤ 1) : φ t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

theorem φ_of_two_le {t : ℝ} (ht : 2 ≤ t) : φ t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem φ_differentiable : Differentiable ℝ φ := φ_contDiff.differentiable (by norm_num)

theorem deriv_φ_continuous : Continuous (deriv φ) := φ_contDiff.continuous_deriv (by norm_num)

theorem deriv_φ_of_two_lt {t : ℝ} (ht : 2 < t) : deriv φ t = 0 := by
  have : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact φ_of_two_le (le_of_lt hs)
  rw [this.deriv_eq, deriv_const]

theorem deriv_φ_of_lt_one {t : ℝ} (ht : t < 1) : deriv φ t = 0 := by
  have : φ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact φ_of_le_one (le_of_lt hs)
  rw [this.deriv_eq, deriv_const]

theorem exists_bound_deriv_φ : ∃ C, 0 ≤ C ∧ ∀ t, ‖deriv φ t‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    deriv_φ_continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun t => ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 4
  · exact (hC t ht).trans (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with ht | ht
    · rw [deriv_φ_of_lt_one (by linarith)]; simp
    · rw [deriv_φ_of_two_lt (by linarith)]; simp

noncomputable def η (a : ℂ) (ε : ℝ) (z : ℂ) : ℂ := ((φ (‖z - a‖ ^ 2 / ε ^ 2) : ℝ) : ℂ)

variable (a : ℂ) {ε : ℝ}

theorem η_contDiff (ε : ℝ) : ContDiff ℝ 1 (η a ε) := by
  unfold η
  refine ofRealCLM.contDiff.comp ?_
  refine (φ_contDiff.of_le (by norm_num)).comp ?_
  exact ((contDiff_id.sub contDiff_const).norm_sq ℝ).div_const _

theorem η_eq_one (hε : 0 < ε) {z : ℂ} (hz : ‖z - a‖ ≤ ε) : η a ε z = 1 := by
  unfold η
  rw [φ_of_le_one, ofReal_one]
  rw [div_le_one (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) hz 2

theorem η_eq_zero (hε : 0 < ε) {z : ℂ} (hz : 2 * ε ≤ ‖z - a‖) : η a ε z = 0 := by
  unfold η
  rw [φ_of_two_le, ofReal_zero]
  rw [le_div_iff₀ (by positivity)]
  have h4 : (2 * ε) ^ 2 ≤ ‖z - a‖ ^ 2 := pow_le_pow_left₀ (by positivity) hz 2
  nlinarith

theorem η_hasCompactSupport (hε : 0 < ε) : HasCompactSupport (η a ε) := by
  refine HasCompactSupport.intro (isCompact_closedBall a (2 * ε)) fun z hz => ?_
  rw [mem_closedBall, dist_eq_norm, not_le] at hz
  exact η_eq_zero a hε hz.le

theorem hasFDerivAt_η (z : ℂ) :
    HasFDerivAt (η a ε) (ofRealCLM.comp ((deriv φ (‖z - a‖ ^ 2 / ε ^ 2) * (1 / ε ^ 2)) •
      ((2 : ℕ) • ((innerSL ℝ) (z - a)).comp (ContinuousLinearMap.id ℝ ℂ)))) z := by
  have hN : HasFDerivAt (fun w : ℂ => ‖w - a‖ ^ 2)
      ((2 : ℕ) • ((innerSL ℝ) (z - a)).comp (ContinuousLinearMap.id ℝ ℂ)) z :=
    ((hasFDerivAt_id z).sub_const a).norm_sq
  have hg : HasDerivAt (fun t : ℝ => φ (t / ε ^ 2))
      (deriv φ (‖z - a‖ ^ 2 / ε ^ 2) * (1 / ε ^ 2)) (‖z - a‖ ^ 2) := by
    have h1 : HasDerivAt (fun t : ℝ => t / ε ^ 2) (1 / ε ^ 2) (‖z - a‖ ^ 2) :=
      (hasDerivAt_id _).div_const _
    exact ((φ_differentiable _).hasDerivAt).comp _ h1
  have key := ofRealCLM.hasFDerivAt.comp z (hg.comp_hasFDerivAt z hN)
  exact key.congr_of_eventuallyEq (Eventually.of_forall fun w => by
    simp only [η, Function.comp_apply, ofRealCLM_apply])

theorem fderiv_η_apply (z v : ℂ) :
    fderiv ℝ (η a ε) z v =
      ((deriv φ (‖z - a‖ ^ 2 / ε ^ 2) / ε ^ 2 * (2 * ⟪z - a, v⟫_ℝ) : ℝ) : ℂ) := by
  rw [(hasFDerivAt_η a z).fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, FunLike.coe_smul,
    Pi.smul_apply, two_smul, add_apply, ContinuousLinearMap.coe_id', id_eq,
    coe_innerSL_apply, smul_eq_mul, ofRealCLM_apply]
  push_cast
  ring

theorem D_η (z : ℂ) :
    D (η a ε) z = ((deriv φ (‖z - a‖ ^ 2 / ε ^ 2) / ε ^ 2 : ℝ) : ℂ) * (z - a) := by
  unfold D
  rw [fderiv_η_apply a, fderiv_η_apply a]
  have h1 : ⟪z - a, (1 : ℂ)⟫_ℝ = (z - a).re := by simp [Complex.inner]
  have h2 : ⟪z - a, I⟫_ℝ = (z - a).im := by simp [Complex.inner]; ring
  rw [h1, h2]
  push_cast
  linear_combination (((deriv φ (‖z - a‖ ^ 2 / ε ^ 2) : ℝ) : ℂ) / (ε : ℂ) ^ 2) * re_add_im (z - a)

theorem D_η_eq_zero (hε : 0 < ε) {z : ℂ} (hz : 2 * ε < ‖z - a‖) : D (η a ε) z = 0 := by
  rw [D_η a, deriv_φ_of_two_lt, zero_div, ofReal_zero, zero_mul]
  rw [lt_div_iff₀ (by positivity)]
  have h0 : 0 ≤ 2 * ε := by positivity
  have h4 : (2 * ε) ^ 2 < ‖z - a‖ ^ 2 := pow_lt_pow_left₀ hz h0 two_ne_zero
  nlinarith

theorem norm_D_η_le (hε : 0 < ε) {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ t, ‖deriv φ t‖ ≤ C) (z : ℂ) :
    ‖D (η a ε) z‖ ≤ (2 * C / ε) * (closedBall a (2 * ε)).indicator (fun _ => (1 : ℝ)) z := by
  by_cases hz : z ∈ closedBall a (2 * ε)
  · rw [indicator_of_mem hz, mul_one, D_η a, norm_mul, Complex.norm_real, norm_div,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ε ^ 2)]
    rw [mem_closedBall, dist_eq_norm] at hz
    calc ‖deriv φ (‖z - a‖ ^ 2 / ε ^ 2)‖ / ε ^ 2 * ‖z - a‖
        ≤ C / ε ^ 2 * (2 * ε) := by gcongr; exact hC _
      _ = 2 * C / ε := by field_simp
  · rw [indicator_of_notMem hz, mul_zero]
    rw [mem_closedBall, dist_eq_norm, not_le] at hz
    rw [D_η_eq_zero a hε hz, norm_zero]

theorem norm_η_le_one (ε : ℝ) (z : ℂ) : ‖η a ε z‖ ≤ 1 := by
  unfold η φ
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  exact Real.smoothTransition.le_one _

theorem D_add {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D (fun w => f w + g w) z = D f z + D g z := by
  unfold D
  rw [fderiv_fun_add hf hg]
  simp only [add_apply]
  ring

theorem D_mul {f g : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    D (fun w => f w * g w) z = f z * D g z + g z * D f z := by
  unfold D
  rw [fderiv_fun_mul hf hg]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul]
  ring

theorem D_continuous {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (D f) := by
  unfold D
  have hc : ∀ v : ℂ, Continuous fun z => fderiv ℝ f z v := fun v =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((hc 1).add (continuous_const.mul (hc I))).div_const _

theorem D_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) : D f z = 0 := by
  simp [D, fderiv_of_notMem_tsupport ℝ hz]

theorem D_hasCompactSupport {f : ℂ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (D f) :=
  HasCompactSupport.intro hf fun _ hz => D_eq_zero_of_notMem_tsupport hz

theorem integrableOn_inv (r : ℝ) : IntegrableOn (fun x : ℂ => x⁻¹) (ball 0 r) := by
  have hd : 1 ≤ Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; norm_num
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) hd (C := 1) (α := 1) ?_ ?_ ?_
  · rw [Complex.finrank_real_complex]; norm_num
  · refine Eventually.of_forall fun x => le_of_eq ?_
    rw [norm_inv, Real.rpow_neg_one, one_mul]
  · exact measurable_inv.aestronglyMeasurable

theorem integrableOn_inv_sub (r : ℝ) : IntegrableOn (fun z : ℂ => (z - a)⁻¹) (ball a r) := by
  have hT := (measurePreserving_add_right (volume : Measure ℂ) a).integrableOn_comp_preimage
    (measurableEmbedding_addRight a) (f := fun z : ℂ => (z - a)⁻¹) (s := ball a r)
  rw [← hT]
  have hpre : (fun x : ℂ => x + a) ⁻¹' ball a r = ball 0 r := by
    ext x
    simp only [mem_preimage, mem_ball_iff_norm, add_sub_cancel_right, sub_zero]
  rw [hpre]
  simp only [Function.comp_def, add_sub_cancel_right]
  exact integrableOn_inv r

theorem integrable_inv_sub_mul {u : ℂ → ℂ} (hu : Continuous u) (hus : HasCompactSupport u) :
    Integrable fun z => (z - a)⁻¹ * u z := by
  obtain ⟨R, hR⟩ := hus.isCompact.isBounded.subset_closedBall a
  have hq : IntegrableOn (fun z : ℂ => (z - a)⁻¹) (closedBall a (R + 1)) :=
    (integrableOn_inv_sub a (R + 2)).mono_set (closedBall_subset_ball (by linarith))
  have h1 : IntegrableOn (fun z => (z - a)⁻¹ * u z) (closedBall a (R + 1)) :=
    hq.mul_continuousOn hu.continuousOn (isCompact_closedBall _ _)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro z hz
  have huz : u z ≠ 0 := fun h0 => hz (by simp [h0])
  exact closedBall_subset_closedBall (by linarith) (hR (subset_tsupport _ huz))

theorem integral_radial (f : ℝ → ℝ) : ∫ z : ℂ, f ‖z - a‖ = 2 * π * ∫ y in Ioi 0, y * f y := by
  have h1 := integral_sub_right_eq_self (μ := (volume : Measure ℂ)) (fun x : ℂ => f ‖x‖) a
  rw [h1, integral_fun_norm_addHaar]
  rw [Complex.finrank_real_complex, measureReal_def, Complex.volume_ball]
  simp [mul_assoc]

theorem integral_indicator_inv_norm {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ z : ℂ, (Iic ρ).indicator (fun y : ℝ => y⁻¹) ‖z - a‖ = 2 * π * ρ := by
  rw [integral_radial a ((Iic ρ).indicator fun y : ℝ => y⁻¹)]
  have h1 : ∫ y in Ioi (0 : ℝ), y * (Iic ρ).indicator (fun y : ℝ => y⁻¹) y
      = ∫ y in Ioi (0 : ℝ), (Iic ρ).indicator (fun _ => (1 : ℝ)) y := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    by_cases hyρ : y ∈ Iic ρ
    · rw [indicator_of_mem hyρ, indicator_of_mem hyρ, mul_inv_cancel₀ (ne_of_gt hy)]
    · rw [indicator_of_notMem hyρ, indicator_of_notMem hyρ, mul_zero]
  rw [h1, setIntegral_indicator measurableSet_Iic, setIntegral_const, Ioi_inter_Iic,
    Real.volume_real_Ioc_of_le hρ.le]
  simp

theorem integral_deriv_φ (hε : 0 < ε) :
    ∫ z : ℂ, deriv φ (‖z - a‖ ^ 2 / ε ^ 2) / ε ^ 2 = -π := by
  have h1 := integral_radial a (fun y => deriv φ (y ^ 2 / ε ^ 2) / ε ^ 2)
  rw [h1]

  have hderiv : ∀ y : ℝ, HasDerivAt (fun y : ℝ => φ (y ^ 2 / ε ^ 2) / 2)
      (y * (deriv φ (y ^ 2 / ε ^ 2) / ε ^ 2)) y := by
    intro y
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / ε ^ 2) (2 * y / ε ^ 2) y := by
      have := (hasDerivAt_pow 2 y).div_const (ε ^ 2)
      refine this.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    have h3 := (((φ_differentiable _).hasDerivAt).comp y h2).div_const 2
    refine h3.congr_deriv ?_
    ring
  have hzero : ∀ y : ℝ, 2 * ε ≤ |y| → deriv φ (y ^ 2 / ε ^ 2) = 0 := by
    intro y hy
    apply deriv_φ_of_two_lt
    rw [lt_div_iff₀ (by positivity)]
    have h0 : 0 ≤ 2 * ε := by positivity
    have h4 : (2 * ε) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ h0 hy 2
    have h5 : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  have hcont : Continuous fun y : ℝ => y * (deriv φ (y ^ 2 / ε ^ 2) / ε ^ 2) :=
    continuous_id.mul ((deriv_φ_continuous.comp ((continuous_pow 2).div_const _)).div_const _)
  have hcs : HasCompactSupport fun y : ℝ => y * (deriv φ (y ^ 2 / ε ^ 2) / ε ^ 2) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := -(2 * ε)) (b := 2 * ε)) fun y hy => ?_
    rw [mem_Icc, not_and_or, not_le, not_le] at hy
    have : 2 * ε ≤ |y| := by
      rcases hy with hy | hy
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    rw [hzero y this]
    simp
  have htend : Tendsto (fun y : ℝ => φ (y ^ 2 / ε ^ 2) / 2) atTop (𝓝 0) := by
    refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
    filter_upwards [eventually_ge_atTop (2 * ε)] with y hy
    rw [φ_of_two_le, zero_div]
    rw [le_div_iff₀ (by positivity)]
    have h0 : 0 ≤ 2 * ε := by positivity
    have h4 : (2 * ε) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ h0 hy 2
    nlinarith
  have hΦc : Continuous fun y : ℝ => φ (y ^ 2 / ε ^ 2) / 2 :=
    (φ_differentiable.continuous.comp ((continuous_pow 2).div_const _)).div_const _
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto (a := 0)
    hΦc.continuousWithinAt (fun y _ => hderiv y)
    (hcont.integrable_of_hasCompactSupport hcs).integrableOn htend
  rw [hI, φ_of_le_one (by norm_num)]
  ring

theorem integral_inv_sub_mul_D_η (hε : 0 < ε) : ∫ z, (z - a)⁻¹ * D (η a ε) z = -π := by
  have hae : (fun z => (z - a)⁻¹ * D (η a ε) z)
      =ᵐ[volume] fun z => ((deriv φ (‖z - a‖ ^ 2 / ε ^ 2) / ε ^ 2 : ℝ) : ℂ) := by
    filter_upwards [(Set.countable_singleton a).ae_notMem volume] with z hz
    rw [mem_singleton_iff] at hz
    rw [D_η a, mul_left_comm, inv_mul_cancel₀ (sub_ne_zero.2 hz), mul_one]
  rw [integral_congr_ae hae, integral_complex_ofReal, integral_deriv_φ a hε]
  push_cast
  ring

theorem main (h : ℂ → ℂ) (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    ∫ z, (z - a)⁻¹ * D h z = -π * h a := by

  obtain ⟨C, hC0, hC⟩ := exists_bound_deriv_φ
  obtain ⟨L, hL⟩ := hh.lipschitzWith_of_hasCompactSupport hsupp one_ne_zero
  obtain ⟨M, hM⟩ := (D_continuous hh).bounded_above_of_compact_support (D_hasCompactSupport hsupp)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM a)
  have hhd : Differentiable ℝ h := hh.differentiable one_ne_zero

  have key : ∀ ε : ℝ, 0 < ε →
      ‖(∫ z, (z - a)⁻¹ * D h z) - (-π * h a)‖ ≤ (4 * π * M + 8 * π * L * C) * ε := by
    intro ε hε

    set e : ℂ → ℂ := η a ε with he_def
    have he1 : ContDiff ℝ 1 e := η_contDiff a ε
    have hed : Differentiable ℝ e := he1.differentiable one_ne_zero
    have hecs : HasCompactSupport e := η_hasCompactSupport a hε
    set k₁ : ℂ → ℂ := fun z => h z * e z with hk₁_def
    set k₂ : ℂ → ℂ := fun z => h z * (1 - e z) with hk₂_def
    have hk₁ : ContDiff ℝ 1 k₁ := hh.mul he1
    have hk₂ : ContDiff ℝ 1 k₂ := hh.mul (contDiff_const.sub he1)
    have hk₁cs : HasCompactSupport k₁ := hsupp.mul_right
    have hk₂cs : HasCompactSupport k₂ := hsupp.mul_right

    have hDsum : ∀ z, D h z = D k₁ z + D k₂ z := by
      intro z
      rw [← D_add (hk₁.differentiable one_ne_zero z) (hk₂.differentiable one_ne_zero z)]
      congr 1
      funext w
      simp only [hk₁_def, hk₂_def]
      ring
    have hDk₁ : ∀ z, D k₁ z = h z * D e z + e z * D h z := fun z => D_mul (hhd z) (hed z)

    have hI₁ : Integrable fun z => (z - a)⁻¹ * D k₁ z :=
      integrable_inv_sub_mul a (D_continuous hk₁) (D_hasCompactSupport hk₁cs)
    have hI₂ : Integrable fun z => (z - a)⁻¹ * D k₂ z :=
      integrable_inv_sub_mul a (D_continuous hk₂) (D_hasCompactSupport hk₂cs)
    have hI₃ : Integrable fun z => (z - a)⁻¹ * ((h z - h a) * D e z) :=
      integrable_inv_sub_mul a ((hh.continuous.sub continuous_const).mul (D_continuous he1))
        (D_hasCompactSupport hecs).mul_left
    have hI₄ : Integrable fun z => (z - a)⁻¹ * (e z * D h z) :=
      integrable_inv_sub_mul a (he1.continuous.mul (D_continuous hh))
        (D_hasCompactSupport hsupp).mul_left
    have hI₅ : Integrable fun z => (z - a)⁻¹ * D e z :=
      integrable_inv_sub_mul a (D_continuous he1) (D_hasCompactSupport hecs)

    have hfar : ∫ z, (z - a)⁻¹ * D k₂ z = 0 := by
      have hVo : IsOpen {z : ℂ | ε / 2 < ‖z - a‖} :=
        isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
      have hq : DifferentiableOn ℂ (fun z : ℂ => (z - a)⁻¹) {z : ℂ | ε / 2 < ‖z - a‖} := by
        intro z hz
        have hza : z - a ≠ 0 := by
          intro h0
          simp only [mem_ofPred_eq, h0, norm_zero] at hz
          linarith
        exact ((differentiableAt_id.sub_const a).inv hza).differentiableWithinAt
      have hsub : tsupport k₂ ⊆ {z : ℂ | ε / 2 < ‖z - a‖} := by
        have hcl : IsClosed {z : ℂ | ε ≤ ‖z - a‖} :=
          isClosed_le continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))
        refine (closure_minimal (fun z hz => ?_) hcl).trans fun z hz => ?_
        · rw [mem_ofPred_eq]
          by_contra hlt
          push Not at hlt
          apply hz
          simp only [hk₂_def, he_def, η_eq_one a hε hlt.le, sub_self, mul_zero]
        · simp only [mem_ofPred_eq] at hz ⊢
          linarith
      exact integral_mul_dbar_eq_zero_of_differentiableOn _ hVo _ hq k₂ hk₂ hk₂cs hsub

    have hmodel : ∫ z, (z - a)⁻¹ * D e z = -π := integral_inv_sub_mul_D_η a hε

    have hE₁ : ‖∫ z, (z - a)⁻¹ * (e z * D h z)‖ ≤ 4 * π * M * ε := by
      have hg : Integrable fun z : ℂ => M * (Iic (2 * ε)).indicator (fun y : ℝ => y⁻¹) ‖z - a‖ := by
        have h1 : Integrable ((closedBall a (2 * ε)).indicator fun z : ℂ => (z - a)⁻¹) :=
          ((integrableOn_inv_sub a (2 * ε + 1)).mono_set
            (closedBall_subset_ball (by linarith))).integrable_indicator measurableSet_closedBall
        refine (h1.norm.const_mul M).congr (Eventually.of_forall fun z => ?_)
        simp only [norm_indicator_eq_indicator_norm, norm_inv]
        congr 1
        by_cases hz : z ∈ closedBall a (2 * ε)
        · rw [indicator_of_mem hz, indicator_of_mem]
          rwa [mem_closedBall, dist_eq_norm] at hz
        · rw [indicator_of_notMem hz, indicator_of_notMem]
          rwa [mem_closedBall, dist_eq_norm] at hz
      calc ‖∫ z, (z - a)⁻¹ * (e z * D h z)‖
          ≤ ∫ z : ℂ, M * (Iic (2 * ε)).indicator (fun y : ℝ => y⁻¹) ‖z - a‖ := by
            refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun z => ?_)
            by_cases hz : ‖z - a‖ ∈ Iic (2 * ε)
            · rw [indicator_of_mem hz, norm_mul, norm_mul, norm_inv, mul_comm M]
              gcongr
              calc ‖e z‖ * ‖D h z‖ ≤ 1 * M := by
                    gcongr
                    · exact norm_η_le_one a ε z
                    · exact hM z
                _ = M := one_mul M
            · rw [indicator_of_notMem hz, mul_zero]
              rw [mem_Iic, not_le] at hz
              rw [he_def, η_eq_zero a hε hz.le]
              simp
        _ = 4 * π * M * ε := by
            rw [integral_const_mul, integral_indicator_inv_norm a (by positivity)]
            ring

    have hE₂ : ‖∫ z, (z - a)⁻¹ * ((h z - h a) * D e z)‖ ≤ 8 * π * L * C * ε := by
      have hg : Integrable fun z : ℂ =>
          L * ((2 * C / ε) * (closedBall a (2 * ε)).indicator (fun _ => (1 : ℝ)) z) :=
        (((continuousOn_const.integrableOn_compact (isCompact_closedBall a (2 * ε))
          ).integrable_indicator measurableSet_closedBall).const_mul _).const_mul _
      calc ‖∫ z, (z - a)⁻¹ * ((h z - h a) * D e z)‖
          ≤ ∫ z : ℂ, L * ((2 * C / ε) * (closedBall a (2 * ε)).indicator (fun _ => (1 : ℝ)) z) := by
            refine norm_integral_le_of_norm_le hg (Eventually.of_forall fun z => ?_)
            have hqa : ‖(z - a)⁻¹‖ * ‖z - a‖ ≤ 1 := by
              rw [norm_inv]
              rcases eq_or_ne ‖z - a‖ 0 with h0 | h0
              · simp [h0]
              · rw [inv_mul_cancel₀ h0]
            calc ‖(z - a)⁻¹ * ((h z - h a) * D e z)‖
                = ‖(z - a)⁻¹‖ * (‖h z - h a‖ * ‖D e z‖) := by rw [norm_mul, norm_mul]
              _ ≤ ‖(z - a)⁻¹‖ * ((L * ‖z - a‖) * ‖D e z‖) := by
                  gcongr
                  exact hL.norm_sub_le z a
              _ = (‖(z - a)⁻¹‖ * ‖z - a‖) * (L * ‖D e z‖) := by ring
              _ ≤ 1 * (L * ‖D e z‖) := by gcongr
              _ ≤ L * ((2 * C / ε) * (closedBall a (2 * ε)).indicator (fun _ => (1 : ℝ)) z) := by
                  rw [one_mul]
                  gcongr
                  exact norm_D_η_le a hε hC0 hC z
        _ = 8 * π * L * C * ε := by
            rw [integral_const_mul, integral_const_mul,
              integral_indicator_const _ measurableSet_closedBall, measureReal_def,
              Complex.volume_closedBall]
            simp only [smul_eq_mul, mul_one]
            rw [ENNReal.toReal_mul, ← ENNReal.ofReal_pow (by positivity), ENNReal.toReal_ofReal
              (by positivity)]
            simp
            field_simp
            ring

    have hsplit : (∫ z, (z - a)⁻¹ * D h z) - (-π * h a)
        = (∫ z, (z - a)⁻¹ * (e z * D h z)) + ∫ z, (z - a)⁻¹ * ((h z - h a) * D e z) := by
      have h1 : ∫ z, (z - a)⁻¹ * D h z
          = (∫ z, (z - a)⁻¹ * D k₁ z) + ∫ z, (z - a)⁻¹ * D k₂ z := by
        rw [← integral_add hI₁ hI₂]
        congr 1
        funext z
        rw [hDsum z]
        ring
      have h2 : ∫ z, (z - a)⁻¹ * D k₁ z
          = (∫ z, (z - a)⁻¹ * ((h z - h a) * D e z)) + (h a * ∫ z, (z - a)⁻¹ * D e z)
            + ∫ z, (z - a)⁻¹ * (e z * D h z) := by
        have h3 : (fun z => (z - a)⁻¹ * D k₁ z) = fun z =>
            ((z - a)⁻¹ * ((h z - h a) * D e z) + h a * ((z - a)⁻¹ * D e z))
              + (z - a)⁻¹ * (e z * D h z) := by
          funext z
          rw [hDk₁ z]
          ring
        have hI₆ : Integrable fun z =>
            (z - a)⁻¹ * ((h z - h a) * D e z) + h a * ((z - a)⁻¹ * D e z) :=
          hI₃.add (hI₅.const_mul _)
        rw [h3, integral_add hI₆ hI₄, integral_add hI₃ (hI₅.const_mul _), integral_const_mul]
      rw [h1, hfar, add_zero, h2, hmodel]
      ring
    rw [hsplit]
    calc ‖(∫ z, (z - a)⁻¹ * (e z * D h z)) + ∫ z, (z - a)⁻¹ * ((h z - h a) * D e z)‖
        ≤ 4 * π * M * ε + 8 * π * L * C * ε := norm_add_le_of_le hE₁ hE₂
      _ = (4 * π * M + 8 * π * L * C) * ε := by ring

  set K : ℝ := 4 * π * M + 8 * π * L * C with hK
  have hK0 : 0 ≤ K := by positivity
  have h0 : ‖(∫ z, (z - a)⁻¹ * D h z) - (-π * h a)‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    have := key (δ / (K + 1)) (by positivity)
    rw [zero_add]
    refine this.trans ?_
    rw [mul_div_assoc']
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have := norm_le_zero_iff.1 h0
  exact sub_eq_zero.1 this

end DbarFundamental

open Complex MeasureTheory in
open scoped Real in
theorem integral_inv_sub_mul_dbar_eq_neg_pi_mul
    (a : ℂ) (h : ℂ → ℂ) (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) :
    ∫ z, (z - a)⁻¹ * ((fderiv ℝ h z 1 + I * fderiv ℝ h z I) / 2) = -π * h a :=
  DbarFundamental.main a h hh hsupp


open MeasureTheory Filter Complex Metric Set
open scoped Topology Real

namespace CauchyPompeiuResidue

noncomputable def D (f : ℂ → ℂ) (z : ℂ) : ℂ := (fderiv ℝ f z 1 + I * fderiv ℝ f z I) / 2

theorem D_continuous {f : ℂ → ℂ} (hf : ContDiff ℝ 1 f) : Continuous (D f) := by
  unfold D
  have hc : ∀ v : ℂ, Continuous fun z => fderiv ℝ f z v := fun v =>
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact ((hc 1).add (continuous_const.mul (hc I))).div_const _

theorem D_eq_zero_of_notMem_tsupport {f : ℂ → ℂ} {z : ℂ} (hz : z ∉ tsupport f) : D f z = 0 := by
  simp [D, fderiv_of_notMem_tsupport ℝ hz]

theorem D_hasCompactSupport {f : ℂ → ℂ} (hf : HasCompactSupport f) : HasCompactSupport (D f) :=
  HasCompactSupport.intro hf fun _ hz => D_eq_zero_of_notMem_tsupport hz

theorem tsupport_D_subset (f : ℂ → ℂ) : tsupport (D f) ⊆ tsupport f :=
  closure_minimal (fun _ hz => by
    by_contra h'
    exact hz (D_eq_zero_of_notMem_tsupport h')) (isClosed_tsupport f)

theorem integrableOn_inv (r : ℝ) : IntegrableOn (fun x : ℂ => x⁻¹) (ball 0 r) := by
  have hd : 1 ≤ Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; norm_num
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) hd (C := 1) (α := 1) ?_ ?_ ?_
  · rw [Complex.finrank_real_complex]; norm_num
  · refine Eventually.of_forall fun x => le_of_eq ?_
    rw [norm_inv, Real.rpow_neg_one, one_mul]
  · exact measurable_inv.aestronglyMeasurable

theorem integrableOn_inv_sub (a : ℂ) (r : ℝ) :
    IntegrableOn (fun z : ℂ => (z - a)⁻¹) (ball a r) := by
  have hT := (measurePreserving_add_right (volume : Measure ℂ) a).integrableOn_comp_preimage
    (measurableEmbedding_addRight a) (f := fun z : ℂ => (z - a)⁻¹) (s := ball a r)
  rw [← hT]
  have hpre : (fun x : ℂ => x + a) ⁻¹' ball a r = ball 0 r := by
    ext x
    simp only [mem_preimage, mem_ball_iff_norm, add_sub_cancel_right, sub_zero]
  rw [hpre]
  simp only [Function.comp_def, add_sub_cancel_right]
  exact integrableOn_inv r

theorem integrable_inv_sub_mul (a : ℂ) {u : ℂ → ℂ} (hu : Continuous u)
    (hus : HasCompactSupport u) : Integrable fun z => (z - a)⁻¹ * u z := by
  obtain ⟨R, hR⟩ := hus.isCompact.isBounded.subset_closedBall a
  have hq : IntegrableOn (fun z : ℂ => (z - a)⁻¹) (closedBall a (R + 1)) :=
    (integrableOn_inv_sub a (R + 2)).mono_set (closedBall_subset_ball (by linarith))
  have h1 : IntegrableOn (fun z => (z - a)⁻¹ * u z) (closedBall a (R + 1)) :=
    hq.mul_continuousOn hu.continuousOn (isCompact_closedBall _ _)
  refine (integrableOn_iff_integrable_of_support_subset ?_).1 h1
  intro z hz
  have huz : u z ≠ 0 := fun h0 => hz (by simp [h0])
  exact closedBall_subset_closedBall (by linarith) (hR (subset_tsupport _ huz))

theorem continuous_mul_of_tsupport_subset {V : Set ℂ} {f g : ℂ → ℂ} (hV : IsOpen V)
    (hf : ContinuousOn f V) (hg : Continuous g) (hgV : tsupport g ⊆ V) :
    Continuous fun z => f z * g z := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  by_cases hz : z ∈ V
  · exact (hf.continuousAt (hV.mem_nhds hz)).mul hg.continuousAt
  · have hz' : z ∉ tsupport g := fun h' => hz (hgV h')
    have h0 : g =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.1 hz'
    have : (fun w => f w * g w) =ᶠ[𝓝 z] fun _ => 0 := by
      filter_upwards [h0] with w hw
      simp [hw]
    exact (continuousAt_congr this).2 continuousAt_const

theorem integrable_mul_of_tsupport_subset {V : Set ℂ} {f g : ℂ → ℂ} (hV : IsOpen V)
    (hf : ContinuousOn f V) (hg : Continuous g) (hgs : HasCompactSupport g)
    (hgV : tsupport g ⊆ V) : Integrable fun z => f z * g z :=
  (continuous_mul_of_tsupport_subset hV hf hg hgV).integrable_of_hasCompactSupport hgs.mul_left

noncomputable def Freg (F c : ℂ → ℂ) (z : ℂ) : ℂ :=
  limUnder (𝓝[≠] z) fun w => F w - c z / (w - z)

theorem Freg_eq {F c : ℂ → ℂ} {a : ℂ} {g : ℂ → ℂ} (hg : ContinuousAt g a)
    (hev : ∀ᶠ z in 𝓝[≠] a, F z = c a / (z - a) + g z) : Freg F c a = g a := by
  have ht : Tendsto (fun w => F w - c a / (w - a)) (𝓝[≠] a) (𝓝 (g a)) := by
    refine ((hg.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [hev] with w hw
    rw [hw]
    ring
  exact ht.limUnder_eq

section

variable {U : Set ℂ} {F c : ℂ → ℂ} (hU : IsOpen U)
  (hloc : ∀ a ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ ∀ᶠ z in 𝓝[≠] a, F z = c a / (z - a) + g z)
include hU hloc

theorem local_ball {a : ℂ} (ha : a ∈ U) : ∃ g : ℂ → ℂ, ∃ r > 0, ball a r ⊆ U ∧
    (∀ z ∈ ball a r, AnalyticAt ℂ g z) ∧ ∀ z ∈ ball a r, z ≠ a → F z = c a / (z - a) + g z := by
  obtain ⟨g, hg, hev⟩ := hloc a ha
  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hg.eventually_analyticAt
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₂, hε₂, hball₂⟩ := hev
  obtain ⟨ε₃, hε₃, hball₃⟩ := Metric.mem_nhds_iff.1 (hU.mem_nhds ha)
  have h1 : min ε₁ (min ε₂ ε₃) ≤ ε₁ := min_le_left _ _
  have h2 : min ε₁ (min ε₂ ε₃) ≤ ε₂ := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : min ε₁ (min ε₂ ε₃) ≤ ε₃ := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨g, min ε₁ (min ε₂ ε₃), by positivity, (ball_subset_ball h3).trans hball₃,
    fun z hz => hball₁ (ball_subset_ball h1 hz), fun z hz hza => ?_⟩
  exact hball₂ (mem_ball.1 (ball_subset_ball h2 hz)) hza

omit hU in

theorem c_eq_zero_near {a : ℂ} {g : ℂ → ℂ} {r : ℝ} (hsub : ball a r ⊆ U)
    (hg : ∀ z ∈ ball a r, AnalyticAt ℂ g z)
    (hF : ∀ z ∈ ball a r, z ≠ a → F z = c a / (z - a) + g z) {z : ℂ} (hz : z ∈ ball a r)
    (hza : z ≠ a) : c z = 0 := by
  obtain ⟨gz, hgz, hevz⟩ := hloc z (hsub hz)
  have hnhds : ∀ᶠ w in 𝓝 z, w ∈ ball a r ∧ w ≠ a :=
    (isOpen_ball.inter isOpen_ne).mem_nhds ⟨hz, hza⟩
  have hΦ : ContinuousAt (fun w => c a / (w - a) + g w - gz w) z := by
    have h1 : ContinuousAt (fun w => c a / (w - a)) z :=
      continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_ne_zero.2 hza)
    exact (h1.add (hg z hz).continuousAt).sub hgz.continuousAt
  have hev : (fun w => (c a / (w - a) + g w - gz w) * (w - z)) =ᶠ[𝓝[≠] z] fun _ => c z := by
    filter_upwards [hevz, mem_nhdsWithin_of_mem_nhds hnhds, self_mem_nhdsWithin]
      with w hw1 hw2 hw3
    have hwz : w - z ≠ 0 := sub_ne_zero.2 hw3
    have : c z / (w - z) = c a / (w - a) + g w - gz w := by
      rw [← hF w hw2.1 hw2.2, hw1]
      ring
    exact ((div_eq_iff hwz).1 this).symm
  have ht : Tendsto (fun w => (c a / (w - a) + g w - gz w) * (w - z)) (𝓝[≠] z) (𝓝 0) := by
    have h2 : Tendsto (fun w : ℂ => w - z) (𝓝 z) (𝓝 0) := by
      have := ((continuous_id.sub continuous_const).tendsto z : Tendsto (fun w : ℂ => w - z) _ _)
      simp at this
      exact this
    have := (hΦ.tendsto.mul h2).mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))
    simpa using this
  exact tendsto_const_nhds_iff.1 (ht.congr' hev)

theorem clean {a : ℂ} (ha : a ∈ U) : ∃ g : ℂ → ℂ, ∃ r > 0, ball a r ⊆ U ∧
    (∀ z ∈ ball a r, AnalyticAt ℂ g z) ∧
    (∀ z ∈ ball a r, Freg F c z = c a / (z - a) + g z) ∧
    ∀ z ∈ ball a r, z ≠ a → c z = 0 ∧ F z = Freg F c z := by
  obtain ⟨g, r, hr, hsub, hg, hF⟩ := local_ball hU hloc ha
  have hc0 : ∀ z ∈ ball a r, z ≠ a → c z = 0 := fun z hz hza =>
    c_eq_zero_near hloc hsub hg hF hz hza
  have hFF : ∀ z ∈ ball a r, z ≠ a → F z = Freg F c z := by
    intro z hz hza
    obtain ⟨gz, hgz, hevz⟩ := hloc z (hsub hz)
    rw [Freg_eq hgz.continuousAt hevz]
    have hnhds : ∀ᶠ w in 𝓝 z, w ∈ ball a r ∧ w ≠ a :=
      (isOpen_ball.inter isOpen_ne).mem_nhds ⟨hz, hza⟩
    have hΦc : ContinuousAt (fun w => c a / (w - a) + g w) z :=
      (continuousAt_const.div (continuousAt_id.sub continuousAt_const)
        (sub_ne_zero.2 hza)).add (hg z hz).continuousAt
    have h1 : Tendsto (fun w => c a / (w - a) + g w) (𝓝[≠] z) (𝓝 (gz z)) := by
      refine ((hgz.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hevz, mem_nhdsWithin_of_mem_nhds hnhds] with w hw1 hw2
      rw [← hF w hw2.1 hw2.2, hw1, hc0 z hz hza, zero_div, zero_add]
    have h2 : Tendsto (fun w => c a / (w - a) + g w) (𝓝[≠] z) (𝓝 (c a / (z - a) + g z)) :=
      hΦc.tendsto.mono_left nhdsWithin_le_nhds
    rw [hF z hz hza]
    exact tendsto_nhds_unique h2 h1
  refine ⟨g, r, hr, hsub, hg, fun z hz => ?_, fun z hz hza => ⟨hc0 z hz hza, hFF z hz hza⟩⟩
  by_cases hza : z = a
  · rw [hza, sub_self, div_zero, zero_add]
    refine Freg_eq (hg a (mem_ball_self hr)).continuousAt ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr), self_mem_nhdsWithin]
      with w hw hwa
    exact hF w hw hwa
  · rw [← hFF z hz hza, hF z hz hza]

theorem finite_exceptional {K : Set ℂ} (hK : IsCompact K) (hKU : K ⊆ U) :
    {z ∈ K | c z ≠ 0 ∨ F z ≠ Freg F c z}.Finite := by
  choose g r hr hsub hg hFreg hexc using fun (x : ℂ) (hx : x ∈ K) => clean hU hloc (hKU hx)
  obtain ⟨t, ht⟩ := hK.elim_nhds_subcover' (fun x hx => ball x (r x hx))
    fun x hx => ball_mem_nhds x (hr x hx)
  refine (t.finite_toSet.image (fun x : K => (x : ℂ))).subset ?_
  rintro z ⟨hzK, hz⟩
  obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (ht hzK)
  refine ⟨x, hxt, ?_⟩
  by_contra hne
  have := hexc x x.2 z hzx (fun h' => hne h'.symm)
  rcases hz with hz | hz
  · exact hz this.1
  · exact hz this.2

end

theorem main (U : Set ℂ) (hU : IsOpen U) (F c : ℂ → ℂ)
    (hloc : ∀ a ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝[≠] a, F z = c a / (z - a) + g z)
    (h : ℂ → ℂ) (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (hU' : tsupport h ⊆ U) :
    ∫ z, F z * D h z = -π * ∑ᶠ a, c a * h a := by
  have hK : IsCompact (tsupport h) := hsupp
  have hfin := finite_exceptional hU hloc hK hU'

  obtain ⟨T, hmemT⟩ : ∃ T : Finset ℂ, ∀ p, p ∈ T ↔ p ∈ tsupport h ∧ c p ≠ 0 := by
    have hfinT : {z ∈ tsupport h | c z ≠ 0}.Finite :=
      hfin.subset fun z hz => ⟨hz.1, Or.inl hz.2⟩
    exact ⟨hfinT.toFinset, fun p => by simp [Set.Finite.mem_toFinset]⟩

  obtain ⟨R, hR⟩ : ∃ R : ℂ → ℂ, ∀ z, R z = ∑ p ∈ T, c p / (z - p) := ⟨_, fun z => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, ∀ z, G z = Freg F c z - R z := ⟨_, fun z => rfl⟩

  obtain ⟨V, hV⟩ : ∃ V : Set ℂ, ∀ z, z ∈ V ↔ z ∈ U ∧ (c z ≠ 0 → z ∈ tsupport h) :=
    ⟨{z | z ∈ U ∧ (c z ≠ 0 → z ∈ tsupport h)}, fun z => Iff.rfl⟩
  have hKV : tsupport h ⊆ V := fun z hz => (hV z).2 ⟨hU' hz, fun _ => hz⟩
  have hVo : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro x hxV
    obtain ⟨hxU, hx⟩ := (hV x).1 hxV
    obtain ⟨g, r, hr, hsub, hg, hFreg, hexc⟩ := clean hU hloc hxU
    refine mem_of_superset (ball_mem_nhds x hr) fun z hz => (hV z).2 ⟨hsub hz, fun hcz => ?_⟩
    by_cases hzx : z = x
    · rw [hzx]
      exact hx (hzx ▸ hcz)
    · exact absurd (hexc z hz hzx).1 hcz
  have hGd : DifferentiableOn ℂ G V := by
    intro x hxV
    obtain ⟨hxU, hx⟩ := (hV x).1 hxV
    obtain ⟨g, r, hr, hsub, hg, hFreg, hexc⟩ := clean hU hloc hxU
    have hGev : G =ᶠ[𝓝 x] fun w => c x / (w - x) + g w - R w := by
      filter_upwards [ball_mem_nhds x hr] with w hw
      rw [hG w, hFreg w hw]
    have hRd : ∀ s : Finset ℂ, x ∉ s →
        DifferentiableAt ℂ (fun w => ∑ p ∈ s, c p / (w - p)) x := by
      intro s hxs
      refine DifferentiableAt.fun_sum fun p hp => ?_
      have hxp : x - p ≠ 0 := sub_ne_zero.2 fun h' => hxs (h' ▸ hp)
      exact (differentiableAt_const _).div (differentiableAt_id.sub_const p) hxp
    have hΦ : DifferentiableAt ℂ (fun w => c x / (w - x) + g w - R w) x := by
      by_cases hxT : x ∈ T
      · have hfun : (fun w => c x / (w - x) + g w - R w)
            = fun w => g w - ∑ p ∈ T.erase x, c p / (w - p) := by
          funext w
          rw [hR w, ← Finset.add_sum_erase T (fun p => c p / (w - p)) hxT]
          ring
        rw [hfun]
        exact (hg x (mem_ball_self hr)).differentiableAt.sub (hRd _ (Finset.notMem_erase x T))
      · have hcx : c x = 0 := by
          by_contra hcx
          exact hxT ((hmemT x).2 ⟨hx hcx, hcx⟩)
        have hfun : (fun w => c x / (w - x) + g w - R w)
            = fun w => g w - ∑ p ∈ T, c p / (w - p) := by
          funext w
          rw [hR w, hcx, zero_div, zero_add]
        rw [hfun]
        exact (hg x (mem_ball_self hr)).differentiableAt.sub (hRd _ hxT)
    exact (hΦ.congr_of_eventuallyEq hGev).differentiableWithinAt

  have hDh_cont : Continuous (D h) := D_continuous hh
  have hDh_supp : HasCompactSupport (D h) := D_hasCompactSupport hsupp
  have hIG : Integrable fun z => G z * D h z :=
    integrable_mul_of_tsupport_subset hVo hGd.continuousOn hDh_cont hDh_supp
      ((tsupport_D_subset h).trans hKV)
  have hIp : ∀ p, Integrable fun z => c p * ((z - p)⁻¹ * D h z) := fun p =>
    (integrable_inv_sub_mul p hDh_cont hDh_supp).const_mul _
  have hIR : Integrable fun z => ∑ p ∈ T, c p * ((z - p)⁻¹ * D h z) :=
    integrable_finsetSum _ fun p _ => hIp p

  have hae : (fun z => F z * D h z)
      =ᵐ[volume] fun z => G z * D h z + ∑ p ∈ T, c p * ((z - p)⁻¹ * D h z) := by
    filter_upwards [hfin.countable.ae_notMem volume] with z hz
    by_cases hzK : z ∈ tsupport h
    · have hFz : F z = Freg F c z := by
        by_contra hne
        exact hz ⟨hzK, Or.inr hne⟩
      have hsum : ∑ p ∈ T, c p / (z - p) * D h z = ∑ p ∈ T, c p * ((z - p)⁻¹ * D h z) :=
        Finset.sum_congr rfl fun p _ => by ring
      rw [hFz, hG z, hR z, sub_mul, Finset.sum_mul, hsum]
      ring
    · have h0 : D h z = 0 := D_eq_zero_of_notMem_tsupport hzK
      simp [h0]

  have hHG : ∫ z, G z * D h z = 0 :=
    integral_mul_dbar_eq_zero_of_differentiableOn V hVo G hGd h hh hsupp hKV
  have hHp : ∀ p, ∫ z, (z - p)⁻¹ * D h z = -π * h p := fun p =>
    integral_inv_sub_mul_dbar_eq_neg_pi_mul p h hh hsupp

  have hfs : ∑ᶠ a, c a * h a = ∑ p ∈ T, c p * h p := by
    apply finsum_eq_sum_of_support_subset
    intro a ha
    rw [Function.mem_support, mul_ne_zero_iff] at ha
    rw [Finset.mem_coe, hmemT]
    exact ⟨subset_tsupport _ ha.2, ha.1⟩
  rw [integral_congr_ae hae, integral_add hIG hIR, integral_finsetSum _ (fun p _ => hIp p), hHG,
    zero_add, hfs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, hHp p]
  ring

end CauchyPompeiuResidue

open Complex MeasureTheory in
open scoped Real Topology in
theorem integral_mul_dbar_eq_neg_pi_mul_finsum_residue
    (U : Set ℂ) (hU : IsOpen U) (F c : ℂ → ℂ)
    (hloc : ∀ a ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝[≠] a, F z = c a / (z - a) + g z)
    (h : ℂ → ℂ) (hh : ContDiff ℝ 1 h) (hsupp : HasCompactSupport h) (hU' : tsupport h ⊆ U) :
    ∫ z, F z * ((fderiv ℝ h z 1 + I * fderiv ℝ h z I) / 2) = -π * ∑ᶠ a, c a * h a :=
  CauchyPompeiuResidue.main U hU F c hloc h hh hsupp hU'


open MeasureTheory Filter Metric Set
open scoped Topology

namespace SimplePolesLocInt

theorem integrableOn_const_div (c : ℂ) (r : ℝ) :
    IntegrableOn (fun x : ℂ => c / x) (ball 0 r) := by
  have hd : 1 ≤ Module.finrank ℝ ℂ := by rw [Complex.finrank_real_complex]; norm_num
  refine integrableOn_ball_of_norm_le_rpow (μ := volume) hd (C := ‖c‖) (α := 1) ?_ ?_ ?_
  · rw [Complex.finrank_real_complex]; norm_num
  · refine Eventually.of_forall fun x => le_of_eq ?_
    rw [norm_div, Real.rpow_neg_one, div_eq_mul_inv]
  · exact (measurable_const.div measurable_id).aestronglyMeasurable

theorem integrableOn_const_div_sub (c a : ℂ) (r : ℝ) :
    IntegrableOn (fun z : ℂ => c / (z - a)) (ball a r) := by
  have hT := (measurePreserving_add_right (volume : Measure ℂ) a).integrableOn_comp_preimage
    (measurableEmbedding_addRight a) (f := fun z : ℂ => c / (z - a)) (s := ball a r)
  rw [← hT]
  have hpre : (fun x : ℂ => x + a) ⁻¹' ball a r = ball 0 r := by
    ext x
    simp only [mem_preimage, mem_ball_iff_norm, add_sub_cancel_right, sub_zero]
  rw [hpre]
  simp only [Function.comp_def, add_sub_cancel_right]
  exact integrableOn_const_div c r

theorem main
    (U : Set ℂ) (_hU : IsOpen U) (F c : ℂ → ℂ)
    (hloc : ∀ a ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝[≠] a, F z = c a / (z - a) + g z) :
    LocallyIntegrableOn F U := by
  intro a ha
  obtain ⟨g, hg, hev⟩ := hloc a ha

  obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.mem_nhds_iff.1 hg.eventually_analyticAt

  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε₂, hε₂, hball₂⟩ := hev
  set r : ℝ := min ε₁ ε₂ / 2 with hr
  have hr0 : 0 < r := by positivity
  have hr₁ : r < ε₁ := by
    have := min_le_left ε₁ ε₂; rw [hr]; linarith
  have hr₂ : r < ε₂ := by
    have := min_le_right ε₁ ε₂; rw [hr]; linarith
  refine ⟨ball a r, mem_nhdsWithin_of_mem_nhds (ball_mem_nhds a hr0), ?_⟩

  have hgc : ContinuousOn g (closedBall a r) := fun z hz =>
    (hball₁ (mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hz) hr₁)) :
      AnalyticAt ℂ g z).continuousAt.continuousWithinAt
  have hgi : IntegrableOn g (ball a r) :=
    (hgc.integrableOn_compact (isCompact_closedBall a r)).mono_set ball_subset_closedBall
  have hmodel : IntegrableOn (fun z => c a / (z - a) + g z) (ball a r) :=
    (integrableOn_const_div_sub (c a) a r).add hgi

  refine hmodel.congr_fun_ae ?_
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_ball]
  filter_upwards [(Set.finite_singleton a).countable.ae_notMem volume] with z hza hz
  rw [mem_singleton_iff] at hza
  exact (hball₂ (mem_ball.1 (ball_subset_ball hr₂.le hz)) hza).symm

end SimplePolesLocInt

open Complex MeasureTheory in
open scoped Topology in
theorem locallyIntegrableOn_of_simplePoles
    (U : Set ℂ) (hU : IsOpen U) (F c : ℂ → ℂ)
    (hloc : ∀ a ∈ U, ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧
      ∀ᶠ z in 𝓝[≠] a, F z = c a / (z - a) + g z) :
    LocallyIntegrableOn F U :=
  SimplePolesLocInt.main U hU F c hloc

end IntervalsTuran.OriginalProof.Section2.AbelCompactResidues
