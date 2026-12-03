module

/-
Copyright (c) 2026 QudeLeap.
Released under Apache 2.0 license as described in LICENSE in this directory.

Derived from QudeLeap/Lean-QECert, commit c0ff74952c65b48e2ba5430fc4dfa4459d120440:
QEC/Coding/ExpanderCodes/LPSThetaCuspidalRemainder.lean
https://github.com/QudeLeap/Lean-QECert/blob/c0ff74952c65b48e2ba5430fc4dfa4459d120440/QEC/Coding/ExpanderCodes/LPSThetaCuspidalRemainder.lean

Modified for IntervalsTuran on 2026-11-26. See import-manifest.json for the
exact source hashes and changes. The original mathematical namespace is retained.
-/

public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSThetaCuspFactorization
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSThetaModularForm

set_option autoImplicit false

@[expose] public section

/-!
# The actual theta Eisenstein split and cuspidal coefficient

This faithful source slice constructs the genuine weight-two Mathlib CuspForm
and proves its exact Fourier coefficients through
`coeff_qExpansion_lpsThetaCuspidalRemainder_even_power`.
The later QECert graph/cardinality/centered-trace section and its otherwise
unused LPSModularTraceBridge import are omitted. No arithmetic coefficient
growth or Ramanujan bound is asserted or supplied as a hypothesis.
-/

namespace QEC.Coding.TannerLiftedProduct
open Complex Filter Topology
open scoped MatrixGroups UpperHalfPlane ModularForm

/-- The actual theta slash converges to the correction constant at every positive column. -/
lemma lpsStandardTheta_cusp_correction_tendsto_pos (q : ℕ) [Fact q.Prime]
    (hq4 : q%4=1) (γ : SL(2,ℤ)) (hc : 0<γ 1 0) :
    Tendsto ((fun z : ℍ => lpsStandardTheta q z) ∣[(2:ℤ)] γ)
      UpperHalfPlane.atImInfty
      (𝓝 (-lpsThetaEisensteinNormalization q *
        (lpsThetaEisensteinTwoCuspFactor γ+lpsChi4EisensteinCuspConstant γ)*
        (lpsThetaEisensteinPrimeCuspFactor q γ+lpsQuadraticEisensteinCuspConstant q γ))) := by
  have h := tendsto_lpsStandardTheta_slash_pos_c q (Fact.out : q.Prime).pos γ hc
  have hN : 0<(γ 1 0).toNat := by omega
  have hC : γ 1 0=((γ 1 0).toNat:ℤ) := (Int.toNat_of_nonneg hc.le).symm
  have he := lpsThetaCuspGaussProduct_normalized q (γ 1 0).toNat hq4 hN γ hC
  have h' : Tendsto ((fun z : ℍ => lpsStandardTheta q z) ∣[(2:ℤ)] γ)
      UpperHalfPlane.atImInfty
      (𝓝 (-(32*(q:ℂ)^3*((γ 1 0).toNat:ℂ)^2)⁻¹*
        lpsThetaCuspGaussProduct q (γ 0 0) (γ 1 0).toNat)) := by
    simpa only [lpsThetaCuspGaussProduct,mul_assoc] using h
  rw [he] at h'
  exact h'

/-- Every weight-two function has the same slash under matrix negation. -/
lemma lpsWeightTwo_slash_neg_matrix (f : ℍ→ℂ) (γ : SL(2,ℤ)) :
    (f ∣[(2:ℤ)] (-γ))=(f ∣[(2:ℤ)] γ) := by
  funext z
  rw [ModularForm.SL_slash_apply,ModularForm.SL_slash_apply,ModularGroup.SL_neg_smul]
  simp only [ModularGroup.denom_apply]
  have hd : ((-γ) 1 0 : ℂ)*z+((-γ) 1 1 : ℂ) = -((γ 1 0 : ℂ)*z+(γ 1 1 : ℂ)) := by
    simp
    ring
  rw [hd]
  simp only [zpow_neg,zpow_ofNat,neg_sq]

/-- A zero lower-left column lies in every Gamma0 and fixes the actual modular form. -/
lemma lpsWeightTwoModularForm_slash_zero_c (N : ℕ)
    (f : ModularForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2)
    (γ : SL(2,ℤ)) (hc : γ 1 0=0) : ((f:ℍ→ℂ) ∣[(2:ℤ)] γ)=(f:ℍ→ℂ) := by
  have hγ : γ∈CongruenceSubgroup.Gamma0 N := by
    rw [CongruenceSubgroup.Gamma0_mem,hc]
    simp
  have hg : Matrix.SpecialLinearGroup.mapGL ℝ γ∈
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) := ⟨γ,hγ,rfl⟩
  simpa [Matrix.SpecialLinearGroup.mapGL,←ModularForm.SL_slash,
    ModularForm.toSlashInvariantForm_coe] using
    SlashInvariantFormClass.slash_action_eq
      (Γ := (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ))) (k := (2:ℤ))
      f (Matrix.SpecialLinearGroup.mapGL ℝ γ) hg

/-- The genuine remainder vanishes along the full imaginary-part filter for every integer cusp matrix. -/
lemma lpsThetaCuspidalRemainder_slash_tendsto_zero (q : ℕ) [Fact q.Prime]
    (hq4 : q%4=1) (γ : SL(2,ℤ)) :
    Tendsto (((fun z : ℍ => lpsStandardTheta q z)-
      (lpsThetaEisensteinCorrection q (by intro h;subst q;norm_num at hq4):ℍ→ℂ)) ∣[(2:ℤ)] γ)
      UpperHalfPlane.atImInfty (𝓝 0) := by
  have hq2 : q≠2 := by intro h;subst q;norm_num at hq4
  rw [sub_eq_add_neg,SlashAction.add_slash,SlashAction.neg_slash]
  change Tendsto (fun z : ℍ =>
    ((fun w : ℍ => lpsStandardTheta q w) ∣[(2:ℤ)] γ) z-
    ((lpsThetaEisensteinCorrection q hq2:ℍ→ℂ) ∣[(2:ℤ)] γ) z)
    UpperHalfPlane.atImInfty (𝓝 0)
  rcases lt_trichotomy (γ 1 0) 0 with hn | hz | hp
  · have hpos : 0<(-γ) 1 0 := by simpa using neg_pos.mpr hn
    have h := (lpsStandardTheta_cusp_correction_tendsto_pos q hq4 (-γ) hpos).sub
      (lpsThetaEisensteinCorrection_cusp_tendsto q hq4 (-γ))
    simpa only [sub_self,lpsWeightTwo_slash_neg_matrix] using h
  · rw [lpsStandardTheta_slash_zero_c q γ hz,
      lpsWeightTwoModularForm_slash_zero_c _ _ γ hz]
    simpa only [sub_self] using (tendsto_lpsStandardTheta_im_infty q (Fact.out : q.Prime).pos).sub
      (lpsThetaEisensteinCorrection_tendsto_one q hq2)
  · have h := (lpsStandardTheta_cusp_correction_tendsto_pos q hq4 γ hp).sub
      (lpsThetaEisensteinCorrection_cusp_tendsto q hq4 γ)
    simpa only [sub_self] using h

/-- Raise the actual theta modular form to the identical correction level. -/
noncomputable def lpsStandardThetaCommonLevel (q : ℕ) (hq : 0<q) :
    ModularForm (CongruenceSubgroup.Gamma0 ((4*q)^2) : Subgroup (GL (Fin 2) ℝ)) 2 :=
  lpsModularForm_raiseLevel (16*q^2) ((4*q)^2)
    (by
      have he : (4*q)^2=16*q^2 := by ring
      rw [he]) (lpsStandardThetaModularForm q hq)

/-- The common-level theta retains the exact original analytic function. -/
@[simp] lemma lpsStandardThetaCommonLevel_apply (q : ℕ) (hq : 0<q) (z : ℍ) :
    lpsStandardThetaCommonLevel q hq z=lpsStandardTheta q z := rfl

/-- The actual common-level theta minus the actual complete Eisenstein correction. -/
noncomputable def lpsThetaCuspidalRemainderModularForm (q : ℕ) [Fact q.Prime] (hq2 : q≠2) :
    ModularForm (CongruenceSubgroup.Gamma0 ((4*q)^2) : Subgroup (GL (Fin 2) ℝ)) 2 :=
  lpsStandardThetaCommonLevel q (Fact.out : q.Prime).pos-lpsThetaEisensteinCorrection q hq2

/-- The modular remainder is the pointwise difference of the two genuine functions. -/
@[simp] lemma lpsThetaCuspidalRemainderModularForm_apply (q : ℕ) [Fact q.Prime]
    (hq2 : q≠2) (z : ℍ) : lpsThetaCuspidalRemainderModularForm q hq2 z=
      lpsStandardTheta q z-lpsThetaEisensteinCorrection q hq2 z := rfl

/-- Construct the actual Mathlib CuspForm using proved vanishing at every rational cusp. -/
noncomputable def lpsThetaCuspidalRemainder (q : ℕ) [Fact q.Prime] (hq4 : q%4=1) :
    CuspForm (CongruenceSubgroup.Gamma0 ((4*q)^2) : Subgroup (GL (Fin 2) ℝ)) 2 where
  toSlashInvariantForm := (lpsThetaCuspidalRemainderModularForm q
    (by intro h;subst q;norm_num at hq4)).toSlashInvariantForm
  holo' := (lpsThetaCuspidalRemainderModularForm q
    (by intro h;subst q;norm_num at hq4)).holo'
  zero_at_cusps' := by
    intro c hc
    have hcSL : IsCusp c 𝒮ℒ := hc.mono
      (Subgroup.map_le_range (Matrix.SpecialLinearGroup.mapGL ℝ) _)
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hcSL]
    intro γ _
    have hq2 : q≠2 := by intro h;subst q;norm_num at hq4
    change Tendsto ((lpsThetaCuspidalRemainderModularForm q hq2:ℍ→ℂ) ∣[(2:ℤ)] γ)
      UpperHalfPlane.atImInfty (𝓝 0)
    have he : (lpsThetaCuspidalRemainderModularForm q hq2:ℍ→ℂ)=
        (fun z : ℍ => lpsStandardTheta q z)-(lpsThetaEisensteinCorrection q hq2:ℍ→ℂ) := rfl
    rw [he]
    exact lpsThetaCuspidalRemainder_slash_tendsto_zero q hq4 γ

/-- The bundled CuspForm retains the actual theta minus correction function. -/
@[simp] lemma lpsThetaCuspidalRemainder_apply (q : ℕ) [Fact q.Prime] (hq4 : q%4=1) (z : ℍ) :
    lpsThetaCuspidalRemainder q hq4 z=lpsStandardTheta q z-
      lpsThetaEisensteinCorrection q (by intro h;subst q;norm_num at hq4) z := rfl

/-- Every genuine cuspidal coefficient is the representation count minus the full correction coefficient. -/
lemma coeff_qExpansion_lpsThetaCuspidalRemainder (q : ℕ) [Fact q.Prime]
    (hq4 : q%4=1) (n : ℕ) :
    PowerSeries.coeff n (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4))=
      ((PowerSeries.coeff n (lpsTraceThetaSeries q):ℕ):ℂ)-lpsThetaEisensteinCorrectionCoefficient q n := by
  have hq2 : q≠2 := by intro h;subst q;norm_num at hq4
  have hp : (1:ℝ)∈(CongruenceSubgroup.Gamma0 ((4*q)^2) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  change PowerSeries.coeff n (UpperHalfPlane.qExpansion 1
    ((lpsStandardThetaCommonLevel q (Fact.out : q.Prime).pos:ℍ→ℂ)-
      (lpsThetaEisensteinCorrection q hq2:ℍ→ℂ)))=_
  rw [ModularForm.qExpansion_sub (by norm_num : (0:ℝ)<1) hp
    (lpsStandardThetaCommonLevel q (Fact.out : q.Prime).pos) (lpsThetaEisensteinCorrection q hq2),map_sub,
    coeff_qExpansion_lpsThetaEisensteinCorrection]
  congr 1
  exact coeff_qExpansion_lpsStandardTheta q (Fact.out : q.Prime).pos n

/-- The genuine CuspForm has zero constant coefficient. -/
lemma coeff_qExpansion_lpsThetaCuspidalRemainder_zero (q : ℕ) [Fact q.Prime] (hq4 : q%4=1) :
    PowerSeries.coeff 0 (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4))=0 := by
  have hp : (1:ℝ)∈(CongruenceSubgroup.Gamma0 ((4*q)^2) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by simp
  exact CuspFormClass.qExpansion_coeff_zero (lpsThetaCuspidalRemainder q hq4) (by norm_num) hp

/-- The actual even-power coefficient subtracts exactly twice the divisor sum divided by PSL cardinality. -/
lemma coeff_qExpansion_lpsThetaCuspidalRemainder_even_power (p q : ℕ) [Fact q.Prime]
    (hq4 : q%4=1) (hp : Odd p) (hpq : ¬q∣p) (n : ℕ) :
    PowerSeries.coeff (p^(2*n)) (UpperHalfPlane.qExpansion 1 (lpsThetaCuspidalRemainder q hq4))=
      ((PowerSeries.coeff (p^(2*n)) (lpsTraceThetaSeries q):ℕ):ℂ)-
        4*(ArithmeticFunction.sigma 1 (p^(2*n)):ℂ)/((q:ℂ)*((q:ℂ)^2-1)) := by
  rw [coeff_qExpansion_lpsThetaCuspidalRemainder]
  have h := coeff_qExpansion_lpsThetaEisensteinCorrection_even_power p q
    (by intro h;subst q;norm_num at hq4) hp hpq n
  rw [coeff_qExpansion_lpsThetaEisensteinCorrection] at h
  rw [h]

end QEC.Coding.TannerLiftedProduct
