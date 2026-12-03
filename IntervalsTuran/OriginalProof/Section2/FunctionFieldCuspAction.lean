/-
Copyright 2026 Anthropic, PBC. See the accompanying upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The q-rotation lemmas are selected from the fixed upstream cusp-place source.
The compatibility with the existing fieldActionHom and meromorphic order is an
integration authored for this project. Complete attribution and changes:
external-audit/adapter-v0.16/function-field-cusp-action/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspOrder

/-!
# The actual T action preserves the cusp order

Inverse translation acts on the q-coordinate by a nonzero linear rotation.
Its derivative is nonzero, so meromorphic order is preserved. The proof uses
the actual field action, with no supplied compatibility or order hypothesis.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspAction

open UpperHalfPlane Filter Topology Function
open scoped MatrixGroups Manifold Real
open LevelNFunctionRing LevelNFunctionField FunctionFieldMeromorphicRealization
open FunctionFieldCuspOrder LevelNFunctionAction
open scoped LevelNFunctionField LevelNFunctionAction

variable {h : ℝ} {G : ℍ → ℂ}

theorem T_inv_smul_eq_vadd (τ : ℍ) : ModularGroup.T⁻¹ • τ = (-1 : ℝ) +ᵥ τ := by
  have := modular_T_zpow_smul τ (-1)
  rw [zpow_neg_one] at this
  rw [this]
  norm_num

theorem coe_T_inv_smul (τ : ℍ) : ((ModularGroup.T⁻¹ • τ : ℍ) : ℂ) = (τ : ℂ) - 1 := by
  rw [T_inv_smul_eq_vadd, coe_vadd]
  push_cast
  ring

def zetaInv (h : ℝ) : ℂ := Complex.exp (-(2 * π * Complex.I / h))

theorem zetaInv_ne_zero (h : ℝ) : zetaInv h ≠ 0 := Complex.exp_ne_zero _

theorem qParam_sub_one (h : ℝ) (z : ℂ) :
    Periodic.qParam h (z - 1) = zetaInv h * Periodic.qParam h z := by
  simp only [Periodic.qParam, zetaInv, ← Complex.exp_add]
  congr 1
  ring

theorem cuspFunction_comp_T_inv_eventuallyEq_nhdsNE (hh : 0 < h) (hper : Periodic (G ∘ ofComplex) h) :
    cuspFunction h (fun τ : ℍ => G (ModularGroup.T⁻¹ • τ)) =ᶠ[𝓝[≠] 0]
      (fun q => cuspFunction h G (zetaInv h * q)) := by
  have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 one_pos
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hball] with q hq hq1
  have hq0 : q ≠ 0 := hq
  rw [Metric.mem_ball, dist_zero_right] at hq1
  rw [cuspFunction, Periodic.cuspFunction_eq_of_nonzero _ _ hq0]
  set z := Periodic.invQParam h q with hz
  have hzim : 0 < z.im := Periodic.im_invQParam_pos_of_norm_lt_one hh hq1 hq0
  simp only [Function.comp_apply, ofComplex_apply_of_im_pos hzim]
  have hpt : ModularGroup.T⁻¹ • (⟨z, hzim⟩ : ℍ) = ofComplex (z - 1) := by
    have hzim' : 0 < (z - 1).im := by simpa using hzim
    rw [ofComplex_apply_of_im_pos hzim']
    ext1
    rw [coe_T_inv_smul]
  rw [hpt]
  have := eq_cuspFunction (f := G) (ofComplex (z - 1)) hh.ne' hper
  rw [← Function.comp_apply (f := G) (g := ofComplex), show ((ofComplex (z - 1) : ℍ) : ℂ) = z - 1 by
    rw [ofComplex_apply_of_im_pos (by simpa using hzim : 0 < (z - 1).im)]] at this
  rw [Function.comp_apply] at this
  rw [← this, qParam_sub_one, hz, Periodic.qParam_right_inv hh.ne' hq0]

variable (N : ℕ) [NeZero N]

theorem cfδ_one (P : ℍ → ℂ) : cfδ N 1 P = cf N P := by
  have h : precomp (1 : SL(2, ℤ)) P = P := by
    funext τ
    simp only [precomp_apply, one_smul]
  rw [cfδ, h]

theorem cf_ringAction_T_eventuallyEq (a : ring N) :
    cf N ((ModularGroup.T • a : ring N) : ℍ → ℂ) =ᶠ[𝓝[≠] (0 : ℂ)]
      fun q => cf N (a : ℍ → ℂ) (zetaInv N * q) :=
  cuspFunction_comp_T_inv_eventuallyEq_nhdsNE (hN N) (periodic_of_mem N a.property)

theorem realq_fieldActionHom_T (x : FunctionField N) :
    realq N 1 (fieldActionHom N ModularGroup.T x) =ᶠ[𝓝[≠] (0 : ℂ)]
      realq N 1 x ∘ (fun q => zetaInv N * q) := by
  have hden : ((ModularGroup.T • den N x : ring N) : ℍ → ℂ) ≠ 0 :=
    precomp_ne_zero ModularGroup.T⁻¹ (den_ne_zero N x)
  have hrep :
      algebraMap (ring N) (FunctionField N) (ModularGroup.T • num N x) /
        algebraMap (ring N) (FunctionField N) (ModularGroup.T • den N x) =
          fieldActionHom N ModularGroup.T x := by
    rw [← fieldActionHom_algebraMap, ← fieldActionHom_algebraMap, ← map_div₀,
      num_div_den]
  filter_upwards [realq_eventuallyEq N 1 hden hrep,
    cf_ringAction_T_eventuallyEq N (num N x),
    cf_ringAction_T_eventuallyEq N (den N x)] with q hrepq hn hd
  rw [hrepq, cfδ_one, cfδ_one, hn, hd]
  simp only [comp_apply, realq, cfδ_one]

theorem ν_fieldActionHom_T (x : FunctionField N) :
    FunctionFieldCuspOrder.ν N 1 (fieldActionHom N ModularGroup.T x) =
      FunctionFieldCuspOrder.ν N 1 x := by
  rw [FunctionFieldCuspOrder.ν, meromorphicOrderAt_congr (realq_fieldActionHom_T N x),
    meromorphicOrderAt_comp_of_deriv_ne_zero (analyticAt_const.mul analyticAt_id) (by
      rw [show (fun q : ℂ => zetaInv N * q) = fun q => q * zetaInv N from
        funext fun q => mul_comm _ _, deriv_mul_const_field, deriv_id'', one_mul]
      exact zetaInv_ne_zero N), mul_zero]
  rfl

end IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspAction
