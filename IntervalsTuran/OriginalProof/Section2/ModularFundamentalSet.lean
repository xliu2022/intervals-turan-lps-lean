/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The domain definition agrees literally with the retained fixed upstream
Def_AutomorphicForm_Gamma0FundamentalSet. Its finite-volume proof uses the
already proved actual hyperbolic measure and modular-domain integral.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.QECertHeckeSpace.LPSCuspPeterssonPositive

@[expose] public section
set_option autoImplicit false
noncomputable section

open UpperHalfPlane MeasureTheory
open scoped MatrixGroups Modular Pointwise

namespace FLT.Gamma0FundamentalSet

def gammaFundamentalSet (Γ : Subgroup SL(2, ℤ)) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ Γ, (Quotient.out q)⁻¹ • ModularGroup.fd

theorem mem_gammaFundamentalSet_iff {Γ : Subgroup SL(2, ℤ)} {z : ℍ} :
    z ∈ gammaFundamentalSet Γ ↔
      ∃ q : SL(2, ℤ) ⧸ Γ, Quotient.out q • z ∈ ModularGroup.fd := by
  simp only [gammaFundamentalSet, Set.mem_iUnion, Set.mem_inv_smul_set_iff]

theorem volume_smul_sl2z (γ : SL(2, ℤ)) (s : Set ℍ) :
    volume (γ • s) = volume s := by
  have he : γ • s = (γ : GL (Fin 2) ℝ) • s := by
    change (fun z : ℍ => γ • z) '' s = (fun z : ℍ => (γ : GL (Fin 2) ℝ) • z) '' s
    rfl
  rw [he, measure_smul]

theorem volume_gammaFundamentalSet_lt_top (Γ : Subgroup SL(2, ℤ))
    [Finite (SL(2, ℤ) ⧸ Γ)] : volume (gammaFundamentalSet Γ) < ⊤ := by
  let : Fintype (SL(2, ℤ) ⧸ Γ) := Fintype.ofFinite _
  calc
    volume (gammaFundamentalSet Γ) ≤
        ∑ q : SL(2, ℤ) ⧸ Γ, volume ((Quotient.out q)⁻¹ • ModularGroup.fd) := by
      simpa only [gammaFundamentalSet, tsum_fintype] using
        (measure_iUnion_le (μ := (volume : Measure ℍ))
          (fun q : SL(2, ℤ) ⧸ Γ => (Quotient.out q)⁻¹ • ModularGroup.fd))
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun q _ => by
      rw [volume_smul_sl2z]
      exact QEC.Coding.TannerLiftedProduct.lpsPetersson_fundamentalDomain_volume_finite

end FLT.Gamma0FundamentalSet
