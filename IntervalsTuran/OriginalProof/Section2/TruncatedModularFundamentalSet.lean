/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularFundamentalSet

/-! # Compact truncations of the actual coset fundamental set -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open UpperHalfPlane ModularGroup
open scoped MatrixGroups Pointwise

namespace FLT.Gamma0FundamentalSet

theorem exists_smul_mem_gammaFundamentalSet (Γ : Subgroup SL(2, ℤ)) (z : ℍ) :
    ∃ γ ∈ Γ, γ • z ∈ gammaFundamentalSet Γ := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul Γ g
  refine ⟨(h : SL(2, ℤ))⁻¹, inv_mem h.2, ?_⟩
  rw [mem_gammaFundamentalSet_iff]
  refine ⟨(g : SL(2, ℤ) ⧸ Γ), ?_⟩
  rw [hh, mul_smul, smul_inv_smul]
  exact hg

def truncatedGammaFundamentalSet (Γ : Subgroup SL(2, ℤ)) (y : ℝ) : Set ℍ :=
  ⋃ q : SL(2, ℤ) ⧸ Γ, (Quotient.out q)⁻¹ • truncatedFundamentalDomain y

theorem isCompact_truncatedGammaFundamentalSet (Γ : Subgroup SL(2, ℤ))
    [Finite (SL(2, ℤ) ⧸ Γ)] (y : ℝ) : IsCompact (truncatedGammaFundamentalSet Γ y) :=
  isCompact_iUnion fun q =>
    (isCompact_truncatedFundamentalDomain y).image
      (show Continuous (fun z : ℍ => ((Quotient.out q)⁻¹ : SL(2, ℤ)) • z) from
        (show Continuous (fun z : ℍ => (((Quotient.out q)⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) • z) from
          continuous_const_smul _))

end FLT.Gamma0FundamentalSet
