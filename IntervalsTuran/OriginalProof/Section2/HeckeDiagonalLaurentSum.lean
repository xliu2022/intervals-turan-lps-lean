/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/

module

public import IntervalsTuran.OriginalProof.Vendor.TianyiHecke.HeckeOperator
public import IntervalsTuran.OriginalProof.Section2.ModularPolynomialBasic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.Tactic

@[expose] public section

namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.HeckeDiagonalLaurentSum.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.HeckeDiagonalLaurentSum.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.HeckeDiagonalLaurentSum.Source
open _root_.ModularCurve

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Complex Filter Topology Function
open scoped MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

namespace ModularCurve
export _root_.ModularCurve (qExpand qExpand_coeff_mul qExpand_coeff_of_not_dvd)
open _root_.ModularCurve

namespace Realized

theorem hasSum_qParam_heckeDiagMatrix_smul' (ℓ : ℕ) [NeZero ℓ] (A : LaurentSeries ℂ) (F : ℍ → ℂ)
    (hA : ∀ τ : ℍ, HasSum (fun m : ℤ => A.coeff m * 𝕢 1 (τ : ℂ) ^ m) (F τ)) (τ : ℍ) :
    HasSum (fun m : ℤ => (ModularCurve.qExpand ℂ (ℓ * ℓ) A).coeff m * 𝕢 ℓ (τ : ℂ) ^ m)
      (F (ModularForm.heckeDiagMatrix ℓ • τ)) := by
  have hℓ : ℓ ≠ 0 := NeZero.ne ℓ
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have hN : ((ℓ * ℓ : ℕ) : ℤ) ≠ 0 := by exact_mod_cast (NeZero.ne (ℓ * ℓ))
  have e : 𝕢 1 ((ModularForm.heckeDiagMatrix ℓ • τ : ℍ) : ℂ) = 𝕢 ℓ (τ : ℂ) ^ ((ℓ * ℓ : ℕ) : ℤ) := by
    rw [ModularForm.coe_heckeDiagMatrix_smul hℓ, Periodic.qParam, Periodic.qParam, zpow_natCast,
      ← Complex.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have hinj : Function.Injective (fun m : ℤ => ((ℓ * ℓ : ℕ) : ℤ) * m) := mul_right_injective₀ hN
  rw [← hinj.hasSum_iff]
  · have hfg : (fun m : ℤ => (ModularCurve.qExpand ℂ (ℓ * ℓ) A).coeff m * 𝕢 ℓ (τ : ℂ) ^ m) ∘
        (fun m : ℤ => ((ℓ * ℓ : ℕ) : ℤ) * m)
        = fun m : ℤ => A.coeff m * 𝕢 1 ((ModularForm.heckeDiagMatrix ℓ • τ : ℍ) : ℂ) ^ m := by
      funext m
      simp only [Function.comp_apply]
      rw [ModularCurve.qExpand_coeff_mul, e, ← zpow_mul]
    rw [hfg]
    exact hA _
  · intro m hm
    rw [ModularCurve.qExpand_coeff_of_not_dvd (ℓ * ℓ) A (fun ⟨c, hc⟩ => hm ⟨c, hc.symm⟩), zero_mul]

end Realized

end ModularCurve

end

theorem sourceTheorem (ℓ : ℕ) [NeZero ℓ] (A : LaurentSeries ℂ) (F : UpperHalfPlane → ℂ) (hA : ∀ τ : UpperHalfPlane, HasSum (fun m : ℤ => A.coeff m * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (F τ)) (τ : UpperHalfPlane) : HasSum (fun m : ℤ => (ModularCurve.qExpand ℂ (ℓ * ℓ) A).coeff m * Function.Periodic.qParam ℓ (τ : ℂ) ^ m) (F (ModularForm.heckeDiagMatrix ℓ • τ)) :=
  ModularCurve.Realized.hasSum_qParam_heckeDiagMatrix_smul' ℓ A F hA τ

alias _root_.ModularCurve.hasSum_qParam_heckeDiagMatrix_smul := sourceTheorem
#print axioms _root_.ModularCurve.hasSum_qParam_heckeDiagMatrix_smul

