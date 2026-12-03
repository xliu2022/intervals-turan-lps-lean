/-
Complete proof adapted from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. Exact source bytes and
Git blob identity are retained in verification/resume-work/arithmetic/upstream.
-/

module

public import IntervalsTuran.OriginalProof.Vendor.TianyiHecke.HeckeOperator
public import IntervalsTuran.OriginalProof.Section2.ModularJLaurentSeries
public import Mathlib.Analysis.Complex.UpperHalfPlane.Exp
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Tactic

@[expose] public section

namespace ModularCurve
end ModularCurve
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 200000
namespace IntervalsTuran.OriginalProof.Section2.HeckeMatrixLaurentSum.Source.ModularCurve
end IntervalsTuran.OriginalProof.Section2.HeckeMatrixLaurentSum.Source.ModularCurve
namespace IntervalsTuran.OriginalProof.Section2.HeckeMatrixLaurentSum.Source
open _root_.ModularCurve

set_option autoImplicit false

noncomputable section

open UpperHalfPlane Complex Filter Topology Function
open scoped MatrixGroups

local notation "𝕢" => Function.Periodic.qParam

namespace ModularCurve

namespace Realized

theorem hasSum_qParam_heckeMatrix_smul' (ℓ : ℕ) [NeZero ℓ] (b : ℕ) (A : LaurentSeries ℂ) (F : ℍ → ℂ)
    (hA : ∀ τ : ℍ, HasSum (fun m : ℤ => A.coeff m * 𝕢 1 (τ : ℂ) ^ m) (F τ)) (τ : ℍ) :
    HasSum (fun m : ℤ => (Complex.exp (2 * Real.pi * Complex.I * b * m / ℓ) * A.coeff m) * 𝕢 ℓ (τ : ℂ) ^ m)
      (F (ModularForm.heckeMatrix ℓ b • τ)) := by
  have hℓ : ℓ ≠ 0 := NeZero.ne ℓ
  have hℓ' : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ
  have e : 𝕢 1 ((ModularForm.heckeMatrix ℓ b • τ : ℍ) : ℂ)
      = Complex.exp (2 * Real.pi * Complex.I * b / ℓ) * 𝕢 ℓ (τ : ℂ) := by
    rw [ModularForm.coe_heckeMatrix_smul hℓ, Periodic.qParam, Periodic.qParam, ← Complex.exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have e2 : ∀ m : ℤ, Complex.exp (2 * Real.pi * Complex.I * b / ℓ) ^ m
      = Complex.exp (2 * Real.pi * Complex.I * b * m / ℓ) := by
    intro m
    rw [← Complex.exp_int_mul]
    congr 1
    ring
  have hfg : (fun m : ℤ => (Complex.exp (2 * Real.pi * Complex.I * b * m / ℓ) * A.coeff m) * 𝕢 ℓ (τ : ℂ) ^ m)
      = fun m : ℤ => A.coeff m * 𝕢 1 ((ModularForm.heckeMatrix ℓ b • τ : ℍ) : ℂ) ^ m := by
    funext m
    rw [e, mul_zpow, e2]
    ring
  rw [hfg]
  exact hA _

end Realized

end ModularCurve

end

theorem sourceTheorem (ℓ : ℕ) [NeZero ℓ] (b : ℕ) (A : LaurentSeries ℂ) (F : UpperHalfPlane → ℂ) (hA : ∀ τ : UpperHalfPlane, HasSum (fun m : ℤ => A.coeff m * Function.Periodic.qParam 1 (τ : ℂ) ^ m) (F τ)) (τ : UpperHalfPlane) : HasSum (fun m : ℤ => (Complex.exp (2 * Real.pi * Complex.I * b * m / ℓ) * A.coeff m) * Function.Periodic.qParam ℓ (τ : ℂ) ^ m) (F (ModularForm.heckeMatrix ℓ b • τ)) :=
  ModularCurve.Realized.hasSum_qParam_heckeMatrix_smul' ℓ b A F hA τ

alias _root_.ModularCurve.hasSum_qParam_heckeMatrix_smul := sourceTheorem
#print axioms _root_.ModularCurve.hasSum_qParam_heckeMatrix_smul

