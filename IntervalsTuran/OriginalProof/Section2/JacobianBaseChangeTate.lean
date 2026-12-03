/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.JacobianTorsionDescent
public import IntervalsTuran.OriginalProof.Section2.TateTorusComparison

/-! # Tate equivalence for the actual constant extension of the original Jacobian

The proved injection and complete finite-order coverage give an equivalence on
compatible torsion sequences. This target is the Picard group of the same
q-expansion function field after extending constants to C. It is not an analytic
period quotient, and no geometric Hecke compatibility is asserted here.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ModularCurve.JacobianBaseChange
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)

/-- The original Jacobian and its actual complex constant extension have the
same Tate module, using the already constructed map on divisor classes. -/
def toComplexPic0_tateEquiv (r : ℕ) [Fact r.Prime] :
    TateModule r (JH M H) ≃ₗ[ℤ_[r]]
      TateModule r (Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H))) :=
  TateTorusComparison.tateEquivOfInjective (toComplexPic0 M H)
    (toComplexPic0_injective M H) (toComplexPic0_mem_range_of_isOfFinAddOrder M H)

/-- The linear equivalence is the functorial map induced by constant extension. -/
theorem toComplexPic0_tateEquiv_toLinearMap (r : ℕ) [Fact r.Prime] :
    (toComplexPic0_tateEquiv M H r).toLinearMap =
      TateTorusComparison.tateMap r (toComplexPic0 M H) := rfl

/-- The normalization is the original conorm map on every torsion coordinate. -/
theorem toComplexPic0_tateEquiv_apply (r : ℕ) [Fact r.Prime]
    (x : TateModule r (JH M H)) (n : ℕ) :
    ((toComplexPic0_tateEquiv M H r x :
      TateModule r (Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H)))) :
        ℕ → Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H))) n =
      toComplexPic0 M H ((x : ℕ → JH M H) n) := rfl

/-- The inverse supplies the unique compatible arithmetic preimage at every level. -/
theorem toComplexPic0_tateEquiv_symm_apply (r : ℕ) [Fact r.Prime]
    (y : TateModule r (Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H)))) (n : ℕ) :
    toComplexPic0 M H
      ((((toComplexPic0_tateEquiv M H r).symm y : TateModule r (JH M H)) :
        ℕ → JH M H) n) =
      (y : ℕ → Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H))) n := by
  have h := (toComplexPic0_tateEquiv M H r).apply_symm_apply y
  exact congrArg
    (fun z : TateModule r (Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H))) =>
      (z : ℕ → Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H))) n) h

end ModularCurve.JacobianBaseChange
