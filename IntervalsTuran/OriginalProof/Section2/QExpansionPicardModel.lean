/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionBaseChange

/-! # Identification of the two actual complex q-expansion Picard groups -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace ModularCurve.JacobianBaseChange
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

/-- Transport actual divisor class groups along equality of their underlying
intermediate fields. -/
def pic0Congr {K L : Type*} [Field K] [Field L] [Algebra K L]
    {F G : IntermediateField K L} (h : F = G) : Pic0 K F ≃+ Pic0 K G := by
  cases h
  exact AddEquiv.refl _

/-- The complex constant extension and the original complex q-expansion
model have canonically identified Picard groups. -/
def complexPic0EquivJHC (M : ℕ) (H : Subgroup (ZMod M)ˣ) :
    Pic0 ℂ (laurentBaseChange ℂ (xHFunctionField M H)) ≃+ JHC M H ℂ :=
  pic0Congr (laurentBaseChange_xHFunctionField ℂ M H)

end ModularCurve.JacobianBaseChange
