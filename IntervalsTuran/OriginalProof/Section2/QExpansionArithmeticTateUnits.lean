/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionArithmeticGalois
public import IntervalsTuran.OriginalProof.Section2.HeckeTorsionDescent

/-! # Invertibility of the original arithmetic Tate action

The action of an actual arithmetic Galois automorphism is a unit in the
endomorphism ring of the original JH Tate module. In particular, a factor
X in an annihilating polynomial can be cancelled without any geometric
rank or genus comparison.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section
open IntervalsTuran.OriginalProof.Section2
namespace ModularCurve.JH

theorem isUnit_arithmeticTate (M : ℕ) (H : Subgroup (ZMod M)ˣ)
    (r : ℕ) [Fact r.Prime]
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    IsUnit (TateModule.rep r (JH M H) (AddMonoid.End (JH M H))
      (arithmeticGaloisRep M H σ)) := by
  change IsUnit (TateModule.rep r (JH M H) (AddMonoid.End (JH M H))
    (DistribSMul.toAddMonoidHom (JH M H) σ))
  rw [← HeckeTorsionDescent.tate_rep_eq_rep_toAddMonoidHom]
  let R := TateModule.rep r (JH M H)
    (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
  refine ⟨⟨R σ, R σ⁻¹, ?_, ?_⟩, rfl⟩
  · rw [← map_mul, mul_inv_cancel, map_one]
  · rw [← map_mul, inv_mul_cancel, map_one]

end ModularCurve.JH

#print axioms ModularCurve.JH.isUnit_arithmeticTate
