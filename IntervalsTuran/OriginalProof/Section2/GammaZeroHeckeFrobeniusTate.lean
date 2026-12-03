/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckeReductionTorsion
public import IntervalsTuran.OriginalProof.Section2.GammaZeroTorsionReductionTate
public import IntervalsTuran.OriginalProof.Section2.LPSReductionPlace

/-! # The actual Frobenius–Hecke quadratic identity on the original Tate module

The original Gamma-zero curve has proved good reduction. Injectivity on
prime-to-p torsion lifts the genuine reduced push-pull identity to the
arithmetic Frobenius action on the original JH Tate module.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000
noncomputable section
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped MatrixGroups
namespace ModularCurve.HeckeReduction
local notation "Qb" => AlgebraicClosure ℚ
local instance quadraticQExpAlgebra (K : Type*) [Field K]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
    Algebra K (qExpFunctionFieldC K Γ) :=
  SubalgebraClass.toAlgebra (qExpFunctionFieldC K Γ)
local instance quadraticBaseChangeAlgebra (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra Qb (laurentBaseChange Qb F₀) :=
  (laurentBaseChange Qb F₀).toSubalgebra.algebra

/-- The pointwise original-carrier relation F² − TₚF + p = 0. -/
theorem gammaZero_tate_quadratic
    (A : ValuationSubring Qb) (M : ℕ) [NeZero M]
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M)
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ p)
    (r : ℕ) [Fact r.Prime] (hpr : p ≠ r) (x : TateModule r (JH M ⊤)) :
    TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤)) (JH.arithmeticGaloisRep M ⊤ σ)
        (TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤)) (JH.arithmeticGaloisRep M ⊤ σ) x) -
      TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤))
        (HeckeCorrespondence.pic0Hecke Qb M ⊤ p)
        (TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤)) (JH.arithmeticGaloisRep M ⊤ σ) x) +
      p • x = 0 := by
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  have hr : (r : IsLocalRing.ResidueField A) ≠ 0 :=
    LPS.auxiliary_prime_ne_zero_in_residue p r hpr A hA
  have h : ReductionInputsQExpModL A (CohCarrier.GammaH M ⊤) := by
    simpa only [CohCarrier.GammaH_top] using
      GammaZeroGoodReduction.reductionInputs A M p hp hpM h4M
  have hΓinj : ∀ (Γ : Subgroup SL(2, ℤ)), Γ = CongruenceSubgroup.Gamma0 M →
      ∀ hh : ReductionInputsQExpModL A Γ,
        Function.Injective (TateTorusComparison.tateMap r (reductionQExpModL A Γ hh)) := by
    intro Γ hΓ hh
    subst Γ
    exact GammaZeroGoodReduction.reduction_tateMap_injective A M p hp hpM h4M hh r hr
  apply hΓinj (CohCarrier.GammaH M ⊤) (by rw [CohCarrier.GammaH_top]) h
  exact (reduction_tateMap_quadratic A M p hpM hA h σ hσ r x).trans
    (map_zero (TateTorusComparison.tateMap r
      (reductionQExpModL A (CohCarrier.GammaH M ⊤) h))).symm

/-- The same equality in the original p-adic endomorphism ring. -/
theorem gammaZero_tate_quadratic_end
    (A : ValuationSubring Qb) (M : ℕ) [NeZero M]
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M)
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ p)
    (r : ℕ) [Fact r.Prime] (hpr : p ≠ r) :
    let F := TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤)) (JH.arithmeticGaloisRep M ⊤ σ)
    let T := TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤))
      (HeckeCorrespondence.pic0Hecke Qb M ⊤ p)
    F * F - T * F + (p : ℤ_[r]) • (1 : Module.End ℤ_[r] (TateModule r (JH M ⊤))) = 0 := by
  dsimp only
  apply LinearMap.ext
  intro x
  set_option backward.isDefEq.respectTransparency false in
    simpa only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, LinearMap.zero_apply, Nat.cast_smul_eq_nsmul] using
        gammaZero_tate_quadratic A M p hA hp hpM h4M σ hσ r hpr x

end ModularCurve.HeckeReduction

#print axioms ModularCurve.HeckeReduction.gammaZero_tate_quadratic
#print axioms ModularCurve.HeckeReduction.gammaZero_tate_quadratic_end
