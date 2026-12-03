/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckeReductionPrincipal
public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusReductionTate

/-! # Actual Hecke reduction on original Picard torsion and Tate modules

The integral principal-divisor calculation extends to every torsion class,
because the target divisor group is torsion-free. Consequently the actual
Tate reduction intertwines Hecke with the sum of geometric Frobenius and
its native pullback. No divisibility premise is imposed on residual Picard.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000
noncomputable section
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace ModularCurve.HeckeReduction
local notation "Qb" => AlgebraicClosure ℚ
local instance torsionQExpAlgebra (K : Type*) [Field K]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
    Algebra K (qExpFunctionFieldC K Γ) :=
  SubalgebraClass.toAlgebra (qExpFunctionFieldC K Γ)

local instance torsionBaseChangeAlgebra (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra Qb (laurentBaseChange Qb F₀) :=
  (laurentBaseChange Qb F₀).toSubalgebra.algebra

theorem reduction_hecke_of_torsion
    (A : ValuationSubring Qb) (M : ℕ) [NeZero M]
    (p : ℕ) [Fact p.Prime] (hpM : ¬ p ∣ M) (hA : A.LiesOverPrime p)
    (h : ReductionInputsQExpModL A (CohCarrier.GammaH M ⊤)) (x : JH M ⊤) (n : ℕ) (hn : n ≠ 0)
    (hx : n • x = 0) :
    reductionQExpModL A (CohCarrier.GammaH M ⊤) h
        (HeckeCorrespondence.pic0Hecke Qb M ⊤ p x) =
      ResidualCurve.gammaH_frobeniusPushforward A M ⊤ p hA
        (reductionQExpModL A (CohCarrier.GammaH M ⊤) h x) +
      ResidualCurve.gammaH_frobeniusPullback A M ⊤ p hA
        (reductionQExpModL A (CohCarrier.GammaH M ⊤) h x) := by
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  letI : IsCurveOver (IsLocalRing.ResidueField A)
      (qExpFunctionFieldC (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤)) :=
    ResidualCurve.gammaH_isCurveOver A M ⊤
  let r := placeReductionQExpModL h
  have hr := isPlaceReductionQExpModL_placeReductionQExpModL h
  let hfg := ResidualCurve.gammaH_finite_transcendental A M ⊤
  have hfin := QExpWeilTorsion.finiteAlong_qExpFrobeniusModL
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p hfg
  have hN := QExpWeilTorsion.normFormulaAlong_qExpFrobeniusModL
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p hfg
  have hrank := QExpWeilTorsion.finrankAlong_qExpFrobeniusModL
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p hfg
  let mr : Divisor Qb (xHFunctionFieldBar M ⊤) →+
      Divisor (IsLocalRing.ResidueField A) (xHFunctionFieldC (IsLocalRing.ResidueField A) M ⊤) :=
    Finsupp.mapDomain.addMonoidHom r
  let Φ := mr.comp (HeckeCorrespondence.divisorHecke Qb M ⊤ p)
  let Ψ := (qExpFrobeniusDivPushforwardModL (IsLocalRing.ResidueField A)
      (CohCarrier.GammaH M ⊤) p).comp mr +
    (qExpFrobeniusDivPullbackModL (IsLocalRing.ResidueField A)
      (CohCarrier.GammaH M ⊤) p).comp mr
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  have heq := Divisor.hom_eq_of_agree_on_principal_generators_of_torsion
    (laurentIntegralPrincipalDivisors A (IsLocalRing.residue A) (xHFunctionField M ⊤)
      (xHFunctionFieldC (IsLocalRing.ResidueField A) M ⊤))
    h.choose_spec.2 Φ Ψ
    (fun E hE => agree_on_generator hpM hr hfin hN hrank hE) D n hn hx
  set_option backward.isDefEq.respectTransparency false in
    rw [HeckeCorrespondence.pic0Hecke_mk, reductionQExpModL_mk, reductionQExpModL_mk]
  change Pic0.mk _ = qExpFrobeniusPushforwardOfTranscendental
      (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p hfg (Pic0.mk _) +
    qExpFrobeniusPullbackOfTranscendental
      (IsLocalRing.ResidueField A) (CohCarrier.GammaH M ⊤) p hfg (Pic0.mk _)
  set_option backward.isDefEq.respectTransparency false in
    rw [qExpFrobeniusPushforwardOfTranscendental_mk,
      qExpFrobeniusPullbackOfTranscendental_mk, ← Pic0.mk_add]
  apply congrArg Pic0.mk
  apply Subtype.ext
  exact heq

theorem reduction_tateMap_hecke
    (A : ValuationSubring Qb) (M : ℕ) [NeZero M]
    (p : ℕ) [Fact p.Prime] (hpM : ¬ p ∣ M) (hA : A.LiesOverPrime p)
    (h : ReductionInputsQExpModL A (CohCarrier.GammaH M ⊤)) (r : ℕ) [Fact r.Prime] (x : TateModule r (JH M ⊤)) :
    TateTorusComparison.tateMap r (reductionQExpModL A (CohCarrier.GammaH M ⊤) h)
        (TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke Qb M ⊤ p) x) =
      TateTorusComparison.tateMap r (ResidualCurve.gammaH_frobeniusPushforward A M ⊤ p hA)
        (TateTorusComparison.tateMap r (reductionQExpModL A (CohCarrier.GammaH M ⊤) h) x) +
      TateTorusComparison.tateMap r (ResidualCurve.gammaH_frobeniusPullback A M ⊤ p hA)
        (TateTorusComparison.tateMap r (reductionQExpModL A (CohCarrier.GammaH M ⊤) h) x) := by
  apply Subtype.ext
  funext n
  change reductionQExpModL A (CohCarrier.GammaH M ⊤) h
    (HeckeCorrespondence.pic0Hecke Qb M ⊤ p ((x : ℕ → JH M ⊤) n)) = _
  apply reduction_hecke_of_torsion A M p hpM hA h ((x : ℕ → JH M ⊤) n)
    (r ^ n) (pow_ne_zero _ (Fact.out : r.Prime).ne_zero)
  rw [← Nat.cast_smul_eq_nsmul ℤ]
  exact TateModule.torsion x n


/-- The Frobenius–Hecke quadratic expression vanishes after the actual Tate
reduction. Prime-to-p injectivity then lifts this equality upstairs. -/
theorem reduction_tateMap_quadratic
    (A : ValuationSubring Qb) (M : ℕ) [NeZero M]
    (p : ℕ) [Fact p.Prime] (hpM : ¬ p ∣ M) (hA : A.LiesOverPrime p)
    (h : ReductionInputsQExpModL A (CohCarrier.GammaH M ⊤))
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ p)
    (r : ℕ) [Fact r.Prime] (x : TateModule r (JH M ⊤)) :
    TateTorusComparison.tateMap r (reductionQExpModL A (CohCarrier.GammaH M ⊤) h)
      (TateTorusComparison.tateMap r (JH.arithmeticGaloisRep M ⊤ σ)
          (TateTorusComparison.tateMap r (JH.arithmeticGaloisRep M ⊤ σ) x) -
        TateTorusComparison.tateMap r (HeckeCorrespondence.pic0Hecke Qb M ⊤ p)
          (TateTorusComparison.tateMap r (JH.arithmeticGaloisRep M ⊤ σ) x) + p • x) = 0 := by
  set_option backward.isDefEq.respectTransparency false in
    simp only [map_add, map_sub, map_nsmul,
      QExpFrobReduction.gammaH_reduction_tateMap_arithmeticGalois A M ⊤ p hA h σ hσ r,
      reduction_tateMap_hecke A M p hpM hA h r,
      ResidualCurve.gammaH_frobeniusPullback_pushforward_tate]
  let ρ : TateModule r (JH M ⊤) →ₗ[ℤ_[r]]
      TateModule r (JHC M ⊤ (IsLocalRing.ResidueField A)) :=
    TateTorusComparison.tateMap r (reductionQExpModL A (CohCarrier.GammaH M ⊤) h)
  let ψ : Module.End ℤ_[r] (TateModule r (JHC M ⊤ (IsLocalRing.ResidueField A))) :=
    TateTorusComparison.tateMap r (ResidualCurve.gammaH_frobeniusPushforward A M ⊤ p hA)
  change ψ (ψ (ρ x)) - (ψ (ψ (ρ x)) + p • ρ x) + p • ρ x = 0
  abel

end ModularCurve.HeckeReduction

#print axioms ModularCurve.HeckeReduction.reduction_hecke_of_torsion
#print axioms ModularCurve.HeckeReduction.reduction_tateMap_hecke

#print axioms ModularCurve.HeckeReduction.reduction_tateMap_quadratic
