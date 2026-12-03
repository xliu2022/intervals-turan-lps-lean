/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PureTateSpecialization
public import IntervalsTuran.OriginalProof.Section2.QExpansionJacobianTorsionCardinality
public import IntervalsTuran.OriginalProof.Section2.QExpansionArithmeticTateUnits
public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusWeilPolynomial
public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusReductionTorsion
public import IntervalsTuran.OriginalProof.Section2.GammaZeroTorsionReduction
public import IntervalsTuran.OriginalProof.Section2.LPSReductionPlace

/-! # All arithmetic inputs to purity, with the geometric kernel formula isolated

Every comparison, reduction injection, point count, Tate basis and Frobenius
unit in this theorem is proved for the original modular carriers. Its sole
geometric input is the rational kernel formula supplied by the Picard scheme
construction. The theorem deliberately names that remaining input.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000
noncomputable section

open Polynomial
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open scoped MatrixGroups

namespace ModularCurve.ResidualCurve

local notation "Qb" => AlgebraicClosure ℚ
local instance pureTateBaseChangeAlgebra (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra Qb (laurentBaseChange Qb F₀) :=
  (laurentBaseChange Qb F₀).toSubalgebra.algebra

theorem gammaZero_exists_pure_tate_annihilator_of_geometric_kernel_counts
    (A : ValuationSubring Qb) (M : ℕ) [NeZero M]
    (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M)
    (hgeometry : ∃ Q : ℚ[X], Q.Monic ∧ Even Q.natDegree ∧
      ∀ G : ℤ[X], G.Monic → ((G.coeff 0 : ℤ) : IsLocalRing.ResidueField A) ≠ 0 →
        Finite (aeval (R := ℤ)
          (gammaH_frobeniusPushforward A M ⊤ p hA).toIntLinearMap G).toAddMonoidHom.ker ∧
        (Nat.card (aeval (R := ℤ)
          (gammaH_frobeniusPushforward A M ⊤ p hA).toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
          (G.map (Int.castRingHom ℚ)).resultant Q)
    (σ : Qb ≃ₐ[ℚ] Qb) (hσ : A.IsFrobeniusAt σ p)
    (r : ℕ) [Fact r.Prime] (hpr : p ≠ r) :
    ∃ P : ℤ[X], P.Monic ∧
      (∀ z : ℂ, (P.map (Int.castRingHom ℂ)).IsRoot z → ‖z‖ = Real.sqrt (p : ℝ)) ∧
      aeval (TateModule.rep r (JH M ⊤) (AddMonoid.End (JH M ⊤))
        (JH.arithmeticGaloisRep M ⊤ σ)) (P.map (Int.castRingHom ℤ_[r])) = 0 := by
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  have hr : (r : IsLocalRing.ResidueField A) ≠ 0 :=
    LPS.auxiliary_prime_ne_zero_in_residue p r hpr A hA
  have h : ReductionInputsQExpModL A (CohCarrier.GammaH M ⊤) := by
    simpa only [CohCarrier.GammaH_top] using
      GammaZeroGoodReduction.reductionInputs A M p hp hpM h4M
  let f := reductionQExpModL A (CohCarrier.GammaH M ⊤) h
  let α := JH.arithmeticGaloisRep M ⊤ σ
  let β := gammaH_frobeniusPushforward A M ⊤ p hA
  have hΓinj : ∀ (Γ : Subgroup SL(2, ℤ)), Γ = CongruenceSubgroup.Gamma0 M →
      ∀ hh : ReductionInputsQExpModL A Γ, ∀ n : ℕ,
        Set.InjOn (reductionQExpModL A Γ hh) {x | r ^ n • x = 0} := by
    intro Γ hΓ hh n
    subst Γ
    exact GammaZeroGoodReduction.reduction_injOn_torsion A M p hp hpM h4M hh
      (r ^ n) (by simpa only [Nat.cast_pow] using pow_ne_zero n hr)
  have hf : ∀ n : ℕ, Set.InjOn f {x : JH M ⊤ | r ^ n • x = 0} :=
    hΓinj (CohCarrier.GammaH M ⊤) (by rw [CohCarrier.GammaH_top]) h
  have hcomm : ∀ n : ℕ, ∀ x : JH M ⊤, r ^ n • x = 0 → f (α x) = β (f x) := by
    intro n x hx
    exact QExpFrobReduction.gammaH_reduction_smul_eq_frobenius_of_torsion
      A M ⊤ p hA h σ hσ x (r ^ n) (pow_ne_zero _ (Fact.out : r.Prime).ne_zero) hx
  obtain ⟨P, hP, hdeg, -, -, hpure, -, hcycles⟩ :=
    top_exists_pure_frobenius_fixedPointPolynomial A M p hA
  have hPeven : Even P.natDegree := by rw [hdeg]; exact even_two_mul _
  have hc : 1 < Real.sqrt (p : ℝ) :=
    Real.lt_sqrt_of_sq_lt (by simpa using (show (1 : ℝ) < p by exact_mod_cast (Fact.out : p.Prime).one_lt))
  obtain ⟨Q, hQ, hQeven, hgeom⟩ := hgeometry
  refine ⟨P, hP, fun z hz => hpure z ((mem_roots (hP.map _).ne_zero).mpr hz), ?_⟩
  exact PureTateSpecialization.aeval_eq_zero_of_geometric_kernel_counts
    (IsLocalRing.ResidueField A) r hr f α β hf hcomm
    (Module.finrank ℤ (periodLatticeOf (CohCarrier.GammaH M ⊤)))
    (AnalyticOrbitPicard.actualJHTateBasis M r)
    (AnalyticOrbitPicard.actualJH_natCard_torsionBy M r)
    (JH.isUnit_arithmeticTate M ⊤ r σ)
    Q P hQ hP hQeven hPeven (Real.sqrt (p : ℝ)) hc hpure hgeom
    (fun n hn => (hcycles n hn).2.2.1)

end ModularCurve.ResidualCurve

#print axioms ModularCurve.ResidualCurve.gammaZero_exists_pure_tate_annihilator_of_geometric_kernel_counts
