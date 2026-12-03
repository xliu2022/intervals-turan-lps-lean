/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionResidualPicard
public import IntervalsTuran.OriginalProof.Section2.TateTorusComparison

/-! # Frobenius push-pull on the actual Picard and Tate groups

The genuine Frobenius place map is a permutation, every fibre is a singleton,
and its ramification index is p. Over algebraically closed constants its
residue degree is one. Thus both orders of native push-pull equal multiplication
by p, first on divisors and then on the original Picard and Tate groups.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups Pointwise
open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve

variable (K : Type*) [Field K] [IsAlgClosed K] (Γ : Subgroup SL(2, ℤ))
variable (p : ℕ) [Fact p.Prime] [CharP K p]

local notation "σ" => QExpWeilTorsion.coeffSemilinearAut K Γ (frobeniusEquiv K p)

section Divisors

variable [IsCurveOver K (qExpFunctionFieldC K Γ)]

theorem qExpFrobeniusDivPushforwardModL_single_eq_smul
    (v : Place K (qExpFunctionFieldC K Γ)) (n : ℤ) :
    qExpFrobeniusDivPushforwardModL K Γ p (Finsupp.single v n) =
      Finsupp.single (σ • v) n := by
  rw [qExpFrobeniusDivPushforwardModL_single,
    QExpWeilTorsion.qExpFrobeniusPlaceModL_eq_smul,
    QExpWeilTorsion.inertiaDegAlong_qExpFrobeniusModL, Nat.cast_one, mul_one]

theorem qExpFrobeniusDivPullbackModL_single_eq_inv_smul
    (v : Place K (qExpFunctionFieldC K Γ)) (n : ℤ) :
    qExpFrobeniusDivPullbackModL K Γ p (Finsupp.single v n) =
      Finsupp.single (σ⁻¹ • v) (n * p) := by
  classical
  rw [qExpFrobeniusDivPullbackModL, Divisor.pullbackAlong_single,
    QExpWeilTorsion.fiberAlong_qExpFrobeniusModL, Finset.sum_singleton,
    QExpWeilTorsion.ramificationIndexAlong_qExpFrobeniusModL]

theorem qExpFrobeniusDivPullback_pushforward
    (D : Divisor K (qExpFunctionFieldC K Γ)) :
    qExpFrobeniusDivPullbackModL K Γ p (qExpFrobeniusDivPushforwardModL K Γ p D) =
      p • D := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add v n D _ _ ih =>
    rw [map_add, map_add, ih, smul_add]
    congr 1
    rw [qExpFrobeniusDivPushforwardModL_single_eq_smul,
      qExpFrobeniusDivPullbackModL_single_eq_inv_smul, inv_smul_smul]
    simp [Finsupp.smul_single, nsmul_eq_mul, mul_comm]

theorem qExpFrobeniusDivPushforward_pullback
    (D : Divisor K (qExpFunctionFieldC K Γ)) :
    qExpFrobeniusDivPushforwardModL K Γ p (qExpFrobeniusDivPullbackModL K Γ p D) =
      p • D := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add v n D _ _ ih =>
    rw [map_add, map_add, ih, smul_add]
    congr 1
    rw [qExpFrobeniusDivPullbackModL_single_eq_inv_smul,
      qExpFrobeniusDivPushforwardModL_single_eq_smul, smul_inv_smul]
    simp [Finsupp.smul_single, nsmul_eq_mul, mul_comm]

end Divisors

variable (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
  FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
    (qExpFunctionFieldC K Γ))

/-- The actual Frobenius pullback after pushforward is multiplication by p. -/
theorem qExpFrobeniusPullback_pushforward_of_transcendental
    (x : Pic0 K (qExpFunctionFieldC K Γ)) :
    qExpFrobeniusPullbackOfTranscendental K Γ p hfg
        (qExpFrobeniusPushforwardOfTranscendental K Γ p hfg x) = p • x := by
  letI : IsCurveOver K (qExpFunctionFieldC K Γ) :=
    QExpWeilTorsion.qExpFunctionField_isCurveOver K Γ hfg
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [qExpFrobeniusPushforwardOfTranscendental_mk,
    qExpFrobeniusPullbackOfTranscendental_mk]
  change Pic0.mkHom _ = p • Pic0.mkHom D
  rw [← map_nsmul]
  congr 1
  apply Subtype.ext
  exact qExpFrobeniusDivPullback_pushforward K Γ p D

/-- The reverse order of the same genuine Frobenius maps also gives p. -/
theorem qExpFrobeniusPushforward_pullback_of_transcendental
    (x : Pic0 K (qExpFunctionFieldC K Γ)) :
    qExpFrobeniusPushforwardOfTranscendental K Γ p hfg
        (qExpFrobeniusPullbackOfTranscendental K Γ p hfg x) = p • x := by
  letI : IsCurveOver K (qExpFunctionFieldC K Γ) :=
    QExpWeilTorsion.qExpFunctionField_isCurveOver K Γ hfg
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  rw [qExpFrobeniusPullbackOfTranscendental_mk,
    qExpFrobeniusPushforwardOfTranscendental_mk]
  change Pic0.mkHom _ = p • Pic0.mkHom D
  rw [← map_nsmul]
  congr 1
  apply Subtype.ext
  exact qExpFrobeniusDivPushforward_pullback K Γ p D

end ModularCurve

namespace ModularCurve.ResidualCurve

variable (A : ValuationSubring (AlgebraicClosure ℚ))
variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
variable (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)

theorem gammaH_frobeniusPullback_pushforward (x : JHC M H (IsLocalRing.ResidueField A)) :
    gammaH_frobeniusPullback A M H p hA (gammaH_frobeniusPushforward A M H p hA x) =
      p • x := by
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  exact qExpFrobeniusPullback_pushforward_of_transcendental
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H) p
    (gammaH_finite_transcendental A M H) x

theorem gammaH_frobeniusPushforward_pullback (x : JHC M H (IsLocalRing.ResidueField A)) :
    gammaH_frobeniusPushforward A M H p hA (gammaH_frobeniusPullback A M H p hA x) =
      p • x := by
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  exact qExpFrobeniusPushforward_pullback_of_transcendental
    (IsLocalRing.ResidueField A) (CohCarrier.GammaH M H) p
    (gammaH_finite_transcendental A M H) x

theorem gammaH_frobeniusPullback_pushforward_tate (r : ℕ) [Fact r.Prime]
    (x : TateModule r (JHC M H (IsLocalRing.ResidueField A))) :
    TateTorusComparison.tateMap r (gammaH_frobeniusPullback A M H p hA)
        (TateTorusComparison.tateMap r (gammaH_frobeniusPushforward A M H p hA) x) =
      p • x := by
  refine Subtype.ext (funext fun n => ?_)
  exact gammaH_frobeniusPullback_pushforward A M H p hA ((x : ℕ → _) n)

theorem gammaH_frobeniusPushforward_pullback_tate (r : ℕ) [Fact r.Prime]
    (x : TateModule r (JHC M H (IsLocalRing.ResidueField A))) :
    TateTorusComparison.tateMap r (gammaH_frobeniusPushforward A M H p hA)
        (TateTorusComparison.tateMap r (gammaH_frobeniusPullback A M H p hA) x) =
      p • x := by
  refine Subtype.ext (funext fun n => ?_)
  exact gammaH_frobeniusPushforward_pullback A M H p hA ((x : ℕ → _) n)

end ModularCurve.ResidualCurve
