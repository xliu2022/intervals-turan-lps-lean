/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_reductionQExpModL_gammaH_smul_of_isFrobeniusAt.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionArithmeticGalois
public import IntervalsTuran.OriginalProof.Section2.DivisorTorsionAgreement
public import IntervalsTuran.OriginalProof.Section2.QExpansionReduction
public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusPushPull

/-! # Arithmetic Frobenius and actual Picard reduction on torsion

Coefficient reduction intertwines an arithmetic Frobenius lift and native
geometric pushforward on every original torsion class. Integral principal
generators prove the divisor identity; the torsion-free target divisor group
extends it to torsion classes without a Picard divisibility premise.
-/

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 3200000
noncomputable section
open scoped MatrixGroups Pointwise
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.QExpFrobReduction

section Generic

variable {L : Type*} [Field L] [Algebra ℚ L] {A : ValuationSubring L}
variable {k : Type*} [Field k] [IsAlgClosed k] {π : A →+* k}
variable {Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)}
variable (ℓ : ℕ) [Fact ℓ.Prime] [CharP k ℓ]

abbrev FL (L : Type*) [Field L] [Algebra ℚ L]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) : Type _ :=
  laurentBaseChange L (qExpFunctionFieldC ℚ Γ)

theorem coeffMap_subtype_coeffMap (σ : L ≃ₐ[ℚ] L) (σA : A →+* A) (hσA : ∀ a : A, (σA a : L) = σ a)
    (y : LaurentSeries A) :
    coeffMap A.subtype (coeffMap σA y) = coeffMap (σ : L →+* L) (coeffMap A.subtype y) := by
  rw [coeffMap_coeffMap, coeffMap_coeffMap]
  exact coeffMap_congr (RingHom.ext fun a => hσA a) y

theorem mapDomain_frob_agree
    {r : Place L (FL L Γ) → Place k (qExpFunctionFieldC k Γ)}
    (hr : IsLaurentPlaceReduction A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ) r)
    (σ : L ≃ₐ[ℚ] L) (σA : A →+* A) (hσA : ∀ a : A, (σA a : L) = σ a)
    (hπ : ∀ a, π (σA a) = frobenius k ℓ (π a))
    {D : Divisor L (FL L Γ)}
    (hD : D ∈ laurentIntegralPrincipalDivisors A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ)) :
    Finsupp.mapDomain ((fun Q => QExpWeilTorsion.coeffSemilinearAut k Γ (frobeniusEquiv k ℓ) • Q) ∘ r) D =
      Finsupp.mapDomain (r ∘ fun P => arithmeticGalois (qExpFunctionFieldC ℚ Γ) σ • P) D := by
  obtain ⟨y, hy, hyk, hne, hDy⟩ := hD
  set g := arithmeticGalois (qExpFunctionFieldC ℚ Γ) σ with hg
  set φ := QExpWeilTorsion.coeffSemilinearAut k Γ (frobeniusEquiv k ℓ) with hφ
  set y' : LaurentSeries A := coeffMap σA y with hy'def
  have himg : coeffMap A.subtype y' = coeffMap (σ : L →+* L) (coeffMap A.subtype y) :=
    coeffMap_subtype_coeffMap σ σA hσA y
  have hy' : coeffMap A.subtype y' ∈ laurentBaseChange L (qExpFunctionFieldC ℚ Γ) := by
    rw [himg]; exact coeffMap_mem_laurentBaseChange σ hy
  have hred : coeffMap π y' = coeffMap (frobenius k ℓ) (coeffMap π y) := by
    rw [hy'def, coeffMap_coeffMap, coeffMap_coeffMap]
    exact coeffMap_congr (RingHom.ext fun a => hπ a) y

  have hredφ : coeffMap π y' =
      ((φ • (⟨coeffMap π y, hyk⟩ : qExpFunctionFieldC k Γ) : qExpFunctionFieldC k Γ) : LaurentSeries k) := by
    rw [hred, hφ]
    rfl
  have hyk' : coeffMap π y' ∈ qExpFunctionFieldC k Γ :=
    hredφ ▸ (φ • (⟨coeffMap π y, hyk⟩ : qExpFunctionFieldC k Γ)).2
  have hne' : coeffMap π y' ≠ 0 := by
    rw [hred]; intro h0; apply hne
    have := congrArg (coeffMap ((frobeniusEquiv k ℓ).symm : k →+* k)) h0
    rw [map_zero, coeffMap_coeffMap, coeffMap_congr (g := RingHom.id k) (RingHom.ext fun a => ?_),
      coeffMap_id] at this
    · exact this
    · exact frobeniusEquiv_symm_apply_frobenius k ℓ a
  have hyeq : (⟨coeffMap π y', hyk'⟩ : qExpFunctionFieldC k Γ) = φ • ⟨coeffMap π y, hyk⟩ :=
    Subtype.ext hredφ

  have hgx : g • (⟨coeffMap A.subtype y, hy⟩ : FL L Γ) = ⟨coeffMap A.subtype y', hy'⟩ :=
    Subtype.ext (by rw [coe_arithmeticGalois_smul]; exact himg.symm)

  have hD' : ∀ P, (g • D) P = P.ord (⟨coeffMap A.subtype y', hy'⟩ : FL L Γ) := by
    intro P
    rw [SemilinearAut.divisor_smul_apply, hDy, ← hgx, ← SemilinearAut.ord_smul g (g⁻¹ • P), smul_inv_smul]

  rw [Finsupp.mapDomain_comp, Finsupp.mapDomain_comp, ← SemilinearAut.divisor_smul_def,
    ← SemilinearAut.divisor_smul_def]
  ext Q
  rw [SemilinearAut.divisor_smul_apply, hr.2 y hy hyk hne D hDy (φ⁻¹ • Q),
    hr.2 y' hy' hyk' hne' (g • D) hD' Q, hyeq, ← SemilinearAut.ord_smul φ (φ⁻¹ • Q), smul_inv_smul]

theorem pushforward_eq_smul [IsCurveOver k (qExpFunctionFieldC k Γ)]
    (D : Divisor k (qExpFunctionFieldC k Γ)) :
    qExpFrobeniusDivPushforwardModL k Γ ℓ D =
      QExpWeilTorsion.coeffSemilinearAut k Γ (frobeniusEquiv k ℓ) • D := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add v n D _ _ ih =>
    rw [map_add, smul_add, ih, qExpFrobeniusDivPushforwardModL_single_eq_smul,
      SemilinearAut.smul_single]

theorem laurentReduction_smul_eq_pushforward_of_torsion
    (hfg : ∃ x : qExpFunctionFieldC k Γ, Transcendental k x ∧
      FiniteDimensional (IntermediateField.adjoin k ({x} : Set (qExpFunctionFieldC k Γ)))
        (qExpFunctionFieldC k Γ))
    (h : LaurentReductionInputs A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ))
    (σ : L ≃ₐ[ℚ] L) (σA : A →+* A) (hσA : ∀ a : A, (σA a : L) = σ a)
    (hπ : ∀ a, π (σA a) = frobenius k ℓ (π a))
    (x : Pic0 L (FL L Γ)) (n : ℕ) (hn : n ≠ 0) (hx : n • x = 0) :
    laurentReductionPic0 h.choose h.choose_spec.1 h.choose_spec.2 (σ • x) =
      qExpFrobeniusPushforwardOfTranscendental k Γ ℓ hfg
        (laurentReductionPic0 h.choose h.choose_spec.1 h.choose_spec.2 x) := by
  letI : IsCurveOver k (qExpFunctionFieldC k Γ) :=
    QExpWeilTorsion.qExpFunctionField_isCurveOver k Γ hfg
  let r := h.choose
  let g := arithmeticGalois (qExpFunctionFieldC ℚ Γ) σ
  let φ := QExpWeilTorsion.coeffSemilinearAut k Γ (frobeniusEquiv k ℓ)
  obtain ⟨D, rfl⟩ := Pic0.mk_surjective x
  have heq := Divisor.hom_eq_of_agree_on_principal_generators_of_torsion
    (laurentIntegralPrincipalDivisors A π (qExpFunctionFieldC ℚ Γ) (qExpFunctionFieldC k Γ))
    h.choose_spec.2
    (Finsupp.mapDomain.addMonoidHom ((fun Q => φ • Q) ∘ r))
    (Finsupp.mapDomain.addMonoidHom (r ∘ fun P => g • P))
    (fun E hE => mapDomain_frob_agree ℓ h.choose_spec.1 σ σA hσA hπ hE) D n hn hx
  rw [galois_smul_pic0_def, SemilinearAut.pic0_smul_mk,
    laurentReductionPic0_mk, laurentReductionPic0_mk,
    qExpFrobeniusPushforwardOfTranscendental_mk]
  apply congrArg Pic0.mk
  apply Subtype.ext
  change Finsupp.mapDomain r (g • (D : Divisor L (FL L Γ))) =
    qExpFrobeniusDivPushforwardModL k Γ ℓ (Finsupp.mapDomain r (D : Divisor L (FL L Γ)))
  rw [pushforward_eq_smul, SemilinearAut.divisor_smul_def,
    SemilinearAut.divisor_smul_def, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  exact heq.symm

end Generic

/-- Actual original JH torsion classes commute with any Frobenius lift under
its genuine Laurent Picard reduction. Existence of the good-reduction data
is supplied separately by the degree and genus construction. -/
theorem gammaH_reduction_smul_eq_frobenius_of_torsion
    (A : ValuationSubring (AlgebraicClosure ℚ)) (M : ℕ) [NeZero M]
    (H : Subgroup (ZMod M)ˣ) (p : ℕ) [Fact p.Prime] (hA : A.LiesOverPrime p)
    (h : ReductionInputsQExpModL A (CohCarrier.GammaH M H))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : A.IsFrobeniusAt σ p)
    (x : JH M H) (n : ℕ) (hn : n ≠ 0) (hx : n • x = 0) :
    reductionQExpModL A (CohCarrier.GammaH M H) h (σ • x) =
      ResidualCurve.gammaH_frobeniusPushforward A M H p hA
        (reductionQExpModL A (CohCarrier.GammaH M H) h x) := by
  letI : CharP (IsLocalRing.ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  letI : IsAlgClosed (IsLocalRing.ResidueField A) :=
    ValuationSubring.isAlgClosed_residueField A
  obtain ⟨hσmem, hσfrob⟩ := hσ
  let d : A.decompositionSubgroup ℚ := ⟨σ, hσmem⟩
  let σA : A →+* A := MulSemiringAction.toRingHom (A.decompositionSubgroup ℚ) A d
  have hσA : ∀ a : A, (σA a : AlgebraicClosure ℚ) = σ a := fun _ => rfl
  have hπ : ∀ a : A, IsLocalRing.residue A (σA a) =
      frobenius (IsLocalRing.ResidueField A) p (IsLocalRing.residue A a) := by
    intro a
    change IsLocalRing.residue A (d • a) = _
    rw [IsLocalRing.ResidueField.residue_smul, frobenius_def]
    exact hσfrob _
  exact laurentReduction_smul_eq_pushforward_of_torsion p
    (ResidualCurve.gammaH_finite_transcendental A M H) h σ σA hσA hπ x n hn hx

end ModularCurve.QExpFrobReduction
