/-
Copyright 2026 Anthropic, PBC. Retained upstream notices apply.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem, fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_reductionQExpModL_gammaH_heckeOperatorHAlong.
Specialized to Gamma0, using actual operators and the proved norm formula.
-/
module
public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckeNorm
public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckeReductionSeries
public import IntervalsTuran.OriginalProof.Section2.QExpansionReduction
public import IntervalsTuran.OriginalProof.Section2.DivisorTorsionAgreement

/-! # Hecke reduction on integral principal divisors

The p+1 explicit norm factors reduce to the relative Frobenius norm times
relative Frobenius. Thus the original Hecke correspondence becomes the sum
of native Frobenius pushforward and pullback on integral principal generators.
-/
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 50000
noncomputable section
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve ModularCurve HahnSeries
namespace ModularCurve.HeckeReduction
local notation "Qb" => AlgebraicClosure ℚ
local instance principalQExpAlgebra (K : Type*) [Field K]
    (Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)) :
    Algebra K (qExpFunctionFieldC K Γ) :=
  SubalgebraClass.toAlgebra (qExpFunctionFieldC K Γ)
local instance reductionBaseChangeAlgebra (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra Qb (laurentBaseChange Qb F₀) :=
  (laurentBaseChange Qb F₀).toSubalgebra.algebra
variable {M : ℕ} [NeZero M] {ℓ : ℕ} [Fact ℓ.Prime]
variable {A : ValuationSubring Qb} [CharP (IsLocalRing.ResidueField A) ℓ]
local notation "kA" => IsLocalRing.ResidueField A
local notation "ΓH" => CohCarrier.GammaH M ⊤
local notation "KK" => xHFunctionFieldBar M ⊤
local notation "FF" => qExpFunctionFieldC kA ΓH
local instance : IsAlgClosed kA := ValuationSubring.isAlgClosed_residueField A
local instance : IsCurveOver Qb
    (laurentBaseChange Qb (xHTopFunctionFieldC ℚ M ⊤ (M * ℓ))) :=
  HeckeCorrespondence.aux_isCurveOver Qb M ⊤ ℓ
local instance : IsCurveOver kA FF := ResidualCurve.gammaH_isCurveOver A M ⊤
local instance residuePrincipal : HasPrincipalDivisors kA FF :=
  (ResidualCurve.gammaH_isCurveOver A M ⊤).toHasPrincipalDivisors

theorem agree_on_generator (hℓM : ¬ ℓ ∣ M)
    {r : Place Qb KK → Place kA FF}
    (hr : IsPlaceReductionQExpModL A ΓH r)
    (hfin' : FiniteAlong kA (qExpFrobeniusModL kA ΓH ℓ))
    (hN' : NormFormulaAlong kA (qExpFrobeniusModL kA ΓH ℓ) hfin')
    (hrank : finrankAlong kA (qExpFrobeniusModL kA ΓH ℓ) = ℓ)
    {D : Divisor Qb KK}
    (hD : D ∈ laurentIntegralPrincipalDivisors A (IsLocalRing.residue A)
      (xHFunctionField M ⊤) FF) :
    Finsupp.mapDomain r (HeckeCorrespondence.divisorHecke Qb M ⊤ ℓ D) =
      qExpFrobeniusDivPushforwardModL kA ΓH ℓ (Finsupp.mapDomain r D) +
        qExpFrobeniusDivPullbackModL kA ΓH ℓ (Finsupp.mapDomain r D) := by
  classical
  obtain ⟨y, hy, hyk, hy0, hDy⟩ := hD

  set f : KK := ⟨coeffMap A.subtype y, hy⟩ with hf_def
  have hyk' : coeffMap (IsLocalRing.residue A) y ∈ FF := hyk
  set fbar : FF := ⟨coeffMap (IsLocalRing.residue A) y, hyk'⟩ with hfbar_def
  have hfbar : fbar ≠ 0 := fun h => hy0 (congrArg Subtype.val h)
  have hAinj : Function.Injective (A.subtype) := fun a b hab => Subtype.ext hab
  have hy0' : y ≠ 0 := by
    rintro rfl
    exact hy0 (map_zero _)
  have hf : f ≠ 0 := by
    intro h
    apply hy0'
    have h' : coeffMap A.subtype y = 0 := congrArg Subtype.val h
    exact coeffMap_injective hAinj (by rw [h', map_zero])
  have hβf : HeckeCorrespondence.beta Qb M ⊤ ℓ f ≠ 0 := (map_ne_zero _).mpr hf


  have hpull : ∀ w, Divisor.pullbackAlong (HeckeCorrespondence.beta Qb M ⊤ ℓ) (HeckeCorrespondence.beta_integral Qb M ⊤ ℓ) D w = w.ord (HeckeCorrespondence.beta Qb M ⊤ ℓ f) :=
    fun w => pullbackAlong_apply_eq_ord (HeckeCorrespondence.beta Qb M ⊤ ℓ) (HeckeCorrespondence.beta_integral Qb M ⊤ ℓ) hDy w
  have hT : ∀ v, HeckeCorrespondence.divisorHecke Qb M ⊤ ℓ D v =
      v.ord (letI := algebraAlong (HeckeCorrespondence.alpha Qb M ⊤ ℓ);
        Algebra.norm KK (HeckeCorrespondence.beta Qb M ⊤ ℓ f)) := by
    intro v
    rw [HeckeCorrespondence.divisorHecke, Divisor.correspondence_apply]
    exact pushforwardAlong_apply_eq_ord (HeckeCorrespondence.alpha Qb M ⊤ ℓ) (HeckeCorrespondence.alpha_integral Qb M ⊤ ℓ)
      (HeckeCorrespondence.alpha_finite Qb M ⊤ ℓ) (HeckeCorrespondence.alpha_normFormula Qb M ⊤ ℓ) hβf hpull v

  haveI : NeZero ((ℓ : ℕ) : Qb) := NeZero.charZero
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Qb ℓ
  have hnorm := HeckeCorrespondence.qExpand_norm_beta_top M ℓ hℓM (zu hζ) (isPrimitiveRoot_zu hζ) f

  set P : LaurentSeries A :=
    (∏ j ∈ Finset.range ℓ, qTwist (zetaUnit A hζ ^ j) y) * qExpand A ℓ (qExpand A ℓ y) with hP
  have hPQ : coeffMap A.subtype P
      = (∏ j ∈ Finset.range ℓ, qTwist (zu hζ ^ j) (coeffMap A.subtype y))
        * qExpand Qb ℓ (qExpand Qb ℓ (coeffMap A.subtype y)) := by
    rw [hP, map_mul, map_prod, coeffMap_qExpand', coeffMap_qExpand']
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [coeffMap_qTwist, map_pow, map_subtype_zetaUnit]
  have hPQ' := hPQ.trans hnorm.symm

  have hPsupp : ∀ n : ℤ, ¬ (ℓ : ℤ) ∣ n → P.coeff n = 0 := by
    intro n hn
    have h := congrArg (fun s : LaurentSeries Qb => s.coeff n) hPQ'
    simp only [coeffMap_coeff, qExpand_coeff_of_not_dvd ℓ _ hn] at h
    exact (map_eq_zero_iff A.subtype hAinj).mp h
  set y' : LaurentSeries A := unexpand ℓ P with hy'
  have hy'1 : coeffMap A.subtype y' = ((letI := algebraAlong (HeckeCorrespondence.alpha Qb M ⊤ ℓ);
        Algebra.norm KK (HeckeCorrespondence.beta Qb M ⊤ ℓ f) : KK) : LaurentSeries Qb) := by
    apply qExpand_injective ℓ
    rw [← coeffMap_qExpand' A.subtype ℓ (unexpand ℓ P), qExpand_unexpand ℓ P hPsupp]
    exact hPQ'
  have hy'2 : coeffMap (IsLocalRing.residue A) y' =
      coeffMap (frobenius kA ℓ) (coeffMap (IsLocalRing.residue A) y) *
        qExpand kA ℓ (coeffMap (IsLocalRing.residue A) y) := by
    apply qExpand_injective ℓ
    rw [← coeffMap_qExpand' (IsLocalRing.residue A) ℓ (unexpand ℓ P), qExpand_unexpand ℓ P hPsupp,
      hP, map_mul, map_prod, coeffMap_qExpand', coeffMap_qExpand',
      Finset.prod_eq_pow_card (b := coeffMap (IsLocalRing.residue A) y), Finset.card_range,
      map_mul, ← coeffMap_qExpand' (frobenius kA ℓ) ℓ, ← pow_char_eq_coeffMap_frobenius_qExpand ℓ]
    intro j _
    rw [coeffMap_qTwist, map_pow, map_residue_zetaUnit, one_pow, qTwist_one_apply]

  have hy'mem : coeffMap A.subtype y' ∈ KK := by rw [hy'1]; exact SetLike.coe_mem _
  have hT' : ∀ v, HeckeCorrespondence.divisorHecke Qb M ⊤ ℓ D v = v.ord (⟨coeffMap A.subtype y', hy'mem⟩ : KK) := by
    intro v
    rw [hT v]
    congr 1
    exact Subtype.ext hy'1.symm

  obtain ⟨g, hg⟩ := exists_qExpFrobeniusModL_eq_pow kA ΓH ℓ fbar
  have hgcoe : (g : LaurentSeries kA) = coeffMap (frobenius kA ℓ) (coeffMap (IsLocalRing.residue A) y) :=
    coe_eq_coeffMap_frobenius_of_eq_pow hg
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hg
    exact pow_ne_zero ℓ hfbar hg.symm
  have hFr0 : qExpFrobeniusModL kA ΓH ℓ fbar ≠ 0 := (map_ne_zero _).mpr hfbar
  have hprod : coeffMap (IsLocalRing.residue A) y' = ((g * qExpFrobeniusModL kA ΓH ℓ fbar : FF) : LaurentSeries kA) := by
    rw [hy'2, ← hgcoe]
    rfl
  have hy'k : coeffMap (IsLocalRing.residue A) y' ∈ FF := by
    rw [hprod]; exact SetLike.coe_mem _
  have hy'ne : coeffMap (IsLocalRing.residue A) y' ≠ 0 := by
    rw [hprod]
    exact fun h => (mul_ne_zero hg0 hFr0) (Subtype.ext h)
  have hy'eq : (⟨coeffMap (IsLocalRing.residue A) y', hy'k⟩ : FF) = g * qExpFrobeniusModL kA ΓH ℓ fbar :=
    Subtype.ext hprod

  have hup : ∀ Q, Finsupp.mapDomain r (HeckeCorrespondence.divisorHecke Qb M ⊤ ℓ D) Q =
      Q.ord g + Q.ord (qExpFrobeniusModL kA ΓH ℓ fbar) := by
    intro Q
    exact (hr.2 y' hy'mem hy'k hy'ne
      (HeckeCorrespondence.divisorHecke Qb M ⊤ ℓ D) hT' Q).trans
        ((congrArg Q.ord hy'eq).trans (Q.ord_mul hg0 hFr0))
  have hdown : ∀ Q, Finsupp.mapDomain r D Q = Q.ord fbar := hr.2 y hy hyk' hy0 D hDy
  have hpush' : ∀ Q, qExpFrobeniusDivPushforwardModL kA ΓH ℓ
      (Finsupp.mapDomain r D) Q = Q.ord g := by
    intro Q
    have h1 := pushforwardAlong_apply_eq_ord (qExpFrobeniusModL kA ΓH ℓ) (qExpFrobeniusModL_isIntegral kA ΓH ℓ)
      hfin' hN' hfbar hdown Q
    have h2 := norm_frobenius_eq (k := kA) (Γ := ΓH) hrank hg
    rw [h2] at h1
    exact h1
  have hpull' : ∀ Q, qExpFrobeniusDivPullbackModL kA ΓH ℓ (Finsupp.mapDomain r D) Q =
      Q.ord (qExpFrobeniusModL kA ΓH ℓ fbar) := fun Q =>
    pullbackAlong_apply_eq_ord (qExpFrobeniusModL kA ΓH ℓ) (qExpFrobeniusModL_isIntegral kA ΓH ℓ) hdown Q

  ext Q
  rw [hup Q, Finsupp.add_apply, hpush' Q, hpull' Q]


end ModularCurve.HeckeReduction

#print axioms ModularCurve.HeckeReduction.agree_on_generator
