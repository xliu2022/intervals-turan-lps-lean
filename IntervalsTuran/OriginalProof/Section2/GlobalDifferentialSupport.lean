/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected finite-different-ideal argument from TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a. Complete source, statements and
adaptations are retained in adapter-v0.21.
-/
module

public import IntervalsTuran.OriginalProof.Section2.TranscendentalIntegralChart
public import IntervalsTuran.OriginalProof.Section2.UnramifiedDifferentialSpan
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDifferentialCoordinates
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # A finite different controls global differential support

This generic argument receives local differential generation and finite function
support explicitly. The actual Fricke-field application discharges both inputs.
The original fields, valuation rings, center ideals and differential orders are
used throughout.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.GlobalDifferentialSupport

open AlgebraicCurve KaehlerDifferential IntermediateField
open TranscendentalIntegralChart UnramifiedDifferentialSpan
open scoped AlgebraicCurve.Place IntermediateField.algebraAdjoinAdjoin

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem finite_support_D_of_local_span {t : F} (ht : Transcendental K t)
    [FiniteDimensional K⟮t⟯ F] [Algebra.IsSeparable K⟮t⟯ F]
    (hfinite : {P : Place K F | P.ord t ≠ 0}.Finite)
    (hlocal : ∀ (P : Place K F) (s : P.toValuationSubring),
      Submodule.span P.toValuationSubring
        ({KaehlerDifferential.D K P.toValuationSubring s} : Set Ω[P.toValuationSubring⁄K]) = ⊤ →
      P.ordDifferential (KaehlerDifferential.D K F (s : F)) = 0) :
    {P : Place K F | P.ordDifferential (KaehlerDifferential.D K F t) ≠ 0}.Finite := by
  classical
  let A := Algebra.adjoin K ({t} : Set F)
  let T := chart K t
  have ht0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have hRT : A ≤ T := adjoin_le_chart t
  have : IsDedekindDomain T := isDedekindDomain_chart ht
  have : IsFractionRing T F := isFractionRing_chart t
  let iAT : Algebra A T := (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  let : SMul A T := iAT.toSMul
  let : Module A T := Algebra.toModule
  have : IsScalarTower A T F :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsPrincipalIdealRing A := isPrincipalIdealRing_adjoin ht
  have : IsDedekindDomain A := IsPrincipalIdealRing.isDedekindDomain A
  have hinj : Function.Injective (algebraMap A T) := Subalgebra.inclusion_injective hRT
  have : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Module.IsTorsionFree A T := by
    rw [Module.isTorsionFree_iff_smul_eq_zero]
    intro c x h
    rw [Algebra.smul_def] at h
    rcases mul_eq_zero.mp h with h | h
    · exact Or.inl (hinj (by rw [h, map_zero]))
    · exact Or.inr h
  have : Module.Finite A T := moduleFinite_chart ht
  have : Algebra.FiniteType A T := Module.Finite.finiteType T
  have : Algebra.EssFiniteType A T := Algebra.EssFiniteType.of_finiteType A T
  have : FaithfulSMul A (FractionRing T) := inferInstance
  have : Algebra.IsSeparable (FractionRing A) (FractionRing T) := by
    let e₁ : FractionRing A ≃ₐ[A] IntermediateField.adjoin K {t} :=
      FractionRing.algEquiv _ _
    let e₂ : FractionRing T ≃ₐ[T] F := FractionRing.algEquiv _ _
    refine Algebra.IsSeparable.of_equiv_equiv e₁.symm.toRingEquiv e₂.symm.toRingEquiv ?_
    ext r
    exact IsFractionRing.algEquiv_commutes e₁.symm e₂.symm r
  have hdiff : differentIdeal A T ≠ ⊥ := differentIdeal_ne_bot
  have hfinP : {Q : IsDedekindDomain.HeightOneSpectrum T |
      Q.asIdeal ∣ differentIdeal A T}.Finite := Ideal.finite_factors hdiff
  have hpole : {P : Place K F | P.ord t < 0}.Finite :=
    hfinite.subset (by intro P hP; exact ne_of_lt hP)
  have hsub : ∀ P : Place K F, 0 ≤ P.ord t →
      (T : Set F) ⊆ (P.toValuationSubring : Set F) := by
    intro P hP
    exact chart_subset_valuationSubring_of_mem P (P.mem_of_ord_nonneg ht0 hP)
  have key : ∀ (P : Place K F) (hP : 0 ≤ P.ord t),
      ¬ P.centerIdeal T (hsub P hP) ∣ differentIdeal A T →
        P.ordDifferential (KaehlerDifferential.D K F t) = 0 := by
    intro P hP hndvd
    have hunr := (not_dvd_differentIdeal_iff (A := A) (B := T)).mp hndvd
    have hs := span_D_eq_top_of_isUnramifiedAt P T (hsub P hP) hRT hunr
    exact hlocal P
      ⟨t, (hsub P hP) (hRT (Algebra.self_mem_adjoin_singleton K t))⟩ hs
  have hbad : {P : Place K F | ∃ hP : 0 ≤ P.ord t,
      P.centerIdeal T (hsub P hP) ∣ differentIdeal A T}.Finite := by
    have := hfinP.to_subtype
    let g : {P : Place K F | ∃ hP : 0 ≤ P.ord t,
        P.centerIdeal T (hsub P hP) ∣ differentIdeal A T} →
        {Q : IsDedekindDomain.HeightOneSpectrum T | Q.asIdeal ∣ differentIdeal A T} :=
      fun x => ⟨⟨x.1.centerIdeal T (hsub x.1 x.2.choose), inferInstance,
        x.1.centerIdeal_ne_bot_of_isFractionRing T (hsub x.1 x.2.choose)⟩, x.2.choose_spec⟩
    have hg : Function.Injective g := by
      rintro ⟨P₁, h₁, hd₁⟩ ⟨P₂, h₂, hd₂⟩ h
      have hQ := congrArg (fun Q => Q.1.asIdeal) h
      exact Subtype.ext (Place.eq_of_centerIdeal_eq T _ _ hQ)
    have := Finite.of_injective g hg
    exact Set.toFinite _
  refine (hpole.union hbad).subset ?_
  intro P hP
  by_cases h0 : 0 ≤ P.ord t
  · right
    by_contra hn
    exact hP (key P h0 (fun hd => hn ⟨h0, hd⟩))
  · left
    exact lt_of_not_ge h0

end IntervalsTuran.OriginalProof.Section2.GlobalDifferentialSupport
