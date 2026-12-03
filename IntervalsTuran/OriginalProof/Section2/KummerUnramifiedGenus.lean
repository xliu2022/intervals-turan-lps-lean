/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
The finite simple-extension transport and Kummer field construction follow
S_AlgebraicCurve_genusFF_sub_one_eq_of_isSplittingField_of_forall_dvd_ord_of_natCast_ne_zero
at TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
The native unramified genus proof is supplied by UnramifiedNativeGenus.
-/
module

public import IntervalsTuran.OriginalProof.Section2.KummerRamification
public import IntervalsTuran.OriginalProof.Section2.UnramifiedNativeGenus
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # The actual genus of an unramified prime-degree Kummer cover

Divisibility of all native orders proves ramification index one. The field
degree is the prime degree of the Kummer polynomial. The actual native genus
formula then applies, with no supplied Riemann--Hurwitz, Riemann--Roch, residue,
or differential-regularity condition.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

open Polynomial IntermediateField

namespace KummerGenus

theorem finiteDimensional_adjoin_algebraMap
    {K F E : Type*} [Field K] [Field F] [Field E]
    [Algebra K F] [Algebra K E] [Algebra F E] [IsScalarTower K F E]
    (x : F) (hfin : FiniteDimensional K⟮x⟯ F) [FiniteDimensional F E] :
    FiniteDimensional K⟮algebraMap F E x⟯ E := by
  haveI := hfin
  let φ : F →ₐ[K] E := IsScalarTower.toAlgHom K F E
  haveI : Module.Finite K⟮x⟯ E := Module.Finite.trans F E
  have hmap : K⟮x⟯.map φ = K⟮algebraMap F E x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  let e : K⟮x⟯ ≃ₐ[K] K⟮algebraMap F E x⟯ :=
    (K⟮x⟯.equivMap φ).trans (IntermediateField.equivOfEq hmap)
  refine Module.Finite.of_equiv_equiv e.toRingEquiv (RingEquiv.refl E) ?_
  ext y
  rfl

end KummerGenus

theorem genusFF_sub_one_eq_of_isSplittingField_of_forall_dvd_ord_of_natCast_ne_zero
    {K : Type*} [Field K] [IsAlgClosed K]
    {F : Type*} [Field F] [Algebra K F]
    (hF : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    {q : ℕ} [Fact q.Prime] (hq : (q : K) ≠ 0) {f : F} (hf : ∀ g : F, g ^ q ≠ f)
    (hdvd : ∀ P : Place K F, (q : ℤ) ∣ P.ord f)
    (E : Type*) [Field E] [Algebra F E] [Algebra K E] [IsScalarTower K F E]
    [IsSplittingField F E (X ^ q - C f)] :
    (genusFF K E : ℤ) - 1 = q * ((genusFF K F : ℤ) - 1) := by
  classical
  obtain ⟨x, hx, hfin⟩ := hF
  haveI := hfin
  have hqp : q.Prime := Fact.out
  haveI : NeZero q := ⟨hqp.ne_zero⟩
  haveI : FiniteDimensional F E := IsSplittingField.finiteDimensional E (X ^ q - C f)
  haveI : Algebra.IsIntegral F E := Algebra.IsIntegral.of_finite F E
  have hqF : (q : F) ≠ 0 := by
    rw [← _root_.map_natCast (algebraMap K F)]
    exact (_root_.map_ne_zero (algebraMap K F)).mpr hq
  have hf0 : f ≠ 0 := fun h0 => hf 0 (by rw [zero_pow hqp.ne_zero, h0])
  haveI : IsGalois F E := IsGalois.of_separable_splitting_field (separable_X_pow_sub_C f hqF hf0)
  haveI : Algebra.IsSeparable F E := IsGalois.to_isSeparable
  have hirr : Irreducible (X ^ q - C f) := X_pow_sub_C_irreducible_of_prime hqp hf
  have hζ : (primitiveRoots q F).Nonempty := by
    haveI : NeZero (q : K) := ⟨hq⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K q
    exact ⟨algebraMap K F ζ, (mem_primitiveRoots hqp.pos).mpr
      (hζ.map_of_injective (algebraMap K F).injective)⟩
  have hrank : Module.finrank F E = q := finrank_of_isSplittingField_X_pow_sub_C hζ hirr E
  set α : E := rootOfSplitsXPowSubC (NeZero.pos q) f E
  have hα : α ^ q = algebraMap F E f := rootOfSplitsXPowSubC_pow f E
  have htop : F⟮α⟯ = ⊤ := IntermediateField.adjoin_root_eq_top_of_isSplittingField hζ hirr hα
  have hxE : Transcendental K (algebraMap F E x) :=
    (transcendental_algebraMap_iff (algebraMap F E).injective).mpr hx
  have hfinE := KummerGenus.finiteDimensional_adjoin_algebraMap (E := E) x hfin
  haveI : IsCurveOver K E := isCurveOver_of_perfectField_of_transcendental hxE hfinE
  have he : ∀ w : Place K E, w.ramificationIndex F = 1 := by
    intro w
    apply Place.ramificationIndex_eq_one_of_forall_dvd_ord_of_isSeparable hf hα htop hdvd w
    haveI : Module.Finite K w.ResidueField := IsCurveOver.finiteResidue w
    haveI : Algebra.IsIntegral K w.ResidueField := Algebra.IsIntegral.of_finite K _
    exact (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := w.ResidueField)).surjective
  have hgen := genusFF_sub_one_eq_of_unramified
    ⟨x, hx, hfin⟩ ⟨algebraMap F E x, hxE, hfinE⟩ he
  rwa [hrank] at hgen

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

#print axioms IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.genusFF_sub_one_eq_of_isSplittingField_of_forall_dvd_ord_of_natCast_ne_zero
