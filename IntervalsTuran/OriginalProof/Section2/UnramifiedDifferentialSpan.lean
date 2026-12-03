/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete source, statements and adaptations are retained in adapter-v0.21.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceAffineChart
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Unramified.Locus

/-! # Integral differential generation at an unramified affine center

The Kähler transitivity map transfers the generator dt of K[t] to the original
valuation ring whenever the affine chart is unramified at its original center.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.UnramifiedDifferentialSpan

open AlgebraicCurve KaehlerDifferential
open scoped AlgebraicCurve.Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem mem_span_D_adjoin (t : F) (ω : Ω[(Algebra.adjoin K ({t} : Set F))⁄K]) :
    ω ∈ Submodule.span (Algebra.adjoin K ({t} : Set F))
      ({(KaehlerDifferential.D K (Algebra.adjoin K ({t} : Set F))
        ⟨t, Algebra.self_mem_adjoin_singleton K t⟩)} :
          Set Ω[(Algebra.adjoin K ({t} : Set F))⁄K]) := by
  have htop : ω ∈ Submodule.span (Algebra.adjoin K ({t} : Set F))
      (Set.range (KaehlerDifferential.D K (Algebra.adjoin K ({t} : Set F)))) := by
    rw [KaehlerDifferential.span_range_derivation]
    exact Submodule.mem_top
  refine Submodule.span_le.mpr ?_ htop
  rintro _ ⟨r, rfl⟩
  have hr : (r : F) ∈ (Polynomial.aeval (R := K) t).range := by
    rw [← Algebra.adjoin_singleton_eq_range_aeval]
    exact r.2
  obtain ⟨Q, hQ⟩ := hr
  have hr' : r = Polynomial.aeval
      (⟨t, Algebra.self_mem_adjoin_singleton K t⟩ : Algebra.adjoin K ({t} : Set F)) Q := by
    apply Subtype.ext
    show (r : F) = (Algebra.adjoin K ({t} : Set F)).val (Polynomial.aeval _ Q)
    rw [← Polynomial.aeval_algHom_apply]
    exact hQ.symm
  rw [hr', Derivation.map_aeval]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem span_D_eq_top_of_isUnramifiedAt (v : Place K F) (T : Subalgebra K F)
    (hT : (T : Set F) ⊆ (v.toValuationSubring : Set F))
    {t : F} (hRT : Algebra.adjoin K ({t} : Set F) ≤ T)
    [IsDedekindDomain T] [IsFractionRing T F]
    (hunr : letI : Algebra (Algebra.adjoin K ({t} : Set F)) T :=
      (Subalgebra.inclusion hRT).toRingHom.toAlgebra
      Algebra.IsUnramifiedAt (Algebra.adjoin K ({t} : Set F)) (v.centerIdeal T hT)) :
    Submodule.span v.toValuationSubring
      ({(KaehlerDifferential.D K v.toValuationSubring
        ⟨t, hT (hRT (Algebra.self_mem_adjoin_singleton K t))⟩)} :
          Set Ω[v.toValuationSubring⁄K]) = ⊤ := by
  let : Algebra (Algebra.adjoin K ({t} : Set F)) T :=
    (Subalgebra.inclusion hRT).toRingHom.toAlgebra
  let : Algebra T v.toValuationSubring := v.modelAlgebra T hT
  let : Algebra (Algebra.adjoin K ({t} : Set F)) v.toValuationSubring :=
    ((algebraMap T v.toValuationSubring).comp
      (algebraMap (Algebra.adjoin K ({t} : Set F)) T)).toAlgebra
  have : IsScalarTower (Algebra.adjoin K ({t} : Set F)) T v.toValuationSubring :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower K (Algebra.adjoin K ({t} : Set F)) v.toValuationSubring :=
    IsScalarTower.of_algebraMap_eq fun _ => Subtype.ext rfl
  have := v.isLocalization_centerIdeal_of_isDedekindDomain T hT
  have : Algebra.FormallyUnramified (Algebra.adjoin K ({t} : Set F))
      (Localization.AtPrime (v.centerIdeal T hT)) := hunr
  let e : Localization.AtPrime (v.centerIdeal T hT) ≃ₐ[T] v.toValuationSubring :=
    IsLocalization.algEquiv (v.centerIdeal T hT).primeCompl _ _
  have : Algebra.FormallyUnramified (Algebra.adjoin K ({t} : Set F))
      v.toValuationSubring :=
    Algebra.FormallyUnramified.of_equiv
      (e.restrictScalars (Algebra.adjoin K ({t} : Set F)))
  have : Subsingleton Ω[v.toValuationSubring⁄(Algebra.adjoin K ({t} : Set F))] :=
    Algebra.FormallyUnramified.subsingleton_kaehlerDifferential
  have hrange : LinearMap.range
      (KaehlerDifferential.mapBaseChange K (Algebra.adjoin K ({t} : Set F))
        v.toValuationSubring) = ⊤ := by
    rw [KaehlerDifferential.range_mapBaseChange]
    exact LinearMap.ker_eq_top.mpr (Subsingleton.elim _ _)
  have htO : algebraMap (Algebra.adjoin K ({t} : Set F)) v.toValuationSubring
      ⟨t, Algebra.self_mem_adjoin_singleton K t⟩ =
        ⟨t, hT (hRT (Algebra.self_mem_adjoin_singleton K t))⟩ := Subtype.ext rfl
  have hle : LinearMap.range
      (KaehlerDifferential.mapBaseChange K (Algebra.adjoin K ({t} : Set F))
        v.toValuationSubring) ≤
      Submodule.span v.toValuationSubring
        ({(KaehlerDifferential.D K v.toValuationSubring
          ⟨t, hT (hRT (Algebra.self_mem_adjoin_singleton K t))⟩)} :
            Set Ω[v.toValuationSubring⁄K]) := by
    rintro _ ⟨x, rfl⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [map_add]; exact add_mem hx hy
    | tmul b ω =>
      rw [KaehlerDifferential.mapBaseChange_tmul]
      refine Submodule.smul_mem _ b ?_
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (mem_span_D_adjoin t ω)
      rw [← hr, LinearMap.map_smul_of_tower, KaehlerDifferential.map_D, htO]
      exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  exact top_le_iff.mp (hrange ▸ hle)

end IntervalsTuran.OriginalProof.Section2.UnramifiedDifferentialSpan
