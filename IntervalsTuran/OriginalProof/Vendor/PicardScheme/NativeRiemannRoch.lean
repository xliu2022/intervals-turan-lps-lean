/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.

The original Picard-scheme Riemann--Roch propositions are proved from the
already verified native global residue theorem and Riemann--Roch. All field,
place, divisor, differential and genus definitions are the original ones.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_RiemannRochRows
public import IntervalsTuran.OriginalProof.Section2.AlgebraicallyClosedNativeRiemannRoch
public import IntervalsTuran.OriginalProof.Section2.CurveSeparatingParameter
public import Mathlib.RingTheory.EssentialFiniteness
@[expose] public section
p2m_native_aliases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false
open KaehlerDifferential Polynomial
open scoped IntermediateField

namespace AlgebraicCurve

variable {K F : Type*} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

theorem genus_eq_genusFF_of_native_riemannRoch
    [IsCurveOver K F] [HasCanonicalDivisor (K := K) (F := F)]
    [∀ v : Place K F, v.DCoordGenerates]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) :
    genus K F = genusFF K F := by
  have hex : ∃ ω : Ω[F⁄K], ω ≠ 0 := exists_ne 0
  have hdeg := (native_degree_and_riemannRoch_of_isAlgClosed hfg).1 hex.choose_spec
  rw [genus, dif_pos hex, hdeg]
  omega

theorem functionFieldRiemannRoch_of_native
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) :
    FunctionFieldRiemannRoch K F := by
  intro _ _ _ ω hω D
  rw [genus_eq_genusFF_of_native_riemannRoch hfg]
  exact (native_degree_and_riemannRoch_of_isAlgClosed hfg).2 hω D

theorem functionFieldRiemannRoch_of_essFiniteType
    [IsCurveOver K F] [Algebra.EssFiniteType K F] :
    FunctionFieldRiemannRoch K F := by
  obtain ⟨t, ht, hfin, -⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  exact functionFieldRiemannRoch_of_native ⟨t, ht, hfin⟩

theorem essFiniteType_of_finite_ratFunc
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Module.Finite (RatFunc K) F] : Algebra.EssFiniteType K F := by
  letI : Algebra.EssFiniteType K[X] (RatFunc K) :=
    Algebra.EssFiniteType.of_isLocalization (S := RatFunc K) (nonZeroDivisors K[X])
  letI : Algebra.EssFiniteType K (RatFunc K) :=
    Algebra.EssFiniteType.comp K K[X] (RatFunc K)
  exact Algebra.EssFiniteType.comp K (RatFunc K) F

theorem functionFieldRiemannRoch_of_isAlgClosed
    [DecidableEq (RatFunc K)]
    [HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
    [HasLocalResidue K F] [∀ w : Place K F, w.FiniteResidue]
    [Nontrivial Ω[F⁄K]]
    [IsCurveOver K F] [IsCurveOver K (RatFunc K)]
    [∀ u : Place K (RatFunc K), u.FiniteResidue]
    [HasCanonicalLocalResidueKStar K F]
    [HasPrincipalDivisors K F] [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : Place K (RatFunc K), v.DCoordGenerates]
    [FiniteDimensional (RatFunc K) F] [HasSeparableResidue K F] :
    FunctionFieldRiemannRoch K F := by
  letI := essFiniteType_of_finite_ratFunc (K := K) (F := F)
  intro _ _ _ ω hω D
  exact functionFieldRiemannRoch_of_essFiniteType (K := K) (F := F) hω D

theorem functionFieldRiemannRoch_of_isAlgClosed_of_isCurveOver
    [DecidableEq (RatFunc K)]
    [HasCanonicalDivisor (K := K) (F := F)]
    [∀ w : Place K F, w.DCoordGenerates]
    [Algebra (RatFunc K) F] [IsScalarTower K (RatFunc K) F]
    [Algebra.IsIntegral (RatFunc K) F] [Module.Finite (RatFunc K) F]
    [∀ w : Place K F, w.FiniteResidue] [Nontrivial Ω[F⁄K]]
    [IsCurveOver K F] [IsCurveOver K (RatFunc K)]
    [∀ u : Place K (RatFunc K), u.FiniteResidue]
    [HasPrincipalDivisors K F] [Algebra.IsSeparable (RatFunc K) F]
    [Nontrivial Ω[(RatFunc K)⁄K]] [∀ v : Place K (RatFunc K), v.DCoordGenerates]
    [FiniteDimensional (RatFunc K) F] : FunctionFieldRiemannRoch K F := by
  letI := essFiniteType_of_finite_ratFunc (K := K) (F := F)
  intro _ _ _ ω hω D
  exact functionFieldRiemannRoch_of_essFiniteType (K := K) (F := F) hω D

theorem exists_canonicalDivisor_genus_riemannRoch (K : Type*) [Field K] [IsAlgClosed K]
    (F : Type*) [Field F] [Algebra K F] [IsCurveOver K F] [Algebra.EssFiniteType K F] :
    ∃ (Kc : Divisor K F) (g : ℕ), ∀ D : Divisor K F,
      (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g := by
  obtain ⟨t, ht, hfin, -⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  letI := hfin
  letI : HasCanonicalDivisor (K := K) (F := F) := PerfectDifferentialSupport.hasCanonicalDivisor ht
  letI : ∀ v : Place K F, v.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates ht
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄K])
  exact ⟨canonicalDivisorOf hω, genusFF K F,
    (native_degree_and_riemannRoch_of_isAlgClosed ⟨t, ht, hfin⟩).2 hω⟩

end AlgebraicCurve
