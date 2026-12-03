/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete source, statements and exact adaptations are retained in
external-audit/adapter-v0.18/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceFiniteFiber
public import IntervalsTuran.OriginalProof.Section2.PlaceRestrictionAction
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.Invariant.Basic

/-! # Galois transitivity on fibers of discrete places

The Galois action on the actual integral closure induces a transitive action
on places with equal restrictions. Combining this with the existing action
invariance proves that ramification indices are constant on each fiber.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped Pointwise

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place

theorem ord_smul_eq {K M : Type*} [Field K] [Field M] [Algebra K M] (g : SemilinearAut K M) (W : Place K M) (y : M) :
    (g • W).ord y = W.ord (g⁻¹ • y) := by
  conv_lhs => rw [← smul_inv_smul g y]
  exact SemilinearAut.ord_smul g W (g⁻¹ • y)

theorem exists_algEquiv_smul_eq_of_restrict_eq {K F' M : Type*} [Field K] [Field F'] [Field M]
    [Algebra K F'] [Algebra K M] [Algebra F' M] [IsScalarTower K F' M]
    [FiniteDimensional F' M] [IsGalois F' M] (W W' : Place K M)
    (h : W'.restrict F' = W.restrict F') :
    ∃ σ : M ≃ₐ[F'] M, SemilinearAut.ofAlgAut (σ.restrictScalars K) • W = W' := by
  set w : Place K F' := W.restrict F'
  have hW : W.restrict F' = w := rfl
  letI := IsIntegralClosure.MulSemiringAction w.toValuationSubring F' M (integralClosureAt M w)
  haveI : IsGaloisGroup Gal(M/F') w.toValuationSubring (integralClosureAt M w) :=
    IsGaloisGroup.of_isFractionRing Gal(M/F') w.toValuationSubring (integralClosureAt M w) F' M
  haveI hp : (fiberCenter M w hW).asIdeal.IsPrime := (fiberCenter M w hW).isPrime
  haveI hp' : (fiberCenter M w h).asIdeal.IsPrime := (fiberCenter M w h).isPrime
  haveI := fiberCenter_liesOver (F' := M) hW
  haveI := fiberCenter_liesOver (F' := M) h
  obtain ⟨σ, hσ'⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (IsLocalRing.maximalIdeal w.toValuationSubring) (fiberCenter M w hW).asIdeal
    (fiberCenter M w h).asIdeal Gal(M/F')
  refine ⟨σ, eq_of_fiberCenter_eq (restrict_ofAlgAut_smul σ W) h ?_⟩
  refine HeightOneSpectrum.ext (Ideal.ext fun c => ?_)
  rw [← hσ', Ideal.mem_pointwise_smul_iff_inv_smul_mem]
  by_cases hc : c = 0
  · simp [hc]
  have hc' : σ⁻¹ • c ≠ 0 := fun h0 => hc (by simpa using congrArg (σ • ·) h0)
  rw [mem_fiberCenter_iff_ord_pos _ hc, mem_fiberCenter_iff_ord_pos _ hc', ord_smul_eq,
    SemilinearAut.inv_smul_def, SemilinearAut.toRingAut_ofAlgAut]
  have key : algebraMap (integralClosureAt M w) M (σ⁻¹ • c)
      = ((σ.restrictScalars K : M ≃+* M)).symm (algebraMap (integralClosureAt M w) M c) := by
    rw [show σ⁻¹ • c = galRestrict w.toValuationSubring F' M (integralClosureAt M w) σ⁻¹ c
      from rfl, algebraMap_galRestrict_apply, AlgEquiv.aut_inv]
    rfl
  rw [key]


theorem ramificationIndex_eq_of_restrict_eq {K F' M : Type*}
    [Field K] [Field F'] [Field M] [Algebra K F'] [Algebra K M]
    [Algebra F' M] [IsScalarTower K F' M] [FiniteDimensional F' M] [IsGalois F' M]
    (W W' : Place K M) (h : W'.restrict F' = W.restrict F') :
    W'.ramificationIndex (F := F') = W.ramificationIndex (F := F') := by
  obtain ⟨σ, hσ⟩ := exists_algEquiv_smul_eq_of_restrict_eq W W' h
  rw [← hσ]
  exact ramificationIndex_ofAlgAut_smul σ W

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
