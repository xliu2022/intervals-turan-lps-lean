/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
The restriction theorem is a selected source port. The normalized-order and
ramification-index invariance lemmas are authored integrations of the existing
place action. Complete sources and provenance are in external-audit/adapter-v0.17/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceRestriction
public import IntervalsTuran.OriginalProof.Section2.PlaceAction

/-!
# Restriction and ramification under base-field automorphisms

The existing semilinear action of an algebra automorphism preserves restriction
to its base field. The normalized order on elements from that field, and hence
the positive-value set defining the ramification index, are unchanged.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped Pointwise

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place

theorem restrict_ofAlgAut_smul {K F' M : Type*} [Field K] [Field F'] [Field M]
    [Algebra K F'] [Algebra K M] [Algebra F' M] [IsScalarTower K F' M]
    [Algebra.IsIntegral F' M] (σ : M ≃ₐ[F'] M) (W : Place K M) :
    (SemilinearAut.ofAlgAut (σ.restrictScalars K) • W).restrict F' = W.restrict F' := by
  refine Place.ext ?_
  ext x
  rw [restrict_toValuationSubring, restrict_toValuationSubring, ValuationSubring.mem_comap,
    ValuationSubring.mem_comap, SemilinearAut.smul_toValuationSubring,
    ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, SemilinearAut.inv_smul_def,
    SemilinearAut.toRingAut_ofAlgAut]
  change ((σ.restrictScalars K : M ≃+* M).symm (algebraMap F' M x)) ∈ _ ↔ _
  have : ((σ.restrictScalars K : M ≃+* M).symm (algebraMap F' M x)) = algebraMap F' M x := by
    rw [RingEquiv.symm_apply_eq]
    exact (σ.commutes x).symm
  rw [this]

theorem ord_algebraMap_ofAlgAut_smul {K F' M : Type*} [Field K] [Field F'] [Field M]
    [Algebra K F'] [Algebra K M] [Algebra F' M] [IsScalarTower K F' M]
    (σ : M ≃ₐ[F'] M) (W : Place K M) (a : F') :
    (SemilinearAut.ofAlgAut (σ.restrictScalars K) • W).ord (algebraMap F' M a) =
      W.ord (algebraMap F' M a) := by
  have h := SemilinearAut.ord_smul
    (SemilinearAut.ofAlgAut (σ.restrictScalars K)) W (algebraMap F' M a)
  change (SemilinearAut.ofAlgAut (σ.restrictScalars K) • W).ord
    (σ (algebraMap F' M a)) = W.ord (algebraMap F' M a) at h
  rwa [σ.commutes] at h

theorem ramificationIndex_ofAlgAut_smul {K F' M : Type*} [Field K] [Field F'] [Field M]
    [Algebra K F'] [Algebra K M] [Algebra F' M] [IsScalarTower K F' M]
    (σ : M ≃ₐ[F'] M) (W : Place K M) :
    (SemilinearAut.ofAlgAut (σ.restrictScalars K) • W).ramificationIndex (F := F') =
      W.ramificationIndex (F := F') := by
  simp only [ramificationIndex, ord_algebraMap_ofAlgAut_smul]

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place
