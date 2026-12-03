/-
The LPS kernel formula needs an even polynomial degree. The dimension can
be measured at the identity of the representing group itself.
The irreducibility argument is from the Apache-2.0 FLT source, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.FrobeniusKernelIsogeny
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_GoodReductionJacobian_RelativeGroupLaw_exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_smoothOfRelativeDimension_of_finrank_cotangentSpace_eq

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1200000
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ
universe u
namespace IntervalsTuran.OriginalProof.PicardFrobenius

theorem irreducibleSpace_of_connectedSpace (K : Type u) [Field K] [IsAlgClosed K] {G : Scheme.{u}}
    {f : G ⟶ Spec (CommRingCat.of K)} [LocallyOfFiniteType f] [QuasiCompact f] (L : RelativeGroupLaw K f)
    [ConnectedSpace G] : IrreducibleSpace G := by
  obtain ⟨G₀, i, -, hio, -, hirr, hrange, -⟩ :=
    GoodReductionJacobian.RelativeGroupLaw.exists_isOpenImmersion_irreducibleSpace_range_eq_connectedComponent_finiteIndex
      K L
  haveI := hio
  haveI := hirr
  have hsurj : Set.range i = Set.univ := by
    rw [hrange]
    exact PreconnectedSpace.connectedComponent_eq_univ _
  haveI : Epi i.base := (TopCat.epi_iff_surjective _).mpr (Set.range_eq_univ.mp hsurj)
  haveI : IsIso i := IsOpenImmersion.isIso i
  exact i.homeomorph.irreducibleSpace_iff.mp hirr

/-- The representing group has some global relative dimension, measured on
the stalk at its identity. This requires no identification with the genus of a curve. -/
theorem exists_smooth_relative_dimension {K : Type u} [Field K] [IsAlgClosed K]
    {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hA : AbelianSchemePropertyBundle K f) :
    ∃ g : ℕ, SmoothOfRelativeDimension g f := by
  haveI : Smooth f := hA.smooth
  haveI : IsProper f := hA.proper
  haveI : ConnectedSpace J := connectedSpace hA
  haveI : IrreducibleSpace J := irreducibleSpace_of_connectedSpace K L
  let e := L.one (𝟙 (Spec (CommRingCat.of K)))
  exact ⟨_, AlgebraicGeometry.smoothOfRelativeDimension_of_finrank_cotangentSpace_eq
    f e.1 e.2 _ rfl⟩

end IntervalsTuran.OriginalProof.PicardFrobenius
end
#print axioms IntervalsTuran.OriginalProof.PicardFrobenius.exists_smooth_relative_dimension
