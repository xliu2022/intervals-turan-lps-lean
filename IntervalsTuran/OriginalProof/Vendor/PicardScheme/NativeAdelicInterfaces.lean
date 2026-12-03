/-
Native proofs of the exact original adelic interfaces. Every public statement
below is retained verbatim from the fixed upstream theorem card. Existing
native proofs supply the bodies; the empty-place case is treated explicitly.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.NativeRiemannRoch
public import IntervalsTuran.OriginalProof.Section2.DivisorFunctionSpaceFinite
public import IntervalsTuran.OriginalProof.Section2.AdelicWeilRankOne
@[expose] public section
p2m_native_aliases
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
namespace AlgebraicCurve.NativeAdelicInterfaces

theorem finiteDimensional_lSpace {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [hL0 : FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    (D : Divisor K F) : FiniteDimensional K ↥(LSpace D) := by
  classical
  rcases isEmpty_or_nonempty (Place K F) with hP | hP
  · letI := hP
    have hD : D = 0 := Subsingleton.elim _ _
    subst D
    exact hL0
  · letI := hP
    exact IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.finiteDimensional_lSpace D

theorem omegaSpace_finite_of_genusReached {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (D : Divisor K F) :
    Module.Finite K ↥(omegaSpace (K := K) (F := F) D) := by
  exact IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.omegaSpace_finite_of_genusReached h D

theorem adeleSpace_eq_of_genusReached {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) :
    adeleSpace K F = adeleBdd D₀ ⊔ globalSub K F := by
  exact IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.adeleSpace_eq_of_genusReached h

theorem indexOfSpecialty_eq_of_genusReached {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀) (D : Divisor K F) :
    Module.Finite K (↥(adeleSpace K F) ⧸ adeleBddPrincipal K F D) ∧
      (indexOfSpecialty D : ℤ) = (ell D : ℤ) - (Divisor.degree D + 1 - γ) := by
  exact IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.indexOfSpecialty_eq_of_genusReached h D

theorem RiemannGenusReachedAt.eq_of_ge {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] [Nonempty (Place K F)] [FiniteDimensional K ↥(LSpace (0 : Divisor K F))]
    {γ : ℤ} {D₀ : Divisor K F} (h : RiemannGenusReachedAt γ D₀)
    {D : Divisor K F} (hD : D₀ ≤ D) :
    Divisor.degree D - ell D = γ - 1 := by
  exact IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RiemannGenusReachedAt.eq_of_ge h hD

theorem one_le_deg {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F] (P : Place K F) : 1 ≤ P.deg := by
  exact IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.one_le_deg P

theorem exists_genus_riemannIndex_of_stichtenothGenusExists {K F : Type*} [Field K] [Field F] [Algebra K F] [IsCurveOver K F]
    (h : StichtenothGenusExists K F) :
    ∃ γ : ℤ, ∀ D : Divisor K F,
      Module.Finite K (↥(adeleSpace K F) ⧸ adeleBddPrincipal K F D) ∧
        (indexOfSpecialty D : ℤ) = (ell D : ℤ) - (Divisor.degree D + 1 - γ) := by
  obtain ⟨hP, hL, γ, D₀, hR⟩ := h
  letI := hP
  letI := hL
  exact ⟨γ, fun D => indexOfSpecialty_eq_of_genusReached hR D⟩

end AlgebraicCurve.NativeAdelicInterfaces

#print axioms AlgebraicCurve.NativeAdelicInterfaces.finiteDimensional_lSpace

#print axioms AlgebraicCurve.NativeAdelicInterfaces.omegaSpace_finite_of_genusReached

#print axioms AlgebraicCurve.NativeAdelicInterfaces.adeleSpace_eq_of_genusReached

#print axioms AlgebraicCurve.NativeAdelicInterfaces.indexOfSpecialty_eq_of_genusReached

#print axioms AlgebraicCurve.NativeAdelicInterfaces.RiemannGenusReachedAt.eq_of_ge

#print axioms AlgebraicCurve.NativeAdelicInterfaces.one_le_deg

#print axioms AlgebraicCurve.NativeAdelicInterfaces.exists_genus_riemannIndex_of_stichtenothGenusExists
