/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The parameter transport follows the verified FunctionFieldIntegralDifferentials
argument. Separability in arbitrary characteristic is supplied by the actual
order-one/Frobenius theorem, rather than the characteristic-zero instance.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceSeparatingParameter
public import IntervalsTuran.OriginalProof.Section2.PerfectConstantCurve
public import IntervalsTuran.OriginalProof.Section2.RationalParameterDifferentials
public import IntervalsTuran.OriginalProof.Section2.PlaceDifferentialCalculus

/-! # Integral local differential coefficients over perfect constants

Every order-one element is a separating parameter. Transport to its rational
function field gives an actual integral differential coefficient at the
original place. This applies in positive characteristic, including the actual
residue q-expansion fields, with no derivative-integrality premise.
-/

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.PerfectLocalDifferentials

open IntermediateField KaehlerDifferential

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [PerfectField K]
variable {x : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]

include hx

def localBasis (P : Place K F) (t : F) (ht : P.ord t = 1) :
    Module.Basis Unit F Ω[F⁄K] := by
  have htr : Transcendental K t := P.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero)
  haveI : Algebra.IsSeparable K⟮t⟯ F :=
    P.isSeparable_adjoin_of_ord_eq_one_of_finiteDimensional hx ht
  exact TranscendentalKaehler.basis htr

theorem localBasis_apply (P : Place K F) (t : F) (ht : P.ord t = 1) :
    localBasis hx P t ht () = D K F t := by
  haveI : Algebra.IsSeparable K⟮t⟯ F :=
    P.isSeparable_adjoin_of_ord_eq_one_of_finiteDimensional hx ht
  unfold localBasis
  exact TranscendentalKaehler.basis_apply _

theorem D_ne_zero_of_ord_one (P : Place K F) (t : F) (ht : P.ord t = 1) :
    D K F t ≠ 0 := by
  rw [← localBasis_apply hx P t ht]
  exact (localBasis hx P t ht).ne_zero ()

theorem dCoordGenerates (P : Place K F) : P.DCoordGenerates := by
  obtain ⟨t, ht, hd⟩ := P.exists_ord_eq_one_and_dCoord_eq
  refine ⟨?_⟩
  rw [hd]
  have hspan := (localBasis hx P t ht).span_eq
  rw [Set.range_unique] at hspan
  change Submodule.span F {localBasis hx P t ht ()} = ⊤ at hspan
  rwa [localBasis_apply] at hspan

theorem exists_integral_coefficient (P : Place K F) (t : F) (ht : P.ord t = 1)
    {f : F} (hf : f ∈ P.toValuationSubring) :
    ∃ g : F, g ∈ P.toValuationSubring ∧ D K F f = g • D K F t := by
  classical
  have htr : Transcendental K t := P.transcendental_of_ord_ne_zero (ht ▸ one_ne_zero)
  let E := IntermediateField.adjoin K ({t} : Set F)
  haveI : FiniteDimensional E F :=
    SeparatingTranscendentalOfPerfectField.finiteDimensional_adjoin_of_transcendental
      hx inferInstance htr
  haveI : Algebra.IsSeparable E F :=
    P.isSeparable_adjoin_of_ord_eq_one_of_finiteDimensional hx ht
  let e : RatFunc K ≃ₐ[K] E := RatFunc.algEquivOfTranscendental t htr
  letI : Algebra (RatFunc K) F :=
    ((algebraMap E F).comp e.toAlgHom.toRingHom).toAlgebra
  have hsq : RingHom.comp (algebraMap (RatFunc K) F) (e.symm.toRingEquiv : E →+* RatFunc K)
      = RingHom.comp (RingEquiv.refl F : F →+* F) (algebraMap E F) := by
    ext y
    show algebraMap E F (e (e.symm y)) = algebraMap E F y
    rw [e.apply_symm_apply]
  haveI : IsScalarTower K (RatFunc K) F := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap K F a = algebraMap E F (e (algebraMap K (RatFunc K) a))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  haveI : FiniteDimensional (RatFunc K) F :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hsq
  haveI : Algebra.IsSeparable (RatFunc K) F :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hsq
  have hXt : algebraMap (RatFunc K) F RatFunc.X = t :=
    RatFunc.algEquivOfTranscendental_X t htr
  have ht' : P.ord (algebraMap (RatFunc K) F RatFunc.X) = 1 := by
    rw [hXt]
    exact ht
  obtain ⟨g, hg, hDf⟩ :=
    Place.LocalDifferential.exists_integral_differential_coefficient P rfl ht' hf
  rw [hXt] at hDf
  exact ⟨g, hg, hDf⟩

theorem differentialCoeff_D_mem (P : Place K F)
    {f : F} (hf : f ∈ P.toValuationSubring) :
    P.differentialCoeff (D K F f) ∈ P.toValuationSubring := by
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  haveI : P.DCoordGenerates := dCoordGenerates hx P
  obtain ⟨g, hg, hDf⟩ := exists_integral_coefficient hx P P.uniformizer P.ord_uniformizer hf
  rw [P.differentialCoeff_unique (show D K F f = g • P.dCoord from hDf)]
  exact hg

theorem ordDifferential_D_nonneg (P : Place K F)
    {f : F} (hf : f ∈ P.toValuationSubring) :
    0 ≤ P.ordDifferential (D K F f) :=
  P.ord_nonneg_of_mem (differentialCoeff_D_mem hx P hf)

theorem ordDifferential_D_nonneg_of_ord_nonneg (P : Place K F)
    {f : F} (hf : 0 ≤ P.ord f) :
    0 ≤ P.ordDifferential (D K F f) := by
  apply ordDifferential_D_nonneg hx P
  rcases eq_or_ne f 0 with rfl | hf0
  · exact P.toValuationSubring.zero_mem
  · exact P.mem_of_ord_nonneg hf0 hf

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.PerfectLocalDifferentials
