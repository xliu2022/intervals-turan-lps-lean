/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The rational-parameter transport is adapted from the fixed source
S_AlgebraicCurve_Place_ord_diffCoeff_D_nonneg_of_isSeparable.
Complete source, statements and exact adaptations are retained in
external-audit/adapter-v0.20/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.RationalParameterDifferentials
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldParameterFinite
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialCoordinates

/-! # Integral local derivative coefficients in the actual Fricke field

Every order-one parameter gives integral coefficients for the derivatives of
elements of the original place valuation ring. The original chosen coordinate
therefore has integral differentialCoeff, with no new algebraicity, finiteness,
separability or nonzero-derivative premise.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldIntegralDifferentials

open AlgebraicCurve LevelNFunctionField FunctionFieldLocalDifferentials
open FunctionFieldParameterFinite KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates

variable (N : ℕ) [NeZero N]

theorem exists_integral_coefficient (P : Place ℂ (FunctionField N))
    (π : FunctionField N) (hπ : P.ord π = 1)
    {f : FunctionField N} (hf : f ∈ P.toValuationSubring) :
    ∃ g : FunctionField N, g ∈ P.toValuationSubring ∧
      D ℂ (FunctionField N) f = g • D ℂ (FunctionField N) π := by
  classical
  have htr : Transcendental ℂ π :=
    transcendental_of_ord_ne_zero N P π (by rw [hπ]; exact one_ne_zero)
  let E := IntermediateField.adjoin ℂ ({π} : Set (FunctionField N))
  let e : RatFunc ℂ ≃ₐ[ℂ] E := RatFunc.algEquivOfTranscendental π htr
  let : Algebra (RatFunc ℂ) E := e.toAlgHom.toRingHom.toAlgebra
  let : Algebra (RatFunc ℂ) (FunctionField N) :=
    ((algebraMap E (FunctionField N)).comp e.toAlgHom.toRingHom).toAlgebra
  have : IsScalarTower (RatFunc ℂ) E (FunctionField N) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℂ (RatFunc ℂ) (FunctionField N) :=
    IsScalarTower.of_algebraMap_eq fun c => by
      show algebraMap ℂ (FunctionField N) c =
        algebraMap E (FunctionField N) (e (algebraMap ℂ (RatFunc ℂ) c))
      rw [AlgEquiv.commutes]
      exact IsScalarTower.algebraMap_apply ℂ E (FunctionField N) c
  have : Module.Finite (RatFunc ℂ) E :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc ℂ) E) e.surjective
  have : FiniteDimensional E (FunctionField N) :=
    finiteDimensional_adjoin_of_transcendental N π htr
  have : FiniteDimensional (RatFunc ℂ) (FunctionField N) :=
    Module.Finite.trans E (FunctionField N)
  have : Algebra.IsAlgebraic (RatFunc ℂ) (FunctionField N) :=
    Algebra.IsAlgebraic.of_finite _ _
  have : CharZero (RatFunc ℂ) :=
    charZero_of_injective_algebraMap (algebraMap ℂ (RatFunc ℂ)).injective
  have : PerfectField (RatFunc ℂ) := PerfectField.ofCharZero
  have : Algebra.IsSeparable (RatFunc ℂ) (FunctionField N) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hXπ : algebraMap (RatFunc ℂ) (FunctionField N) RatFunc.X = π :=
    RatFunc.algEquivOfTranscendental_X π htr
  have hπ' : P.ord (algebraMap (RatFunc ℂ) (FunctionField N) RatFunc.X) = 1 := by
    rw [hXπ]
    exact hπ
  obtain ⟨g, hg, hDf⟩ :=
    Place.LocalDifferential.exists_integral_differential_coefficient P rfl hπ' hf
  rw [hXπ] at hDf
  exact ⟨g, hg, hDf⟩

theorem differentialCoeff_D_mem (P : Place ℂ (FunctionField N))
    {f : FunctionField N} (hf : f ∈ P.toValuationSubring) :
    P.differentialCoeff (D ℂ (FunctionField N) f) ∈ P.toValuationSubring := by
  obtain ⟨g, hg, hDf⟩ := exists_integral_coefficient N P P.uniformizer P.ord_uniformizer hf
  rw [P.differentialCoeff_unique (show D ℂ (FunctionField N) f = g • P.dCoord from hDf)]
  exact hg

theorem ord_differentialCoeff_D_nonneg (P : Place ℂ (FunctionField N))
    {f : FunctionField N} (hf : f ∈ P.toValuationSubring) :
    0 ≤ P.ord (P.differentialCoeff (D ℂ (FunctionField N) f)) :=
  P.ord_nonneg_of_mem (differentialCoeff_D_mem N P hf)

theorem ordDifferential_D_nonneg (P : Place ℂ (FunctionField N))
    {f : FunctionField N} (hf : f ∈ P.toValuationSubring) :
    0 ≤ P.ordDifferential (D ℂ (FunctionField N) f) :=
  ord_differentialCoeff_D_nonneg N P hf

theorem ordDifferential_D_nonneg_of_ord_nonneg (P : Place ℂ (FunctionField N))
    {f : FunctionField N} (hf : 0 ≤ P.ord f) :
    0 ≤ P.ordDifferential (D ℂ (FunctionField N) f) := by
  apply ordDifferential_D_nonneg N P
  rcases eq_or_ne f 0 with rfl | hf0
  · exact P.toValuationSubring.zero_mem
  · exact P.mem_of_ord_nonneg hf0 hf

end IntervalsTuran.OriginalProof.Section2.FunctionFieldIntegralDifferentials
