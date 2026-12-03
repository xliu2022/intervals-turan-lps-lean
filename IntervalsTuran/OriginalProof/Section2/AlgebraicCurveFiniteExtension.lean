/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The finite-extension norm identity, genuine place restriction, and native
Kähler basis used below are proved in the imported project modules.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurvePushforwardNorm
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveStructure
public import IntervalsTuran.OriginalProof.Section2.PlaceFiniteSupport
public import IntervalsTuran.OriginalProof.Section2.PlaceResidueExtension
public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPrincipalDivisors
public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPlaceFiniteResidue
public import IntervalsTuran.OriginalProof.Section2.TranscendentalKaehlerBasis

/-! # Genuine curve structure for finite extensions of simple function fields

The actual norm formula and finite support supply principal divisors in every
finite separable extension of a field with principal divisors. For algebraically
closed constants, the simple field already has principal divisors. Residue-field
finiteness and the native Kähler basis then supply the original `IsCurveOver`
structure on the specified extension field. In characteristic zero, no separate
separability hypothesis is needed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

open IntermediateField

/-- Principal divisors ascend through a finite separable extension, using the
actual norm and actual residue-degree-weighted divisor pushforward. -/
theorem hasPrincipalDivisors_of_finiteDimensional_of_isSeparable
    {K F F' : Type*} [Field K] [Field F] [Field F']
    [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
    [FiniteDimensional F F'] [Algebra.IsSeparable F F'] [HasPrincipalDivisors K F] :
    HasPrincipalDivisors K F' := by
  refine ⟨fun f hf => ?_⟩
  have hfinite : {w : Place K F' | w.ord f ≠ 0}.Finite :=
    finite_setOf_ord_ne_zero_of_finiteDimensional (F := F)
      (fun g _ => finite_setOf_ord_ne_zero_of_hasPrincipalDivisors g) hf
  let D : Divisor K F' := divisorOfFiniteSupport f hfinite
  obtain ⟨E, hE, hdegE⟩ := HasPrincipalDivisors.exists_divisor (K := K)
    (Algebra.norm F f) (Algebra.norm_ne_zero_iff.mpr hf)
  have hpush : Divisor.pushforward F D = E :=
    Divisor.pushforward_eq_of_normFormula Divisor.pushforwardNormFormula_of_isSeparable
      hf (fun _ => rfl) hE
  refine ⟨D, fun _ => rfl, ?_⟩
  rw [← Divisor.degree_pushforward (F := F) D, hpush, hdegE]

/-- A finite separable extension of a genuine simple function field over
algebraically closed constants has the original curve structure. -/
theorem isCurveOver_of_isAlgClosed_of_separating_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
    {x : F} (htr : Transcendental K x) (hfd : FiniteDimensional K⟮x⟯ F)
    (hsep : Algebra.IsSeparable K⟮x⟯ F) : IsCurveOver K F := by
  have := hfd
  have := hsep
  have : HasPrincipalDivisors K K⟮x⟯ := SimpleFieldPlace.hasPrincipalDivisors x htr
  refine
    { toHasPrincipalDivisors :=
        hasPrincipalDivisors_of_finiteDimensional_of_isSeparable (F := K⟮x⟯)
      finiteResidue := ?_
      kaehler_free_rank_one :=
        ⟨TranscendentalKaehler.free htr, TranscendentalKaehler.finrank_eq_one htr⟩ }
  intro v
  have : Module.Finite K (v.restrict K⟮x⟯).ResidueField :=
    SimpleFieldPlace.finite_residueField x htr (v.restrict K⟮x⟯)
  exact Place.finite_residueField_over_constants (F := K⟮x⟯) v

/-- The actual finite-transcendental carrier over algebraically closed
characteristic-zero constants supplies its own curve structure. -/
theorem isCurveOver_of_isAlgClosed_of_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    {x : F} (htr : Transcendental K x) (hfd : FiniteDimensional K⟮x⟯ F) :
    IsCurveOver K F := by
  have := hfd
  have : CharZero K⟮x⟯ :=
    charZero_of_injective_algebraMap (algebraMap K K⟮x⟯).injective
  have hsep : Algebra.IsSeparable K⟮x⟯ F :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  exact isCurveOver_of_isAlgClosed_of_separating_transcendental htr hfd hsep

/-- Existential finite-generation form used by the original q-expansion and
Laurent-base-change field construction. -/
theorem isCurveOver_of_isAlgClosed_of_exists_transcendental
    {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K] [CharZero K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) :
    IsCurveOver K F := by
  obtain ⟨x, hx, hfin⟩ := hfg
  exact isCurveOver_of_isAlgClosed_of_transcendental hx hfin

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
