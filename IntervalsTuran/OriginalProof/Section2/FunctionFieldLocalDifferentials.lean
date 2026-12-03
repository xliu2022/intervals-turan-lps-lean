/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentials
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect

/-! # Native differentials of local parameters in the actual Fricke field

The original j is a transcendence basis of the original complex function field.
Every transcendental element is therefore a separating parameter. An element of
nonzero place order cannot be a complex constant, so a uniformizer supplies a
one-element basis whose vector is its native Kähler differential.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldLocalDifferentials

open AlgebraicCurve LevelNFunctionField FunctionFieldRamification KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldFiber

variable (N : ℕ) [NeZero N]

theorem j_isTranscendenceBasis :
    IsTranscendenceBasis ℂ (fun _ : Unit => jField N) := by
  have hi : AlgebraicIndependent ℂ (fun _ : Unit => jField N) :=
    algebraicIndependent_unique_type_iff.mpr (transcendental_jField N)
  apply hi.isTranscendenceBasis_iff_isAlgebraic.mpr
  let : FiniteDimensional
      (IntermediateField.adjoin ℂ ({jField N} : Set (FunctionField N)))
      (FunctionField N) := LevelNFixedField.functionFieldFiniteDimensional N
  have ha : Algebra.IsAlgebraic
      (IntermediateField.adjoin ℂ ({jField N} : Set (FunctionField N)))
      (FunctionField N) := Algebra.IsAlgebraic.of_finite _ _
  rw [Set.range_const]
  exact IntermediateField.isAlgebraic_adjoin_iff_top.mp ha

theorem isAlgebraic_adjoin_of_transcendental (f : FunctionField N)
    (hf : Transcendental ℂ f) :
    Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({f} : Set (FunctionField N)))
      (FunctionField N) := by
  have hi : AlgebraicIndependent ℂ (fun _ : Unit => f) :=
    algebraicIndependent_unique_type_iff.mpr hf
  have hb := hi.isTranscendenceBasis_of_trdeg_le_of_finite
    (j_isTranscendenceBasis N).cardinalMk_eq_trdeg.symm.le
  have ha := hb.isAlgebraic_field
  rw [Set.range_const] at ha
  exact ha

theorem isSeparable_adjoin_of_transcendental (f : FunctionField N)
    (hf : Transcendental ℂ f) :
    Algebra.IsSeparable (IntermediateField.adjoin ℂ ({f} : Set (FunctionField N)))
      (FunctionField N) := by
  let : Algebra.IsAlgebraic
      (IntermediateField.adjoin ℂ ({f} : Set (FunctionField N))) (FunctionField N) :=
    isAlgebraic_adjoin_of_transcendental N f hf
  let : CharZero (IntermediateField.adjoin ℂ ({f} : Set (FunctionField N))) :=
    charZero_of_injective_algebraMap
      (algebraMap ℂ (IntermediateField.adjoin ℂ ({f} : Set (FunctionField N)))).injective
  let : PerfectField (IntermediateField.adjoin ℂ ({f} : Set (FunctionField N))) :=
    PerfectField.ofCharZero
  exact Algebra.IsAlgebraic.isSeparable_of_perfectField

theorem transcendental_of_ord_ne_zero (P : Place ℂ (FunctionField N))
    (f : FunctionField N) (hf : P.ord f ≠ 0) : Transcendental ℂ f := by
  intro ha
  have hA : Algebra.IsAlgebraic ℂ
      (IntermediateField.adjoin ℂ ({f} : Set (FunctionField N))) :=
    IntermediateField.isAlgebraic_adjoin_simple ha.isIntegral
  let : Algebra.IsIntegral ℂ
      (IntermediateField.adjoin ℂ ({f} : Set (FunctionField N))) :=
    Algebra.isAlgebraic_iff_isIntegral.mp hA
  obtain ⟨c, hc⟩ :=
    (IsAlgClosed.algebraMap_bijective_of_isIntegral
      (k := ℂ) (K := IntermediateField.adjoin ℂ ({f} : Set (FunctionField N)))).2
      (IntermediateField.AdjoinSimple.gen ℂ f)
  have hc' : algebraMap ℂ (FunctionField N) c = f := congrArg Subtype.val hc
  exact hf (by rw [← hc', P.ord_algebraMap])

/-- The basis vector is the differential of the supplied uniformizer itself. -/
def localBasis (P : Place ℂ (FunctionField N)) (π : FunctionField N)
    (hπ : P.ord π = 1) : Module.Basis Unit (FunctionField N) Ω[FunctionField N⁄ℂ] := by
  have ht := transcendental_of_ord_ne_zero N P π (by omega)
  letI : Algebra.IsSeparable
      (IntermediateField.adjoin ℂ ({π} : Set (FunctionField N))) (FunctionField N) :=
    isSeparable_adjoin_of_transcendental N π ht
  exact TranscendentalKaehler.basis ht

@[simp]
theorem localBasis_apply (P : Place ℂ (FunctionField N)) (π : FunctionField N)
    (hπ : P.ord π = 1) : localBasis N P π hπ () = D ℂ (FunctionField N) π := by
  have ht := transcendental_of_ord_ne_zero N P π (by omega)
  let : Algebra.IsSeparable
      (IntermediateField.adjoin ℂ ({π} : Set (FunctionField N))) (FunctionField N) :=
    isSeparable_adjoin_of_transcendental N π ht
  exact TranscendentalKaehler.basis_apply ht

theorem D_ne_zero_of_ord_one (P : Place ℂ (FunctionField N)) (π : FunctionField N)
    (hπ : P.ord π = 1) : D ℂ (FunctionField N) π ≠ 0 := by
  simpa only [localBasis_apply] using (localBasis N P π hπ).ne_zero ()

end IntervalsTuran.OriginalProof.Section2.FunctionFieldLocalDifferentials
