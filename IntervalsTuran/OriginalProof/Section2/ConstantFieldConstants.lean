/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.DivisorFunctionSpaceFinite
public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPlace
public import IntervalsTuran.OriginalProof.Section2.PlaceRamificationSum

/-! # Constant functions from the proved degree bound

The existing degree-one-place bound gives `dim L(0) ≤ 1`. Since the constants
already contain the nonzero vector `1`, every everywhere regular function is
constant. A finite separable function field has a place by the existing
ramification sum; this supplies the characteristic-zero application below.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem exists_place_of_finite_transcendental [CharZero K] (j : F)
    (hj : Transcendental K j)
    [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F] :
    Nonempty (Place K F) := by
  let E := IntermediateField.adjoin K ({j} : Set F)
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap K E).injective
  have : Algebra.IsSeparable E F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let v : Place K E := SimpleFieldPlace.basePlace j hj 0
  have hs := Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver (F' := F) v
  have hpos : 0 < Module.finrank E F := Module.finrank_pos
  have hne : (v.fiberOver F).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h] at hs
    simp only [Finset.sum_empty] at hs
    omega
  obtain ⟨w, _⟩ := hne
  exact ⟨w⟩

theorem constantsAreBase_of_nonempty [IsAlgClosed K] [IsCurveOver K F]
    [Nonempty (Place K F)] : ConstantsAreBase K F := by
  let P : Place K F := Classical.choice inferInstance
  have := IsCurveOver.finiteResidue P
  obtain ⟨hfinite, hbound⟩ := finite_and_ell_bound_of_place P
    (IsCurveOver.deg_eq_one_of_isAlgClosed P) (0 : Divisor K F)
  have : Module.Finite K (LSpace (0 : Divisor K F)) := hfinite
  let oneL : LSpace (0 : Divisor K F) := ⟨1, one_mem_lSpace_zero⟩
  have hone : oneL ≠ 0 := fun h => one_ne_zero (congrArg Subtype.val h)
  have : Nontrivial (LSpace (0 : Divisor K F)) := ⟨⟨oneL, 0, hone⟩⟩
  have hpos : 0 < Module.finrank K (LSpace (0 : Divisor K F)) := Module.finrank_pos
  have hdim : Module.finrank K (LSpace (0 : Divisor K F)) = 1 := by
    simp only [map_zero, zero_add, Int.toNat_one] at hbound
    exact Nat.le_antisymm hbound hpos
  ext f
  constructor
  · intro hf
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' oneL hone).mp hdim ⟨f, hf⟩
    refine ⟨c, ?_⟩
    simpa [oneL, Algebra.smul_def] using congrArg Subtype.val hc
  · rintro ⟨c, rfl⟩
    exact algebraMap_mem_lSpace_zero c

theorem Place.mem_range_algebraMap_of_forall_ord_eq_zero_of_isAlgClosed
    [IsAlgClosed K] [CharZero K] [IsCurveOver K F] (j : F)
    (hj : Transcendental K j)
    [FiniteDimensional (IntermediateField.adjoin K ({j} : Set F)) F]
    {x : F} (hx : ∀ v : Place K F, v.ord x = 0) :
    x ∈ (algebraMap K F).range := by
  have := exists_place_of_finite_transcendental j hj
  have hmem : x ∈ LSpace (0 : Divisor K F) :=
    mem_lSpace_iff_ord.mpr (Or.inr fun v => by simp [hx v])
  rw [constantsAreBase_of_nonempty] at hmem
  exact hmem

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
