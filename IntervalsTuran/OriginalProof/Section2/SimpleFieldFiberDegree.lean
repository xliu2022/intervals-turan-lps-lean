/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFiniteExtension
public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPlaceResidue

/-! # The degree of a finite fiber over a transcendental parameter

The actual normalized place at `x = c` on the literal simple subfield `K(x)`
has order one. Restricting places to this field therefore identifies the zeros
of `x-c` with its finite fiber. The proved ramification identity then gives the
sum of their orders, without changing the function-field carrier.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace

open IntermediateField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  [IsAlgClosed K] [CharZero K]

theorem sum_ord_sub_eq_finrank (x : F) (htr : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] (c : K) (S : Finset (Place K F))
    (hS : ∀ W, W ∈ S ↔ 0 < W.ord (x - algebraMap K F c)) :
    ∑ W ∈ S, W.ord (x - algebraMap K F c) = (Module.finrank K⟮x⟯ F : ℤ) := by
  classical
  have : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental htr inferInstance
  have : CharZero K⟮x⟯ :=
    charZero_of_injective_algebraMap (algebraMap K K⟮x⟯).injective
  have : Algebra.IsSeparable K⟮x⟯ F :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  let Q : Place K K⟮x⟯ := basePlace x htr c
  have hgen : algebraMap K⟮x⟯ F
      (IntermediateField.AdjoinSimple.gen K x - algebraMap K K⟮x⟯ c) =
      x - algebraMap K F c := by
    rw [map_sub, IntermediateField.AdjoinSimple.algebraMap_gen,
      ← IsScalarTower.algebraMap_apply]
  have hord (W : Place K F) (hW : W.restrict K⟮x⟯ = Q) :
      W.ord (x - algebraMap K F c) = (W.ramificationIndex K⟮x⟯ : ℤ) := by
    rw [← hgen, Place.ord_restrict, hW, ord_basePlace, mul_one]
  have hmem (W : Place K F) :
      W ∈ Q.fiber F ↔ 0 < W.ord (x - algebraMap K F c) := by
    rw [Place.mem_fiber]
    constructor
    · intro hW
      rw [hord W hW]
      exact_mod_cast W.ramificationIndex_pos (F := K⟮x⟯)
    · intro hW
      exact (restrict_eq_basePlace x htr W c hW).1
  have hSf : S = Q.fiber F := Finset.ext fun W => (hS W).trans (hmem W).symm
  have hsum : ∑ W ∈ Q.fiber F, (W.ramificationIndex K⟮x⟯ : ℤ) * (W.deg : ℤ) =
      (Module.finrank K⟮x⟯ F : ℤ) * (Q.deg : ℤ) :=
    FundamentalIdentity.sum_ramificationIndex_mul_deg (K := K) (F := K⟮x⟯) (F' := F) Q
  have hdeg : Q.deg = 1 := deg_basePlace x htr c
  rw [hdeg, Nat.cast_one, mul_one] at hsum
  rw [hSf, ← hsum]
  refine Finset.sum_congr rfl fun W hW => ?_
  rw [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one]
  exact hord W (Place.mem_fiber.mp hW)

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace
