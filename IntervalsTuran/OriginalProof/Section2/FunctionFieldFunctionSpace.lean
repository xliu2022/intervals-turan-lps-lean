/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.DivisorFunctionSpaceFinite
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCurve

/-! # Finite divisor spaces and constants on the actual Fricke field

The actual point over i has a one-dimensional complex residue field. Repeated
evaluation at this place, together with principal-divisor degree zero, supplies
finite dimensionality of every original divisor function space. In degree
zero the dimension bound identifies all everywhere regular functions with
the original embedded constants.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldFunctionSpace

open AlgebraicCurve LevelNFunctionField
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve

variable (N : ℕ) [NeZero N]

theorem finiteDimensional_lSpace (D : Divisor ℂ (FunctionField N)) :
    Module.Finite ℂ (LSpace D) := by
  let P := FunctionFieldPlaces.pointPlace N UpperHalfPlane.I
  let := FunctionFieldGlobalResidue.finiteResidue N P
  exact finiteDimensional_lSpace_of_place P (FunctionFieldGlobalResidue.deg_eq_one N P) D

scoped instance lSpaceFinite (D : Divisor ℂ (FunctionField N)) :
    Module.Finite ℂ (LSpace D) := finiteDimensional_lSpace N D

theorem ell_le_degree_add_one {D : Divisor ℂ (FunctionField N)}
    (hD : 0 ≤ Divisor.degree D) : (ell D : ℤ) ≤ Divisor.degree D + 1 := by
  let P := FunctionFieldPlaces.pointPlace N UpperHalfPlane.I
  let := FunctionFieldGlobalResidue.finiteResidue N P
  exact ell_le_degree_add_one_of_place P (FunctionFieldGlobalResidue.deg_eq_one N P) hD

theorem constantsAreBase : ConstantsAreBase ℂ (FunctionField N) := by
  have hle : LinearMap.range (Algebra.linearMap ℂ (FunctionField N)) ≤
      LSpace (0 : Divisor ℂ (FunctionField N)) := by
    rintro _ ⟨c, rfl⟩
    exact algebraMap_mem_lSpace_zero c
  apply (Submodule.eq_of_le_of_finrank_le hle ?_).symm
  rw [LinearMap.finrank_range_of_inj (f := Algebra.linearMap ℂ (FunctionField N))
    (algebraMap ℂ (FunctionField N)).injective, Module.finrank_self]
  have h := ell_le_degree_add_one N (D := 0) (by simp)
  simp only [map_zero, zero_add] at h
  exact_mod_cast h

theorem ell_zero_eq_one : ell (0 : Divisor ℂ (FunctionField N)) = 1 :=
  ell_zero_eq_one_of_constantsAreBase (constantsAreBase N)

theorem mem_lSpace_zero_iff (f : FunctionField N) :
    f ∈ LSpace (0 : Divisor ℂ (FunctionField N)) ↔
      ∃ c : ℂ, f = algebraMap ℂ (FunctionField N) c := by
  rw [constantsAreBase N, LinearMap.mem_range]
  simp only [Algebra.linearMap_apply, eq_comm]

end IntervalsTuran.OriginalProof.Section2.FunctionFieldFunctionSpace
