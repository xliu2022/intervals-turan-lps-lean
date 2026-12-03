/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GaloisDivisorDescent

/-! # Degree preservation in the actual geometric constant extension

Each native closed place splits into exactly its residue degree many geometric
places. The true unramifiedness and residue degree one identify the degree of
its pullback. Additivity then proves the degree formula for every divisor.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable {k K F₀ F : Type*} [Field k] [PerfectField k] [Field K] [IsAlgClosed K]
  [Field F₀] [Field F] [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
  [Algebra k K] [Algebra k F] [IsScalarTower k K F] [IsScalarTower k F₀ F]
  [Algebra.IsAlgebraic k K] [Algebra.IsIntegral F₀ F]
  [IsCurveOver k F₀] [IsCurveOver K F]

theorem constantFieldDegreeFormula_of_geometric_constantExtension
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (hLD : ∀ (n : ℕ) (f : Fin n → F₀) (c : Fin n → K), LinearIndependent k f →
      ∑ i, algebraMap K F (c i) * algebraMap F₀ F (f i) = 0 → ∀ i, c i = 0) :
    ConstantFieldDegreeFormula k K F₀ F := by
  classical
  haveI : Algebra.IsSeparable k K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hconst := GaloisDivisorDescent.hconst_of_hLD hLD
  have hgen' := GaloisDivisorDescent.adjoin_range_eq_top (K := K) hgen
  have he : ∀ W : Place K F, (W.forgetConstants (K := k)).ramificationIndex F₀ = 1 :=
    fun W => Place.ramificationIndex_forgetConstants_eq_one_of_isConstantFieldExtension
      hgen' hconst W
  have hcard : ∀ v : Place k F₀, (Place.fiberConstants K F v).card = v.deg := by
    intro v
    have hset : {W : Place K F | W.toValuationSubring.comap (algebraMap F₀ F)
        = v.toValuationSubring} = (Place.fiberConstants K F v : Set (Place K F)) := by
      ext W
      simp only [Set.mem_setOf_eq, Finset.mem_coe, Place.mem_fiberConstants]
      exact ⟨fun h => Place.ext h, fun h => congrArg Place.toValuationSubring h⟩
    have h := (Place.natCard_setOf_comap_eq_eq_deg_of_linearDisjoint hfg hgen hLD v).2.1
    rwa [hset, Nat.card_coe_set_eq, Set.ncard_coe_finset] at h
  constructor
  intro D
  induction D using Finsupp.induction with
  | zero => simp
  | single_add v n D _ _ ih =>
    rw [map_add, map_add, map_add, ih]
    congr 1
    rw [Divisor.pullbackConstants_single, map_sum, Divisor.degree_single]
    simp only [Divisor.degree_single, he, Nat.cast_one, mul_one,
      IsCurveOver.deg_eq_one_of_isAlgClosed]
    rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_comm]

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
