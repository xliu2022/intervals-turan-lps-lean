/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.SimpleFieldPlaceResidue
public import IntervalsTuran.OriginalProof.Section2.PlaceResidueTransport
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Finite residue fields at every place of the actual simple function field

A place containing t is recovered from its center on K[t]. Its residue field
is the quotient by a maximal ideal, so Zariski's lemma gives finiteness over K.
The other case uses the inverse-t chart on the same intermediate field.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open IsDedekindDomain
open scoped IntermediateField.algebraAdjoinAdjoin

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace

variable {K F : Type*} [Field K] [Field F] [Algebra K F] (t : F)

theorem finite_residueField_of_gen_mem
    (Q : Place K (IntermediateField.adjoin K ({t} : Set F)))
    (ht : IntermediateField.AdjoinSimple.gen K t ∈ Q.toValuationSubring) :
    Module.Finite K Q.ResidueField := by
  let A := Algebra.adjoin K ({t} : Set F)
  let hw := forall_algebraMap_mem t Q ht
  let v := Place.centerHeightOneSpectrum A Q hw
  let : v.asIdeal.IsMaximal := IsPrime.to_maximal_ideal v.ne_bot
  let : Algebra.FiniteType K A := Algebra.FiniteType.adjoin_of_finite (Set.finite_singleton t)
  let : Field (A ⧸ v.asIdeal) := Ideal.Quotient.field _
  let : Module.Finite K (A ⧸ v.asIdeal) :=
    finite_of_finite_type_of_isJacobsonRing K (A ⧸ v.asIdeal)
  have hQ : Q = Place.ofHeightOneSpectrum (K := K) v := by
    apply Place.ext
    exact (Q.toValuationSubring_eq_of_forall_mem hw).trans
      (HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring
        (K := IntermediateField.adjoin K ({t} : Set F)) v)
  rw [hQ]
  exact (Place.residueFieldEquivQuotient (K := K)
    (F := IntermediateField.adjoin K ({t} : Set F)) v).symm.toLinearEquiv.finiteDimensional

set_option maxHeartbeats 6400000 in
theorem finite_residueField (htr : Transcendental K t)
    (Q : Place K (IntermediateField.adjoin K ({t} : Set F))) :
    Module.Finite K Q.ResidueField := by
  by_cases h : 0 ≤ Q.ord (IntermediateField.AdjoinSimple.gen K t)
  · apply finite_residueField_of_gen_mem t Q
    exact Q.mem_of_ord_nonneg (fun h0 => htr.ne_zero (congrArg Subtype.val h0)) h
  · have hE : IntermediateField.adjoin K ({t⁻¹} : Set F) =
        IntermediateField.adjoin K ({t} : Set F) := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        exact IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self K t)
      · rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
        have hi := IntermediateField.inv_mem _
          (IntermediateField.mem_adjoin_simple_self K t⁻¹)
        rwa [inv_inv] at hi
    let Q' := Q.transportField hE.symm
    have hgen : Q'.ord (IntermediateField.AdjoinSimple.gen K t⁻¹) =
        -Q.ord (IntermediateField.AdjoinSimple.gen K t) := by
      rw [Place.ord_transportField hE.symm Q
        (IntermediateField.AdjoinSimple.gen K t)⁻¹
        (IntermediateField.AdjoinSimple.gen K t⁻¹) rfl, Place.ord_inv]
    let : Module.Finite K Q'.ResidueField := finite_residueField_of_gen_mem t⁻¹ Q'
      (Q'.mem_of_ord_nonneg
        (fun h0 => inv_ne_zero htr.ne_zero (congrArg Subtype.val h0)) (by omega))
    exact (Place.residueFieldEquiv_transportField hE.symm Q).toLinearEquiv.finiteDimensional

theorem finiteResidue (htr : Transcendental K t)
    (Q : Place K (IntermediateField.adjoin K ({t} : Set F))) : Q.FiniteResidue :=
  ⟨finite_residueField t htr Q⟩

def residueEquivConstants [IsAlgClosed K] (htr : Transcendental K t)
    (Q : Place K (IntermediateField.adjoin K ({t} : Set F))) : Q.ResidueField ≃ₐ[K] K := by
  letI := finite_residueField t htr Q
  letI := Algebra.IsIntegral.of_finite K Q.ResidueField
  exact (AlgEquiv.ofBijective (Algebra.ofId K Q.ResidueField)
    (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := K) (K := Q.ResidueField))).symm

theorem deg_eq_one [IsAlgClosed K] (htr : Transcendental K t)
    (Q : Place K (IntermediateField.adjoin K ({t} : Set F))) : Q.deg = 1 := by
  simpa [Place.deg] using (residueEquivConstants t htr Q).toLinearEquiv.finrank_eq

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.SimpleFieldPlace
