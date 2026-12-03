/- A root and the degree bound identify a simple extension with its model. -/
module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section
namespace IntermediateField
open Polynomial
variable {K F E : Type*} [Field K] [Field F] [Field E] [Algebra K F] [Algebra K E]

theorem exists_model_equiv (J : IntermediateField K F) (J' : IntermediateField K E)
    (e : J ≃ₐ[K] J') (y : F) (y' : E) (hy : IsIntegral J y)
    [FiniteDimensional J' E]
    (hroot : (minpoly J y).eval₂ ((algebraMap J' E).comp e.toRingHom) y' = 0)
    (hdeg : Module.finrank J' E ≤ Module.finrank J J⟮y⟯) :
    ∃ φ : (J⟮y⟯).restrictScalars K ≃ₐ[K] E,
      (∀ a : J, φ (algebraMap J J⟮y⟯ a) = algebraMap J' E (e a)) ∧
      φ (AdjoinSimple.gen J y) = y' := by
  let σ : J →+* E := (algebraMap J' E).comp e.toRingHom
  letI : Algebra J E := σ.toAlgebra
  have hcompat : (algebraMap J E).comp e.symm.toRingHom =
      (RingEquiv.refl E).toRingHom.comp (algebraMap J' E) := by
    ext a
    change algebraMap J' E (e (e.symm a)) = algebraMap J' E a
    rw [e.apply_symm_apply]
  letI : FiniteDimensional J E :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl E) hcompat
  have hdim : Module.finrank J E = Module.finrank J' E :=
    (Algebra.finrank_eq_of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl E) hcompat).symm
  letI : FiniteDimensional J J⟮y⟯ := adjoin.finiteDimensional hy
  let L := AdjoinRoot.lift (algebraMap J E) y' hroot
  let eA := adjoinRootEquivAdjoin J hy
  let φR : J⟮y⟯ →+* E := L.comp eA.symm.toRingHom
  have hbase : ∀ a : J, φR (algebraMap J J⟮y⟯ a) = algebraMap J E a := by
    intro a
    change L (eA.symm (algebraMap J J⟮y⟯ a)) = _
    rw [AlgEquiv.commutes, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]
  have hgen : φR (AdjoinSimple.gen J y) = y' := by
    change L (eA.symm (AdjoinSimple.gen J y)) = _
    rw [adjoinRootEquivAdjoin_symm_apply_gen, AdjoinRoot.lift_root]
  let φ : J⟮y⟯ →ₐ[J] E := { toRingHom := φR, commutes' := hbase }
  have hdim' : Module.finrank J J⟮y⟯ = Module.finrank J E := by
    apply Nat.le_antisymm
    · exact φ.toLinearMap.finrank_le_finrank_of_injective φ.injective
    · rw [hdim]
      exact hdeg
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := φ.toLinearMap) hdim').mp φ.injective
  let eF := AlgEquiv.ofBijective φ ⟨φ.injective, hsurj⟩
  let eK : (J⟮y⟯).restrictScalars K ≃ₐ[K] E :=
    { eF.toRingEquiv with
      commutes' := fun c => by
        change φR (algebraMap J J⟮y⟯ (algebraMap K J c)) = algebraMap K E c
        rw [hbase]
        change algebraMap J' E (e (algebraMap K J c)) = _
        rw [AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply] }
  refine ⟨eK, ?_, ?_⟩
  · exact hbase
  · exact hgen

end IntermediateField
#print axioms IntermediateField.exists_model_equiv
