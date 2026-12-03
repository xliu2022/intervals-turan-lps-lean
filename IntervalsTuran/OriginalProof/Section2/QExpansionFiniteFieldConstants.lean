/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PerfectWeilRiemannRoch
public import IntervalsTuran.OriginalProof.Section2.LaurentFieldAlgebra
public import IntervalsTuran.OriginalProof.Section2.QExpansionFunctionField

/-! # Actual constants and Riemann–Roch for q-expansion fields

The finite-dimensional space L(0) is closed under multiplication. Its
elements are therefore algebraic over the base field. In a Laurent series
field every such element is an actual constant, in any characteristic. This
proves the constant-field hypothesis used by Riemann–Roch for the original
q-expansion fields, including finite constants.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntermediateField
open scoped MatrixGroups

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

def regularFunctionAlgebra : Subalgebra K F where
  carrier := (LSpace (0 : Divisor K F) : Set F)
  zero_mem' := (LSpace 0).zero_mem
  one_mem' := one_mem_lSpace_zero
  add_mem' := (LSpace 0).add_mem
  mul_mem' := fun {f g} hf hg => by
    change f * g ∈ LSpace (0 : Divisor K F)
    simpa only [add_zero] using
      (SeparablePoleBasis.mul_mem_lSpace_add (K := K) (D := 0) (E := 0) hf hg)
  algebraMap_mem' := algebraMap_mem_lSpace_zero

theorem isAlgebraic_of_mem_lSpace_zero
    [Module.Finite K (LSpace (0 : Divisor K F))] {f : F}
    (hf : f ∈ LSpace (0 : Divisor K F)) : IsAlgebraic K f := by
  let A : Subalgebra K F := regularFunctionAlgebra
  let e : A →ₗ[K] LSpace (0 : Divisor K F) :=
    { toFun := fun x => ⟨x.1, x.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := fun _ _ h => Subtype.ext (congrArg Subtype.val h)
  have : Module.Finite K A := Module.Finite.of_injective e he
  have hi : IsIntegral K (⟨f, hf⟩ : A) := IsIntegral.of_finite K _
  exact (hi.map A.val).isAlgebraic

theorem constantsAreBase_laurentField_of_finite_lSpace_zero
    {K : Type*} [Field K] (E : IntermediateField K (LaurentSeries K))
    [Module.Finite K (LSpace (0 : Divisor K E))] : ConstantsAreBase K E := by
  ext f
  constructor
  · intro hf
    have halg : IsAlgebraic K f := isAlgebraic_of_mem_lSpace_zero hf
    have hLaurent : IsAlgebraic K (f : LaurentSeries K) := halg.algHom E.val
    obtain ⟨c, hc⟩ :=
      IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESAlg.eq_C_of_isAlgebraic hLaurent
    refine ⟨c, Subtype.ext ?_⟩
    change algebraMap K (LaurentSeries K) c = (f : LaurentSeries K)
    rw [ModularCurve.algebraMap_laurentSeries_eq_single]
    exact hc.symm
  · rintro ⟨c, rfl⟩
    exact algebraMap_mem_lSpace_zero c

theorem constantsAreBase_laurentField_of_exists_transcendental
    {K : Type*} [Field K] [PerfectField K] (E : IntermediateField K (LaurentSeries K))
    (hfg : ∃ x : E, Transcendental K x ∧ FiniteDimensional K⟮x⟯ E) :
    ConstantsAreBase K E := by
  obtain ⟨x, hx, hfin⟩ := hfg
  have := hfin
  obtain ⟨_, hL0, _, _, _⟩ := stichtenothGenusExists_of_perfectField_of_transcendental x hx
  have := hL0
  exact constantsAreBase_laurentField_of_finite_lSpace_zero E

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve.QExpWeilTorsion

open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable (K : Type*) [Field K] [PerfectField K] (Γ : Subgroup SL(2, ℤ))

variable (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
  FiniteDimensional K⟮x⟯ (qExpFunctionFieldC K Γ))

include hfg

theorem constantsAreBase_qExpFunctionFieldC :
    ConstantsAreBase K (qExpFunctionFieldC K Γ) :=
  constantsAreBase_laurentField_of_exists_transcendental (qExpFunctionFieldC K Γ) hfg

theorem exists_weilCanonical_riemannRoch_qExpFunctionFieldC :
    ∃ W : Divisor K (qExpFunctionFieldC K Γ), ∀ D : Divisor K (qExpFunctionFieldC K Γ),
      (ell D : ℤ) - (ell (W - D) : ℤ) =
        Divisor.degree D + 1 - (genusFF K (qExpFunctionFieldC K Γ) : ℤ) :=
  exists_weilCanonical_riemannRoch_of_perfectField_of_exists_transcendental hfg
    (constantsAreBase_qExpFunctionFieldC K Γ hfg)

end ModularCurve.QExpWeilTorsion
