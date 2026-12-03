/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Vendor.TianyiTate.TateModule
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# Finite free Tate modules from the same period-lattice comparison

An actual linear equivalence from the compatible-sequence Tate module to
the scalar extension of an integer lattice transports a lattice basis to
a Tate basis. The finite free structure therefore follows from the same
comparison used to identify the Hecke characteristic polynomial.

Actual intertwining with an integer lattice endomorphism implies conjugacy
to its scalar extension and the corresponding characteristic-polynomial
identity. No characteristic-polynomial identity or finite free structure
on the Tate module is an input. Empty lattice bases are included.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.HeckePeriodLattice

open Module
open scoped TensorProduct

variable (r : ℕ) [Fact r.Prime]
  {M : Type} [AddCommGroup M]
  {Λ I : Type*} [AddCommGroup Λ] [Module ℤ Λ]

/-- The actual period comparison transports the scalar-extended integer
basis to a basis of the actual compatible-sequence Tate module. -/
def tateBasisOfPeriodLattice (b : Basis I ℤ Λ)
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ) :
    Basis I ℤ_[r] (TateModule r M) :=
  (Algebra.TensorProduct.basis ℤ_[r] b).map e.symm

/-- A finite integer period-lattice basis and its actual Tate comparison
already imply both finite generation and freeness of the Tate module. -/
theorem tate_finite_and_free_of_period_lattice [Finite I] (b : Basis I ℤ Λ)
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ) :
    Module.Finite ℤ_[r] (TateModule r M) ∧ Module.Free ℤ_[r] (TateModule r M) :=
  ⟨Module.Finite.of_basis (tateBasisOfPeriodLattice r b e),
    Module.Free.of_basis (tateBasisOfPeriodLattice r b e)⟩

/-- Pointwise equivariance of the actual comparison implies conjugacy of
the actual Tate operator and the scalar-extended lattice operator. -/
theorem conj_tate_eq_baseChange
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ)
    (T : Module.End ℤ_[r] (TateModule r M)) (τ : Module.End ℤ Λ)
    (hinter : ∀ x, e (T x) = τ.baseChange ℤ_[r] (e x)) :
    e.conj T = τ.baseChange ℤ_[r] := by
  apply LinearMap.ext
  intro y
  rw [LinearEquiv.conj_apply_apply, hinter, LinearEquiv.apply_symm_apply]

/-- The integer lattice characteristic polynomial maps to that of the
actual Tate action. All finite free instances are constructed from `b`
and `e`; conjugacy is proved from the supplied actual intertwining. -/
theorem charpoly_tate_eq_map_of_period_lattice [Finite I] (b : Basis I ℤ Λ)
    (e : TateModule r M ≃ₗ[ℤ_[r]] ℤ_[r] ⊗[ℤ] Λ)
    (T : Module.End ℤ_[r] (TateModule r M)) (τ : Module.End ℤ Λ)
    (hinter : ∀ x, e (T x) = τ.baseChange ℤ_[r] (e x)) :
    letI := Module.Free.of_basis b
    letI := Module.Finite.of_basis b
    letI := Module.Free.of_basis (tateBasisOfPeriodLattice r b e)
    letI := Module.Finite.of_basis (tateBasisOfPeriodLattice r b e)
    T.charpoly = τ.charpoly.map (algebraMap ℤ ℤ_[r]) := by
  let := Module.Free.of_basis b
  let := Module.Finite.of_basis b
  let := Module.Free.of_basis (tateBasisOfPeriodLattice r b e)
  let := Module.Finite.of_basis (tateBasisOfPeriodLattice r b e)
  rw [← LinearEquiv.charpoly_conj e, conj_tate_eq_baseChange r e T τ hinter,
    LinearMap.charpoly_baseChange]

end IntervalsTuran.OriginalProof.Section2.HeckePeriodLattice
