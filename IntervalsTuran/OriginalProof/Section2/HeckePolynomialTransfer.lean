/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Polynomial.Tower

@[expose] public section

/-!
# Transferring annihilating polynomials between coefficient fields

The arithmetic route to the LPS bound compares a cusp Hecke characteristic
polynomial with the square of an integer polynomial realized on a Tate module.
An annihilating polynomial obtained on the Tate side need not be evaluated
through a field embedding into `ℂ`.

This file proves the algebraic transfer instead.  In characteristic zero, the
root inclusion `roots(Q) ⊆ roots(R)` is certified by `Q ∣ Q.derivative * R`.
The certificate descends through an injective coefficient map when `Q` is
monic, and then ascends to any other characteristic-zero field.  We derive
that certificate from actual annihilation of a finite-dimensional linear map.

No modular curve, Frobenius purity, or LPS spectral input is assumed to have
been constructed here.  These lemmas close only the indicated algebraic
transfer once the arithmetic objects and annihilator have been supplied.
-/

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.HeckePolynomialTransfer

open Polynomial Module

section LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Every characteristic root is a root of any annihilating polynomial. -/
theorem isRoot_of_charpoly_of_aeval_eq_zero
    (T : Module.End K V) (R : K[X]) (hR : aeval T R = 0)
    {z : K} (hz : T.charpoly.IsRoot z) : R.IsRoot z := by
  exact (Module.End.isRoot_of_hasEigenvalue
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly T z).mpr hz)).dvd
      (minpoly.dvd K T hR)

/-- A characteristic-zero annihilator gives a polynomial divisibility
certificate over the original field, without assuming that it is algebraically
closed or that the linear map is semisimple. -/
theorem charpoly_dvd_derivative_mul_of_aeval_eq_zero [CharZero K]
    (T : Module.End K V) (R : K[X]) (hR : aeval T R = 0) :
    T.charpoly ∣ T.charpoly.derivative * R := by
  let L := AlgebraicClosure K
  have hR' : aeval (T.baseChange L) (R.map (algebraMap K L)) = 0 := by
    rw [aeval_map_algebraMap]
    change aeval ((Module.End.baseChangeHom K L V) T) R = 0
    rw [aeval_algHom_apply, hR, map_zero]
  have hd : (T.baseChange L).charpoly ∣
      (T.baseChange L).charpoly.derivative * R.map (algebraMap K L) :=
    (Polynomial.isRoot_of_isRoot_iff_dvd_derivative_mul
      (LinearMap.charpoly_monic _).ne_zero).mp
        (fun z hz => isRoot_of_charpoly_of_aeval_eq_zero _ _ hR' hz)
  apply (Polynomial.map_dvd_map' (algebraMap K L)).mp
  simpa only [LinearMap.charpoly_baseChange, derivative_map, Polynomial.map_mul] using hd

end LinearMap

section CoefficientTransfer

variable {S K E V : Type*} [CommRing S] [Field K] [CharZero K]
  [Field E] [CharZero E] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Descend an annihilator through a monic characteristic-polynomial model,
then transfer its roots to another characteristic-zero coefficient field.

Only the coefficient map `S → K` must be injective.  In particular, this
does not require an embedding of `K` into `E`. -/
theorem isRoot_of_charpoly_eq_map_of_aeval_map_eq_zero
    (f : S →+* K) (hf : Function.Injective f) (g : S →+* E)
    (Q R : S[X]) (hQ : Q.Monic) (T : Module.End K V)
    (hchar : T.charpoly = Q.map f)
    (hR : aeval T (R.map f) = 0)
    {z : E} (hz : (Q.map g).IsRoot z) : (R.map g).IsRoot z := by
  have hdK := charpoly_dvd_derivative_mul_of_aeval_eq_zero T (R.map f) hR
  rw [hchar, derivative_map] at hdK
  have hdS : Q ∣ Q.derivative * R :=
    (Polynomial.map_dvd_map f hf hQ).mp (by simpa only [Polynomial.map_mul] using hdK)
  have hdE : Q.map g ∣ (Q.map g).derivative * R.map g := by
    simpa only [Polynomial.map_mul, derivative_map] using Polynomial.map_dvd g hdS
  exact Polynomial.isRoot_of_isRoot_of_dvd_derivative_mul
    (hQ.map g).ne_zero hdE hz

/-- The square comparison appearing in the cusp/Tate characteristic-polynomial
theorem has the same root-transfer consequence, including zero-dimensional
spaces.  No cancellation of a dimension or nonzero eigenvector is needed. -/
theorem isRoot_of_charpoly_eq_map_sq_of_aeval_map_eq_zero
    (f : S →+* K) (hf : Function.Injective f) (g : S →+* E)
    (Q R : S[X]) (hQ : Q.Monic) (T : Module.End K V)
    (hchar : T.charpoly = (Q ^ 2).map f)
    (hR : aeval T (R.map f) = 0)
    {z : E} (hz : (Q.map g).IsRoot z) : (R.map g).IsRoot z := by
  apply isRoot_of_charpoly_eq_map_of_aeval_map_eq_zero
    f hf g (Q ^ 2) R (hQ.pow 2) T hchar hR
  rw [Polynomial.map_pow, Polynomial.IsRoot.def, Polynomial.eval_pow]
  rw [show (Q.map g).eval z = 0 from hz, zero_pow (by decide : (2 : ℕ) ≠ 0)]

end CoefficientTransfer

end IntervalsTuran.OriginalProof.Section2.HeckePolynomialTransfer
