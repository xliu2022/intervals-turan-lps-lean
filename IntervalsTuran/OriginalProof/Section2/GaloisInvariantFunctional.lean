/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Trace.Basic

/-! # Descent of a Galois-invariant linear functional

A characteristic-zero linear functional invariant under every automorphism of
a finite Galois extension is determined by its values on the base field. The
proof averages through the actual algebraic trace; it assumes no local trace
or residue-completion comparison.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.GaloisInvariantFunctional

variable {K E F V : Type*} [Field K] [CharZero K] [Field E] [Field F]
  [Algebra K F] [Algebra E F] [FiniteDimensional E F] [IsGalois E F]
  [AddCommGroup V] [Module K V]

theorem apply_eq_zero (T : F →ₗ[K] V)
    (hbase : ∀ x : E, T (algebraMap E F x) = 0)
    (hinvariant : ∀ σ : F ≃ₐ[E] F, ∀ x : F, T (σ x) = T x) (x : F) :
    T x = 0 := by
  classical
  have h := hbase (Algebra.trace E F x)
  rw [trace_eq_sum_automorphisms] at h
  simp only [map_sum, hinvariant, Finset.sum_const, Finset.card_univ] at h
  have hsmul : (Fintype.card (F ≃ₐ[E] F) : K) • T x = 0 := by
    simpa only [Nat.cast_smul_eq_nsmul] using h
  exact (smul_eq_zero.mp hsmul).resolve_left
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

theorem eq_zero (T : F →ₗ[K] V)
    (hbase : ∀ x : E, T (algebraMap E F x) = 0)
    (hinvariant : ∀ σ : F ≃ₐ[E] F, ∀ x : F, T (σ x) = T x) : T = 0 := by
  ext x
  exact apply_eq_zero T hbase hinvariant x

end IntervalsTuran.OriginalProof.Section2.GaloisInvariantFunctional
