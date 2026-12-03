/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Section2.LevelOneJHauptmodul
public import Mathlib.RingTheory.Algebraic.Basic

/-!
# Polynomial evaluation at the actual modular j function

Surjectivity of the actual function `j = E₄³ / Δ` makes polynomial evaluation
at `j` injective. The same `j` is therefore transcendental both in the function
algebra and in every complex subalgebra of functions that contains it.

This is an authored integration of the verified analytic supplier with Mathlib
polynomial and algebraic-element lemmas. It does not construct a level-N ring
or its fraction field, or assume any geometric dimension formula.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane
open IntervalsTuran.OriginalProof.Section2.AnalyticJBasic

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AnalyticJAlgebra

theorem aeval_j_apply (p : Polynomial ℂ) (τ : ℍ) :
    (Polynomial.aeval j p) τ = p.eval (j τ) :=
  Polynomial.aeval_pi_apply₂ j p τ

theorem aeval_j_injective :
    Function.Injective (Polynomial.aeval j : Polynomial ℂ →ₐ[ℂ] (ℍ → ℂ)) := by
  intro p q h
  apply Polynomial.funext
  intro z
  obtain ⟨τ, rfl⟩ := LevelOneJHauptmodul.j_surjective z
  simpa only [aeval_j_apply] using congrFun h τ

theorem transcendental_j : Transcendental ℂ j :=
  transcendental_iff_injective.mpr aeval_j_injective

theorem coe_aeval_j_subalgebra (A : Subalgebra ℂ (ℍ → ℂ)) (hj : j ∈ A)
    (p : Polynomial ℂ) (τ : ℍ) :
    ((Polynomial.aeval (⟨j, hj⟩ : A) p : A) : ℍ → ℂ) τ = p.eval (j τ) := by
  change (A.val (Polynomial.aeval (⟨j, hj⟩ : A) p)) τ = _
  rw [← Polynomial.aeval_algHom_apply]
  exact aeval_j_apply p τ

theorem transcendental_j_subalgebra (A : Subalgebra ℂ (ℍ → ℂ)) (hj : j ∈ A) :
    Transcendental ℂ (⟨j, hj⟩ : A) :=
  Subalgebra.transcendental_iff_transcendental_val.mpr transcendental_j

end IntervalsTuran.OriginalProof.Section2.AnalyticJAlgebra
