/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

This is an authored integration of the actual Fricke holomorphy supplier,
the holomorphic identity-theorem domain result, and the shared j transcendence
theorem. See external-audit/adapter-v0.14/leveln-function-field/ for provenance.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeHolomorphy
public import IntervalsTuran.OriginalProof.Section2.HolomorphicModularFunctions
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The actual level-N Fricke function field

For every nonzero level, the actual Fricke generators are holomorphic. The
identity theorem therefore makes their generated function ring a domain, so
its canonical fraction ring is a field. The embedded shared j function remains
transcendental over the complex numbers, with injective polynomial evaluation.

No holomorphy, domain, or transcendence assumption is supplied by a caller.
No finite-degree, Galois, fixed-field, or geometric dimension statement is made.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane
open scoped Manifold

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LevelNFunctionField

open LevelNFunctionRing

theorem generators_mdifferentiable (N : ℕ) [NeZero N] :
    ∀ f ∈ generators N, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := by
  rintro f (rfl | ⟨v, hv, rfl⟩)
  · exact HolomorphicModularFunctions.poleBounded_j.1
  · exact FrickeHolomorphy.mdifferentiable_fricke hv

theorem ring_le_HolFn (N : ℕ) [NeZero N] :
    ring N ≤ HolomorphicModularFunctions.HolFn :=
  Algebra.adjoin_le (generators_mdifferentiable N)

theorem ring_mdifferentiable (N : ℕ) [NeZero N] (f : ring N) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (f : ℍ → ℂ) :=
  ring_le_HolFn N f.property

scoped instance ringIsDomain (N : ℕ) [NeZero N] : IsDomain (ring N) :=
  HolomorphicModularFunctions.isDomain_adjoin_of_mdifferentiable
    (generators_mdifferentiable N)

abbrev FunctionField (N : ℕ) := FractionRing (ring N)

theorem ring_algebraMap_injective (N : ℕ) [NeZero N] :
    Function.Injective (algebraMap (ring N) (FunctionField N)) :=
  IsFractionRing.injective (ring N) (FunctionField N)

def jField (N : ℕ) [NeZero N] : FunctionField N :=
  algebraMap (ring N) (FunctionField N) (jGen N)

@[simp] theorem algebraMap_jGen (N : ℕ) [NeZero N] :
    algebraMap (ring N) (FunctionField N) (jGen N) = jField N := rfl

theorem transcendental_jField (N : ℕ) [NeZero N] : Transcendental ℂ (jField N) :=
  (transcendental_algebraMap_iff (ring_algebraMap_injective N)).mpr
    (transcendental_jGen N)

theorem aeval_jField_injective (N : ℕ) [NeZero N] :
    Function.Injective
      (Polynomial.aeval (jField N) : Polynomial ℂ →ₐ[ℂ] FunctionField N) :=
  transcendental_iff_injective.mp (transcendental_jField N)

end IntervalsTuran.OriginalProof.Section2.LevelNFunctionField
