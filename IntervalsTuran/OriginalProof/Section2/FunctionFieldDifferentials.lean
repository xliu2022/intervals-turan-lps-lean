/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.TranscendentalKaehlerBasis
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldFiber

/-! # Native differentials on the actual Fricke function field

The original j generates a one-element basis of the original Kähler module.
Its basis coordinate also supplies the coefficient relative to d j, without
replacing the field or its complex algebra structure.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentials

open AlgebraicCurve LevelNFunctionField FunctionFieldRamification KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldFiber

variable (N : ℕ) [NeZero N]

def jBasis : Module.Basis Unit (FunctionField N) Ω[FunctionField N⁄ℂ] :=
  TranscendentalKaehler.basis (transcendental_jField N)

@[simp]
theorem jBasis_apply : jBasis N () = D ℂ (FunctionField N) (jField N) :=
  TranscendentalKaehler.basis_apply (transcendental_jField N)

scoped instance kaehlerFree : Module.Free (FunctionField N) Ω[FunctionField N⁄ℂ] :=
  Module.Free.of_basis (jBasis N)

theorem finrank_eq_one : Module.finrank (FunctionField N) Ω[FunctionField N⁄ℂ] = 1 :=
  TranscendentalKaehler.finrank_eq_one (transcendental_jField N)

theorem kaehler_free_rank_one :
    Module.Free (FunctionField N) Ω[FunctionField N⁄ℂ] ∧
      Module.finrank (FunctionField N) Ω[FunctionField N⁄ℂ] = 1 :=
  ⟨kaehlerFree N, finrank_eq_one N⟩

theorem D_j_ne_zero : D ℂ (FunctionField N) (jField N) ≠ 0 :=
  TranscendentalKaehler.D_ne_zero (transcendental_jField N)

def jCoeff : Ω[FunctionField N⁄ℂ] →ₗ[FunctionField N] FunctionField N :=
  (Finsupp.lapply ()).comp (jBasis N).repr.toLinearMap

@[simp]
theorem jCoeff_D_j : jCoeff N (D ℂ (FunctionField N) (jField N)) = 1 := by
  change ((jBasis N).repr (D ℂ (FunctionField N) (jField N))) () = 1
  rw [← jBasis_apply N, Module.Basis.repr_self]
  simp

theorem jCoeff_smul_D_j (ω : Ω[FunctionField N⁄ℂ]) :
    jCoeff N ω • D ℂ (FunctionField N) (jField N) = ω := by
  simpa [jCoeff] using (jBasis N).sum_repr ω

theorem jCoeff_injective : Function.Injective (jCoeff N) := by
  intro ω η h
  rw [← jCoeff_smul_D_j N ω, ← jCoeff_smul_D_j N η, h]

end IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentials
