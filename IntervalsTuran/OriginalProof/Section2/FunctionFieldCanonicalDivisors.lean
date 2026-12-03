/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.CanonicalDivisors
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialSupport
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldDifferentialCoordinates

/-! # Canonical divisors of the actual Fricke function field

The proved support of native dj and the original principal-divisor support
give a divisor for every nonzero native differential. Scaling changes that
divisor by the principal divisor of the scalar, so its degree is independent
of the nonzero differential. No numerical canonical degree or genus identity
is used or concluded.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDivisors

open AlgebraicCurve LevelNFunctionField FunctionFieldDifferentials KaehlerDifferential
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldDifferentialCoordinates

variable (N : ℕ) [NeZero N]

theorem jCoeff_ne_zero {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) : jCoeff N ω ≠ 0 := by
  intro h
  apply hω
  have hrep := jCoeff_smul_D_j N ω
  rw [h, zero_smul] at hrep
  exact hrep.symm

theorem finite_support {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    {P : Place ℂ (FunctionField N) | P.ordDifferential ω ≠ 0}.Finite := by
  classical
  have ha := jCoeff_ne_zero N hω
  apply ((FunctionFieldCurve.finite_support N (jCoeff N ω)).union
    (FunctionFieldDifferentialSupport.finite_support_D_j N)).subset
  intro P hP
  change P.ord (jCoeff N ω) ≠ 0 ∨
    P.ordDifferential (D ℂ (FunctionField N) (jField N)) ≠ 0
  by_cases h₁ : P.ord (jCoeff N ω) = 0
  · refine Or.inr ?_
    intro h₂
    apply hP
    rw [← jCoeff_smul_D_j N ω,
      FunctionFieldDifferentialCoordinates.ordDifferential_smul N P ha (D_j_ne_zero N),
      h₁, h₂, add_zero]
  · exact Or.inl h₁

scoped instance canonicalDivisors :
    HasCanonicalDivisor (K := ℂ) (F := FunctionField N) :=
  hasCanonicalDivisor_iff_finite_support.mpr fun _ hω => finite_support N hω

def differentialDivisor {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    Divisor ℂ (FunctionField N) :=
  differentialDivisorOfFiniteSupport ω (finite_support N hω)

@[simp]
theorem differentialDivisor_apply {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0)
    (P : Place ℂ (FunctionField N)) :
    differentialDivisor N hω P = P.ordDifferential ω := rfl

theorem canonicalDivisorOf_eq {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    canonicalDivisorOf hω = differentialDivisor N hω := by
  ext P
  rw [canonicalDivisorOf_apply, differentialDivisor_apply]

theorem differentialDivisor_smul {a : FunctionField N} (ha : a ≠ 0)
    {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    differentialDivisor N (smul_ne_zero ha hω) =
      FunctionFieldCurve.principalDivisor N a + differentialDivisor N hω := by
  ext P
  simp only [differentialDivisor_apply, Finsupp.add_apply,
    FunctionFieldCurve.principalDivisor_apply]
  exact FunctionFieldDifferentialCoordinates.ordDifferential_smul N P ha hω

theorem differentialDivisor_degree_smul {a : FunctionField N} (ha : a ≠ 0)
    {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    Divisor.degree (differentialDivisor N (smul_ne_zero ha hω)) =
      Divisor.degree (differentialDivisor N hω) := by
  rw [differentialDivisor_smul N ha hω, map_add,
    FunctionFieldCurve.principalDivisor_degree, zero_add]

theorem differentialDivisor_eq_principal_add_j {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    differentialDivisor N hω =
      FunctionFieldCurve.principalDivisor N (jCoeff N ω) +
        differentialDivisor N (D_j_ne_zero N) := by
  simpa only [jCoeff_smul_D_j] using
    differentialDivisor_smul N (jCoeff_ne_zero N hω) (D_j_ne_zero N)

theorem differentialDivisor_degree_eq_j {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    Divisor.degree (differentialDivisor N hω) =
      Divisor.degree (differentialDivisor N (D_j_ne_zero N)) := by
  rw [differentialDivisor_eq_principal_add_j, map_add,
    FunctionFieldCurve.principalDivisor_degree, zero_add]

theorem exists_principal_translation {ω η : Ω[FunctionField N⁄ℂ]}
    (hω : ω ≠ 0) (hη : η ≠ 0) :
    ∃ a : FunctionField N, a ≠ 0 ∧ differentialDivisor N hω =
      FunctionFieldCurve.principalDivisor N a + differentialDivisor N hη := by
  let a := jCoeff N ω / jCoeff N η
  have ha : a ≠ 0 := div_ne_zero (jCoeff_ne_zero N hω) (jCoeff_ne_zero N hη)
  have hmul : a * jCoeff N η = jCoeff N ω := div_mul_cancel₀ _ (jCoeff_ne_zero N hη)
  have heq : a • η = ω := by
    calc
      a • η = a • (jCoeff N η • D ℂ (FunctionField N) (jField N)) :=
        congrArg (fun ξ : Ω[FunctionField N⁄ℂ] => a • ξ) (jCoeff_smul_D_j N η).symm
      _ = (a * jCoeff N η) • D ℂ (FunctionField N) (jField N) := (mul_smul _ _ _).symm
      _ = ω := by rw [hmul, jCoeff_smul_D_j]
  refine ⟨a, ha, ?_⟩
  simpa only [heq] using differentialDivisor_smul N ha hη

theorem differentialDivisor_degree_eq {ω η : Ω[FunctionField N⁄ℂ]}
    (hω : ω ≠ 0) (hη : η ≠ 0) :
    Divisor.degree (differentialDivisor N hω) =
      Divisor.degree (differentialDivisor N hη) :=
  (differentialDivisor_degree_eq_j N hω).trans (differentialDivisor_degree_eq_j N hη).symm

theorem differentialDivisor_nonneg_iff_regular {ω : Ω[FunctionField N⁄ℂ]} (hω : ω ≠ 0) :
    0 ≤ differentialDivisor N hω ↔ ω ∈ regularDifferentials ℂ (FunctionField N) := by
  change (∀ P : Place ℂ (FunctionField N), 0 ≤ differentialDivisor N hω P) ↔ _
  simp only [differentialDivisor_apply]
  exact (FunctionFieldDifferentialCoordinates.mem_regularDifferentials_iff_ord_nonneg N ω).symm

end IntervalsTuran.OriginalProof.Section2.FunctionFieldCanonicalDivisors
