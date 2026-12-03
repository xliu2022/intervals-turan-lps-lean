/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Original divisor class groups from the pinned upstream Def_AlgebraicCurve_DivisorClassGroup,
reused on the project's existing discrete places and finite-support divisors.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDivisors
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs

/-! # Genuine divisor class groups

The degree-zero Picard group is the original quotient of degree-zero
finite-support divisors by actual principal divisors. A principal divisor is
specified by the orders of one nonzero element of the same function field.
No period quotient or assumed comparison enters this construction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable (K F : Type*) [Field K] [Field F] [Algebra K F]

namespace Divisor

variable {K F}

def degZero : AddSubgroup (Divisor K F) := degree.ker

theorem mem_degZero {D : Divisor K F} : D ∈ degZero (K := K) (F := F) ↔ degree D = 0 :=
  Iff.rfl

def IsPrincipal (D : Divisor K F) : Prop := ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F, D v = v.ord f

def principal : AddSubgroup (Divisor K F) where
  carrier := {D | IsPrincipal D}
  zero_mem' := ⟨1, one_ne_zero, fun v => by simp⟩
  add_mem' := by
    rintro D E ⟨f, hf, hD⟩ ⟨g, hg, hE⟩
    exact ⟨f * g, mul_ne_zero hf hg, fun v => by
      rw [Finsupp.add_apply, hD v, hE v, v.ord_mul hf hg]⟩
  neg_mem' := by
    rintro D ⟨f, hf, hD⟩
    exact ⟨f⁻¹, inv_ne_zero hf, fun v => by
      rw [Finsupp.neg_apply, hD v, v.ord_inv]⟩

theorem mem_principal {D : Divisor K F} :
    D ∈ principal (K := K) (F := F) ↔ IsPrincipal D := Iff.rfl

end Divisor

abbrev Pic : Type _ := Divisor K F ⧸ Divisor.principal (K := K) (F := F)

abbrev Pic0 : Type _ :=
  Divisor.degZero (K := K) (F := F) ⧸
    (Divisor.principal (K := K) (F := F)).addSubgroupOf (Divisor.degZero (K := K) (F := F))

namespace Pic0

variable {K F}

def mk (D : Divisor.degZero (K := K) (F := F)) : Pic0 K F := QuotientAddGroup.mk D

theorem mk_surjective : Function.Surjective (mk (K := K) (F := F)) :=
  QuotientAddGroup.mk_surjective

@[simp]
theorem mk_add (D E : Divisor.degZero (K := K) (F := F)) : mk (D + E) = mk D + mk E := rfl

@[simp]
theorem mk_zero : mk (0 : Divisor.degZero (K := K) (F := F)) = 0 := rfl

variable (K F) in

def torsion (n : ℕ) : AddSubgroup (Pic0 K F) :=
  (Submodule.torsionBy ℤ (Pic0 K F) (n : ℤ)).toAddSubgroup

theorem mem_torsion {n : ℕ} {x : Pic0 K F} : x ∈ torsion K F n ↔ (n : ℤ) • x = 0 :=
  Submodule.mem_torsionBy_iff _ _

end Pic0

namespace Divisor

variable {K F}

/-- The actual principal-divisor property places every principal divisor in degree zero. -/
theorem principal_le_degZero [HasPrincipalDivisors K F] :
    principal (K := K) (F := F) ≤ degZero (K := K) (F := F) := by
  rintro D ⟨f, hf, hD⟩
  obtain ⟨E, hE, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf
  have hDE : D = E := Finsupp.ext fun v => (hD v).trans (hE v).symm
  exact mem_degZero.mpr (hDE ▸ hdeg)

end Divisor

namespace Pic0

variable {K F}

/-- A degree-zero class vanishes exactly when its divisor is principal. -/
theorem mk_eq_zero_iff (D : Divisor.degZero (K := K) (F := F)) :
    mk D = 0 ↔ (D : Divisor K F).IsPrincipal := by
  change QuotientAddGroup.mk D = 0 ↔ _
  rw [QuotientAddGroup.eq_zero_iff]
  rfl

/-- Equality of divisor classes is precisely a principal difference. -/
theorem mk_eq_mk_iff (D E : Divisor.degZero (K := K) (F := F)) :
    mk D = mk E ↔ ((D : Divisor K F) - (E : Divisor K F)).IsPrincipal := by
  rw [← sub_eq_zero]
  change mk (D - E) = 0 ↔ _
  exact mk_eq_zero_iff (D - E)

/-- The quotient projection, as the actual additive map on degree-zero divisors. -/
def mkHom : Divisor.degZero (K := K) (F := F) →+ Pic0 K F :=
  QuotientAddGroup.mk'
    ((Divisor.principal (K := K) (F := F)).addSubgroupOf
      (Divisor.degZero (K := K) (F := F)))

@[simp]
theorem mkHom_apply (D : Divisor.degZero (K := K) (F := F)) : mkHom D = mk D := rfl

end Pic0

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
