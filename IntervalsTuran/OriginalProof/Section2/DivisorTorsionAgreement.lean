/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurvePicard

/-! # Agreement on actual torsion divisor classes

Two maps into a divisor group which agree on generators of the principal
divisors agree on every divisor representing a torsion Picard class. This
uses the torsion-freeness of the target divisor group and does not require
divisibility of an entire Picard group.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Divisor

variable {K F L E : Type*} [Field K] [Field F] [Algebra K F]
  [Field L] [Field E] [Algebra L E]

theorem hom_eq_of_agree_on_principal_generators_of_torsion
    (S : Set (Divisor K F))
    (hgen : principal (K := K) (F := F) ≤ AddSubgroup.closure S)
    (Φ Ψ : Divisor K F →+ Divisor L E)
    (hagree : ∀ D ∈ S, Φ D = Ψ D)
    (D : degZero (K := K) (F := F))
    (n : ℕ) (hn : n ≠ 0) (hD : n • Pic0.mk D = 0) :
    Φ (D : Divisor K F) = Ψ D := by
  classical
  let δ : Divisor K F →+ Divisor L E := Φ - Ψ
  have hδ : ∀ E ∈ principal (K := K) (F := F), δ E = 0 := by
    intro E hE
    have hE' := hgen hE
    clear hE
    induction hE' using AddSubgroup.closure_induction with
    | mem E hE => exact sub_eq_zero.mpr (hagree E hE)
    | zero => exact map_zero δ
    | add E E' _ _ hE hE' => rw [map_add, hE, hE', add_zero]
    | neg E _ hE => rw [map_neg, hE, neg_zero]
  have hnD : (n • (D : Divisor K F)).IsPrincipal := by
    apply (Pic0.mk_eq_zero_iff (n • D)).mp
    change Pic0.mkHom (n • D) = 0
    rw [map_nsmul]
    exact hD
  have hzero : n • δ (D : Divisor K F) = 0 := by
    rw [← map_nsmul]
    exact hδ _ hnD
  have hδD : δ (D : Divisor K F) = 0 := by
    ext v
    have hv := congrArg (fun Z : Divisor L E => Z v) hzero
    simp only [Finsupp.smul_apply, Finsupp.zero_apply, nsmul_eq_mul] at hv
    exact (mul_eq_zero.mp hv).resolve_left (by exact_mod_cast hn)
  exact sub_eq_zero.mp hδD

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Divisor
