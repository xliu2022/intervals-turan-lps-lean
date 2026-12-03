/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PrimaryKernelResultantExtension

@[expose] public section
set_option autoImplicit false
noncomputable section

open Polynomial

namespace IntervalsTuran.OriginalProof.Section2.RationalKernelPrimaryCounts

/-- Rational geometric counts for prime-to-characteristic constant terms
give finite exact primary kernel counts for every monic test polynomial. -/
theorem finite_and_card_eq_of_rational_kernel_counts
    {M : Type} [AddCommGroup M] (T : M →+ M) (R : Type*) [Field R]
    (P : ℤ[X]) (hP : P.Monic)
    (hkernel : ∀ G : ℤ[X], G.Monic → ((G.coeff 0 : ℤ) : R) ≠ 0 →
      Finite (aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ∧
      (Nat.card (aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
        (G.map (Int.castRingHom ℚ)).resultant (P.map (Int.castRingHom ℚ)))
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : R) ≠ 0)
    (G : ℤ[X]) (hG : G.Monic) (hres : G.resultant P ≠ 0) :
    Finite (AddCommGroup.primaryComponent
      (aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ℓ) ∧
    Nat.card (AddCommGroup.primaryComponent
      (aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ℓ) =
      ℓ ^ ((G.resultant P).natAbs.factorization ℓ) := by
  have hcount : ∀ H : ℤ[X], H.Monic → ((H.coeff 0 : ℤ) : R) ≠ 0 →
      (H.resultant P ≠ 0 →
        Nat.card (aeval (R := ℤ) T.toIntLinearMap H).toAddMonoidHom.ker =
          (H.resultant P).natAbs) ∧
      (H.resultant P = 0 →
        ¬ Finite (aeval (R := ℤ) T.toIntLinearMap H).toAddMonoidHom.ker) := by
    intro H hH hH0
    obtain ⟨hfin, hcard⟩ := hkernel H hH hH0
    rw [hH.natDegree_map, hP.natDegree_map, resultant_map_map, eq_intCast] at hcard
    have hz : (Nat.card (aeval (R := ℤ) T.toIntLinearMap H).toAddMonoidHom.ker : ℤ) =
        H.resultant P := by exact_mod_cast hcard
    constructor
    · intro _
      rw [← hz, Int.natAbs_natCast]
    · intro hzero _
      letI := hfin
      have hz0 : Nat.card (aeval (R := ℤ) T.toIntLinearMap H).toAddMonoidHom.ker = 0 := by
        exact_mod_cast hz.trans hzero
      exact Nat.card_pos.ne' hz0
  have hc := (AddCommGroup.natCard_primaryComponent_ker_aeval_of_forall_natCard_ker_aeval_eq_natAbs_resultant
    T P hP R hcount G hG ℓ hℓ).1 hres
  refine ⟨Nat.finite_of_card_ne_zero ?_, hc⟩
  rw [hc]
  exact pow_ne_zero _ (Fact.out : ℓ.Prime).ne_zero

end IntervalsTuran.OriginalProof.Section2.RationalKernelPrimaryCounts

#print axioms IntervalsTuran.OriginalProof.Section2.RationalKernelPrimaryCounts.finite_and_card_eq_of_rational_kernel_counts
