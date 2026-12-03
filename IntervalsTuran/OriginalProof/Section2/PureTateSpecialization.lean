/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PurePolynomialZeroFactor
public import IntervalsTuran.OriginalProof.Section2.PrimaryKernelSpecialization
public import IntervalsTuran.OriginalProof.Section2.RationalKernelPrimaryCounts

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

open Polynomial

namespace IntervalsTuran.OriginalProof.Section2.PureTateSpecialization

/-- Pure cyclic point counts and the rational geometric kernel polynomial
annihilate an invertible source Tate action. Only injectivity on primary
torsion is needed: no residual Tate rank or genus comparison is assumed. -/
theorem aeval_eq_zero_of_geometric_kernel_counts
    {M N : Type} [AddCommGroup M] [AddCommGroup N]
    (R : Type*) [Field R] (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : R) ≠ 0)
    (f : M →+ N) (α : M →+ M) (β : N →+ N)
    (hf : ∀ n : ℕ, Set.InjOn f {x : M | ℓ ^ n • x = 0})
    (hcomm : ∀ n : ℕ, ∀ x : M, ℓ ^ n • x = 0 → f (α x) = β (f x))
    (r : ℕ) (b : Module.Basis (Fin r) ℤ_[ℓ] (TateModule ℓ M))
    (hcard : ∀ n : ℕ, Nat.card (Submodule.torsionBy ℤ M ((ℓ ^ n : ℕ) : ℤ)) = (ℓ ^ n) ^ r)
    (hunit : IsUnit (TateModule.rep ℓ M (Module.End ℤ M) α.toIntLinearMap))
    (Q : ℚ[X]) (P : ℤ[X]) (hQ : Q.Monic) (hP : P.Monic)
    (hQeven : Even Q.natDegree) (hPeven : Even P.natDegree)
    (c : ℝ) (hc : 1 < c)
    (hpure : ∀ z ∈ (P.map (Int.castRingHom ℂ)).roots, ‖z‖ = c)
    (hgeometry : ∀ G : ℤ[X], G.Monic → ((G.coeff 0 : ℤ) : R) ≠ 0 →
      Finite (aeval (R := ℤ) β.toIntLinearMap G).toAddMonoidHom.ker ∧
      (Nat.card (aeval (R := ℤ) β.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
        (G.map (Int.castRingHom ℚ)).resultant Q)
    (hcycles : ∀ n : ℕ, 0 < n →
      (X ^ n - 1 : ℤ[X]).resultant P = Nat.card (Function.fixedPoints (⇑β)^[n])) :
    aeval (TateModule.rep ℓ M (Module.End ℤ M) α.toIntLinearMap)
      (P.map (Int.castRingHom ℤ_[ℓ])) = 0 := by
  obtain ⟨k, hQeq⟩ := PurePolynomialZeroFactor.exists_zero_factor_of_kernel_counts
    β R Q P hQ hP hQeven hPeven c hc hpure hgeometry hcycles
  let S : ℤ[X] := X ^ k * P
  have hS : S.Monic := (monic_X.pow k).mul hP
  have hgeometryS : ∀ G : ℤ[X], G.Monic → ((G.coeff 0 : ℤ) : R) ≠ 0 →
      Finite (aeval (R := ℤ) β.toIntLinearMap G).toAddMonoidHom.ker ∧
      (Nat.card (aeval (R := ℤ) β.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
        (G.map (Int.castRingHom ℚ)).resultant (S.map (Int.castRingHom ℚ)) := by
    intro G hG hG0
    exact hQeq ▸ hgeometry G hG hG0
  have hbound : ∀ G : ℤ[X], G.Monic → G.resultant S ≠ 0 →
      Finite (AddCommGroup.primaryComponent
        (aeval (R := ℤ) α.toIntLinearMap G).toAddMonoidHom.ker ℓ) ∧
      Nat.card (AddCommGroup.primaryComponent
        (aeval (R := ℤ) α.toIntLinearMap G).toAddMonoidHom.ker ℓ) ≤
        ℓ ^ ((G.resultant S).natAbs.factorization ℓ) := by
    intro G hG hres
    obtain ⟨hfin, hcount⟩ :=
      RationalKernelPrimaryCounts.finite_and_card_eq_of_rational_kernel_counts
        β R S hS hgeometryS ℓ hℓ G hG hres
    letI := hfin
    obtain ⟨hfinM, hle⟩ :=
      PrimaryKernelSpecialization.finite_and_card_le_of_residual_kernel
        ℓ f α β hf hcomm G
    rw [hcount] at hle
    exact ⟨hfinM, hle⟩
  have hkill := TateAnnihilatorFromKernelBounds.aeval_rep_eq_zero_of_primary_kernel_bounds
    hcard α S hS hbound b
  have hSmap : S.map (Int.castRingHom ℤ_[ℓ]) = X ^ k * P.map (Int.castRingHom ℤ_[ℓ]) := by
    simp only [S, Polynomial.map_mul, Polynomial.map_pow, map_X]
  rw [hSmap, map_mul, map_pow, aeval_X] at hkill
  apply (hunit.pow k).mul_left_cancel
  simpa only [mul_zero] using hkill

end IntervalsTuran.OriginalProof.Section2.PureTateSpecialization

#print axioms IntervalsTuran.OriginalProof.Section2.PureTateSpecialization.aeval_eq_zero_of_geometric_kernel_counts
