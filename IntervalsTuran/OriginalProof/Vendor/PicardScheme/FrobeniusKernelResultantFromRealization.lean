/-
Kernel counts for an endomorphism realized on a geometric group.
Adapted from the final argument in the Apache-2.0 FLT proof at
9e5f05a13048588eeef806e16f4cb2161801bc8a; see LICENSE and NOTICE.
This isolates exactly the geometric hypotheses used by this argument.
It does not construct the Picard scheme of the residual modular curve.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.FrobeniusKernelIsogeny

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian
universe u v
namespace P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ

/-- On a represented commutative group with zero Frobenius differential and
a degree form homogeneous of degree twice the dimension, the point kernels
of all residue-admissible monic polynomials are counted by one resultant. -/
theorem exists_kernel_resultant_of_geometric_realization
    {K : Type u} [Field K] [IsAlgClosed K] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (π : SchemeHomOver f f) (hπ : IsHom L π)
    (hdπ : ∀ x : J, (IsLocalRing.maximalIdeal (J.presheaf.stalk (π.1.base x))).map (π.1.stalkMap x).hom ≤
      IsLocalRing.maximalIdeal (J.presheaf.stalk x) ^ 2)
    {A : Type v} [AddCommGroup A] (pts : A ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f)
    (hadd : ∀ x y : A, pts (x + y) = L.mul _ (pts x) (pts y))
    (T : A →+ A) (hind : Induces pts π T) (g : ℕ)
    (hforms : ∀ (m : ℕ) (α : Fin (m + 1) → SchemeHomOver f f), (∀ i, IsHom L (α i)) →
      ∃ P : MvPolynomial (Fin (m + 1)) ℚ, P.IsHomogeneous (2 * g) ∧
        ∀ c : Fin (m + 1) → ℤ,
          ((L.endDegree (letI := L.pointCommGroup hc f; ∏ i, α i ^ c i) : ℕ) : ℚ) =
            MvPolynomial.eval (fun i => (c i : ℚ)) P) :
    ∃ P : Polynomial ℚ, P.Monic ∧ P.natDegree = 2 * g ∧
      ∀ G : Polynomial ℤ, G.Monic → ((G.coeff 0 : ℤ) : K) ≠ 0 →
        Finite (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ∧
        (Nat.card (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
          (G.map (Int.castRingHom ℚ)).resultant P := by
  let Dg : Polynomial ℤ → ℚ := fun G => ((L.endDegree (L.endAeval hc π G) : ℕ) : ℚ)
  have h1 : Dg 1 = 1 := by
    show ((L.endDegree (L.endAeval hc π 1) : ℕ) : ℚ) = 1
    rw [deg_one L hc π hπ, Nat.cast_one]
  have hmul : ∀ G H : Polynomial ℤ, G.Monic → H.Monic → ((G.coeff 0 : ℤ) : K) ≠ 0 →
      ((H.coeff 0 : ℤ) : K) ≠ 0 → Dg (G * H) = Dg G * Dg H := by
    intro G H _ _ hG hH
    show ((L.endDegree (L.endAeval hc π (G * H)) : ℕ) : ℚ) =
      ((L.endDegree (L.endAeval hc π G) : ℕ) : ℚ) * ((L.endDegree (L.endAeval hc π H) : ℕ) : ℚ)
    rw [deg_mul L hc hA π hπ hdπ G H hG hH, Nat.cast_mul]

  have hpoly : ∀ b : ℕ, ∃ N : MvPolynomial (Fin (b + 1)) ℚ, N.totalDegree ≤ 2 * g ∧
      N.coeff (Finsupp.single 0 (2 * g)) = 1 ∧
      ∀ G : Polynomial ℤ, G.Monic → G.natDegree = b + 1 → ((G.coeff 0 : ℤ) : K) ≠ 0 →
        MvPolynomial.eval (fun i : Fin (b + 1) => ((G.coeff (i : ℕ) : ℤ) : ℚ)) N = Dg G := by
    intro b
    obtain ⟨N, hN1, hN2, hN3⟩ := forms_of_homogeneous L hc π hπ (2 * g) L.endDegree
      L.endDegree_schemeHomOverId hforms b
    exact ⟨N, hN1, hN2, fun G hG hGdeg _ => hN3 G hG hGdeg⟩

  obtain ⟨P, hPm, hPdeg, hP⟩ :=
    Polynomial.exists_monic_eq_resultant_of_mul_of_forall_exists_mvPolynomial K Dg (2 * g)
      (even_two_mul _) h1 hmul hpoly
  refine ⟨P, hPm, hPdeg, fun G hG hG0 => ?_⟩

  obtain ⟨-, hfin, hcard⟩ := ker_facts L hc hA π hdπ G hG0
  have e := kerEquiv L pts hadd (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom
    (induces_endAeval L pts hadd hc T hind G)
  haveI := hfin
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, hcard]
  exact hP G hG hG0


end P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ
end

#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.exists_kernel_resultant_of_geometric_realization
