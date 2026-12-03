/-
For a represented group, one semilinear map on points supplies a group
endomorphism with zero differential.  Both are proved here and then used
in the resultant formula.  No separately constructed norm map is required.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.GroupHomFromGeometricPoints
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.SemilinearFrobeniusDifferential
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.FrobeniusKernelResultantFromRealization

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 1500000
noncomputable section
open CategoryTheory AlgebraicGeometry NeronModelInfra GoodReductionJacobian
open P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ
universe u v
namespace IntervalsTuran.OriginalProof.PicardFrobenius
local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

/-- A semilinear realization of an additive operation gives the kernel
formula whenever the represented group's degree is homogeneous of degree 2g. -/
theorem exists_kernel_resultant_of_semilinear_descent
    {K : Type u} [Field K] [IsAlgClosed K] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    {A : Type v} [AddCommGroup A] (pts : A ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f)
    (hadd : ∀ x y : A, pts (x + y) = L.mul _ (pts x) (pts y)) (T : A →+ A)
    (p r : ℕ) (hp : p.Prime) (hKp : (p : K) = 0) (hq : 2 ≤ p ^ r)
    (σ : K →+* K) (hσ : ∀ c : K, σ c = c ^ p ^ r) (N : J ⟶ J)
    (hover : N ≫ f ≫ Spec.map (CommRingCat.ofHom σ) = f)
    (hpts : ∀ x : A, (pts (T x)).1 = Spec.map (CommRingCat.ofHom σ) ≫ (pts x).1 ≫ N)
    (g : ℕ)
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
  obtain ⟨π, hπpts, hpow⟩ := exists_frobenius_endomorphism hp hKp σ hσ f N hover
    (fun x => (pts x).1) T hpts
  have hind : Induces pts π T := fun x => Subtype.ext (hπpts x)
  haveI : Smooth f := hA.smooth
  haveI : IsProper f := hA.proper
  have hπ : IsHom L π := by
    apply isHom_of_mul_on_points L
    intro a b
    obtain ⟨x, rfl⟩ := pts.surjective a
    obtain ⟨y, rfl⟩ := pts.surjective b
    rw [← hadd, ← hind, map_add, hadd, hind x, hind y]
  exact exists_kernel_resultant_of_geometric_realization L hc hA π hπ
    (fun x => map_maximalIdeal_le_sq_of_forall_exists_pow _ (p ^ r) hq (hpow x))
    pts hadd T hind g hforms

end IntervalsTuran.OriginalProof.PicardFrobenius
end
#print axioms IntervalsTuran.OriginalProof.PicardFrobenius.exists_kernel_resultant_of_semilinear_descent
