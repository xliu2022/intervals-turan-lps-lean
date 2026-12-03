/-
Kernel cardinalities for the divisor-class Frobenius of a represented curve.
The proof uses the semilinear action furnished by the curve comparison.
Relative dimension is measured on the group itself.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_Pic0_exists_semilinear_hom_of_pushforwardAlong_frobenius_of_representsRelSubPic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.FrobeniusKernelResultantFromDescent
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.DimensionAtIdentity
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.EndDegreeHomogeneityAssembly

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard
open NeronModelInfra GoodReductionJacobian AlgebraicCurve
open scoped MonoidalCategory
open P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ
universe u v
namespace IntervalsTuran.OriginalProof.PicardFrobenius

/-- The two degree laws used by the interpolation theorem. -/
def HasDegreeLaws {K : Type u} [Field K] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of K)}
    (L : RelativeGroupLaw K f) (hc : L.IsCommutative) : Prop :=
  ∀ g : ℕ, SmoothOfRelativeDimension g f →
    (∀ α β : SchemeHomOver f f, IsHom L α → IsHom L β →
       ∃ P : Polynomial ℚ, P.natDegree ≤ 2*g ∧ ∀ n : ℤ,
         ((L.endDegree (letI := L.pointCommGroup hc f; α ^ n * β) : ℕ) : ℚ) = P.eval (n : ℚ)) ∧
    (∀ n : ℕ, (n : K) ≠ 0 → L.endDegree (L.nsmul f n RelativeGroupLaw.idPoint) = n ^ (2*g))

theorem exists_kernel_counts_of_represented_curve
    (k : Type*) (K : Type u) (F₀ : Type*) (F : Type v) [Field k] [Finite k] [Field K] [IsAlgClosed K]
    [Field F₀] [Field F] [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
    [AlgebraicCurve.IsCurveOver k F₀] [AlgebraicCurve.IsCurveOver K F]
    (hfg : ∃ s : Finset F₀, IntermediateField.adjoin k (s : Set F₀) = ⊤)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (D : RelativePic0Designation K M.toBase)
    (h : RepresentsRelSubPic M.toBase s (algEquivZeroCut M.toBase s) D)
    (aj : SchemeHomOver M.toBase D.toBase) (hajs : s.1 ≫ aj.1 = D.zeroSection)
    (haj : ∀ (K' : Type u) [Field K'] (t : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K))
        (x : SchemeHomOver t M.toBase),
      Nonempty ((h.poincare.pullbackAlong
          ⟨x.1 ≫ aj.1, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) aj.2).trans x.2)⟩).L ≅
        (RelEffCartierDiv.ofPoint M.toBase x.1 x.2).lineBundle ⊗
          (RelEffCartierDiv.ofPoint M.toBase (t ≫ s.1)
            ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) s.2).trans (Category.comp_id t)))).idealModule))
    (pts : Pic0 K F ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) D.toBase)
    (hadd : ∀ x y : Pic0 K F, pts (x + y) =
      (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h).mul _ (pts x) (pts y))
    (hnorm : ∀ x : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _},
      ∃ Dv : Divisor.degZero (K := K) (F := F),
        (Dv : Divisor K F) =
          Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
        (pts (Pic0.mk Dv)).1 = x.1 ≫ aj.1)
    (hsm : Smooth D.toBase) (hpr : IsProper D.toBase) (hgc : GeometricallyConnected D.toBase)
    (hlaws : HasDegreeLaws (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h)
      (RepresentsRelSubPic.relativeGroupLaw_isCommutative _))
    (T : Pic0 K F →+ Pic0 K F)
    (hT : ∀ Dv : Divisor.degZero (K := K) (F := F),
      T (Pic0.mk Dv) = Pic0.mk ⟨Divisor.pushforwardAlong φ hφi Dv,
        Divisor.pushforwardAlong_mem_degZero φ hφi Dv.2⟩) :
    ∃ Q : Polynomial ℚ, Q.Monic ∧ Even Q.natDegree ∧
      ∀ G : Polynomial ℤ, G.Monic → ((G.coeff 0 : ℤ) : K) ≠ 0 →
        Finite (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ∧
        (Nat.card (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
          (G.map (Int.castRingHom ℚ)).resultant Q := by
  let L := RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h
  have hc : L.IsCommutative := RepresentsRelSubPic.relativeGroupLaw_isCommutative _
  letI : GeometricallyConnected D.toBase := hgc
  have hA : AbelianSchemePropertyBundle K D.toBase :=
    ⟨hsm, hpr, fun y => Scheme.Hom.isConnected_preimage_singleton D.toBase y, ⟨L⟩⟩
  obtain ⟨g, hg⟩ := exists_smooth_relative_dimension L hA
  letI : SmoothOfRelativeDimension g D.toBase := hg
  obtain ⟨hline, hmul⟩ := hlaws g hg
  obtain ⟨σ, hσ, N, hN, hpoints⟩ :=
    AlgebraicCurve.Pic0.exists_semilinear_hom_of_pushforwardAlong_frobenius_of_representsRelSubPic
      k K F₀ F hfg hgen φ hφi hφ M s D h aj hajs haj pts hadd hnorm
  obtain ⟨p, r, hp, hcard, hzero⟩ := char_data k K F₀ F
  have hpts : ∀ x : Pic0 K F, (pts (T x)).1 = Spec.map (CommRingCat.ofHom σ) ≫ (pts x).1 ≫ N := by
    intro x
    obtain ⟨Dv, rfl⟩ := Pic0.mk_surjective x
    rw [hT]
    exact hpoints Dv
  obtain ⟨Q, hQ, hdeg, hcounts⟩ := exists_kernel_resultant_of_semilinear_descent L hc hA
    pts hadd T p r hp hzero (hcard ▸ (Finite.one_lt_card : 1 < Nat.card k))
    σ (fun c => (hσ c).trans (congrArg (c ^ ·) hcard)) N hN hpts g
    (fun _ α hα =>
      IntervalsTuran.OriginalProof.Vendor.PicardScheme.EndDegreeHomogeneity.exists_isHomogeneous_eval_eq_endDegree_of_oneParam_and_nsmul
        K D.toBase L hc hA g hline hmul α (fun i => hα i))
  exact ⟨Q, hQ, by rw [hdeg]; exact even_two_mul g, hcounts⟩

end IntervalsTuran.OriginalProof.PicardFrobenius
end
#print axioms IntervalsTuran.OriginalProof.PicardFrobenius.exists_kernel_counts_of_represented_curve
