/-
Apply the kernel-count theorem to a presentation of the degree-zero Picard functor.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.RepresentedCurveKernelCounts

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 100000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra GoodReductionJacobian
open scoped MonoidalCategory
open AlgebraicCurve
universe u v
namespace IntervalsTuran.OriginalProof.PicardFrobenius

/-- The usual represented Picard functor, its Abel–Jacobi comparison on
points, and the two degree laws for this same representing group. -/
def HasPicardPresentationWithDegree
    (K : Type u) [Field K] [IsAlgClosed K] (F : Type v) [Field F] [Algebra K F] [IsCurveOver K F]
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _}) : Prop :=
    ∃ (D : RelativePic0Designation K M.toBase)
      (h : RepresentsRelSubPic M.toBase s (algEquivZeroCut M.toBase s) D)
      (aj : SchemeHomOver M.toBase D.toBase),
      Smooth D.toBase ∧ IsProper D.toBase ∧ GeometricallyConnected D.toBase ∧
      HasDegreeLaws (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h)
        (RepresentsRelSubPic.relativeGroupLaw_isCommutative _) ∧
      s.1 ≫ aj.1 = D.zeroSection ∧
      (∀ (K' : Type u) [Field K'] (t : Spec (CommRingCat.of K') ⟶ Spec (CommRingCat.of K))
          (x : SchemeHomOver t M.toBase),
        Nonempty ((h.poincare.pullbackAlong
            ⟨x.1 ≫ aj.1, (Category.assoc _ _ _).trans ((congrArg (x.1 ≫ ·) aj.2).trans x.2)⟩).L ≅
          (RelEffCartierDiv.ofPoint M.toBase x.1 x.2).lineBundle ⊗
            (RelEffCartierDiv.ofPoint M.toBase (t ≫ s.1)
              ((Category.assoc _ _ _).trans ((congrArg (t ≫ ·) s.2).trans (Category.comp_id t)))).idealModule)) ∧
      ∃ pts : Pic0 K F ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) D.toBase,
        (∀ x y : Pic0 K F, pts (x + y) =
          (RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut M.toBase s) h).mul _
            (pts x) (pts y)) ∧
        ∀ x : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _},
          ∃ Dv : Divisor.degZero (K := K) (F := F),
            (Dv : Divisor K F) =
              Finsupp.single (M.pointEquivPlace x) 1 - Finsupp.single (M.pointEquivPlace s) 1 ∧
            (pts (Pic0.mk Dv)).1 = x.1 ≫ aj.1 

theorem kernel_counts_of_presentation
    (k : Type*) (K : Type u) (F₀ : Type*) (F : Type v) [Field k] [Finite k] [Field K] [IsAlgClosed K]
    [Field F₀] [Field F] [Algebra k F₀] [Algebra K F] [Algebra F₀ F]
    [AlgebraicCurve.IsCurveOver k F₀] [AlgebraicCurve.IsCurveOver K F]
    (hfg : ∃ s : Finset F₀, IntermediateField.adjoin k (s : Set F₀) = ⊤)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap F₀ F)) = ⊤)
    (φ : F →ₐ[K] F) (hφi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : F₀, φ (algebraMap F₀ F x) = algebraMap F₀ F (x ^ Nat.card k))
    (M : CurveModel K F)
    (s : {q : Spec (CommRingCat.of K) ⟶ M.C // q ≫ M.toBase = 𝟙 _})
    (model : HasPicardPresentationWithDegree K F M s)
    (T : Pic0 K F →+ Pic0 K F)
    (hT : ∀ Dv : Divisor.degZero (K := K) (F := F),
      T (Pic0.mk Dv) = Pic0.mk ⟨Divisor.pushforwardAlong φ hφi Dv,
        Divisor.pushforwardAlong_mem_degZero φ hφi Dv.2⟩) :
    ∃ Q : Polynomial ℚ, Q.Monic ∧ Even Q.natDegree ∧
      ∀ G : Polynomial ℤ, G.Monic → ((G.coeff 0 : ℤ) : K) ≠ 0 →
        Finite (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ∧
        (Nat.card (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
          (G.map (Int.castRingHom ℚ)).resultant Q := by
  obtain ⟨D, h, aj, hsm, hpr, hgc, hl, hajs, haj, pts, hadd, hnorm⟩ := model
  exact exists_kernel_counts_of_represented_curve k K F₀ F hfg hgen φ hφi hφ
    M s D h aj hajs haj pts hadd hnorm hsm hpr hgc hl T hT

end IntervalsTuran.OriginalProof.PicardFrobenius
end
#print axioms IntervalsTuran.OriginalProof.PicardFrobenius.kernel_counts_of_presentation
