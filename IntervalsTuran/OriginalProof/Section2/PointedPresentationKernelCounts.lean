/-
Eliminate the finite transcendence parameter and the pointed model before
specializing the kernel formula to a concrete modular function field.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.CurvePresentationKernelCounts
public import IntervalsTuran.OriginalProof.Section2.BombieriClosedPointLower

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicCurve
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
namespace IntervalsTuran.OriginalProof.PicardFrobenius
universe u v

theorem kernel_counts_of_pointed_presentation
    (k : Type*) (K : Type u) (E : Type*) (F : Type v)
    [Field k] [Finite k] [Field K] [IsAlgClosed K]
    [Field E] [Field F] [Algebra k E] [Algebra K F] [Algebra E F]
    [IsCurveOver k E] [IsCurveOver K F]
    (hE : ∃ e : E, Transcendental k e ∧
      FiniteDimensional (IntermediateField.adjoin k ({e} : Set E)) E)
    (hgen : IntermediateField.adjoin K (Set.range (algebraMap E F)) = ⊤)
    (φ : F →ₐ[K] F) (hi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : E, φ (algebraMap E F x) = algebraMap E F (x ^ Nat.card k))
    (hmodel : ∃ (C : CurveModel K F)
      (s : {s : Spec (CommRingCat.of K) ⟶ C.C // s ≫ C.toBase = 𝟙 _}),
      HasPicardPresentationWithDegree K F C s)
    (T : Pic0 K F →+ Pic0 K F)
    (hT : ∀ Dv : Divisor.degZero (K := K) (F := F),
      T (Pic0.mk Dv) = Pic0.mk ⟨Divisor.pushforwardAlong φ hi Dv,
        Divisor.pushforwardAlong_mem_degZero φ hi Dv.2⟩) :
    ∃ Q : Polynomial ℚ, Q.Monic ∧ Even Q.natDegree ∧
      ∀ G : Polynomial ℤ, G.Monic → ((G.coeff 0 : ℤ) : K) ≠ 0 →
        Finite (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ∧
        (Nat.card (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
          (G.map (Int.castRingHom ℚ)).resultant Q := by
  obtain ⟨e, _, he⟩ := hE
  letI := he
  obtain ⟨C, s, hm⟩ := hmodel
  exact kernel_counts_of_presentation k K E F
    (BombieriLower.exists_finset_adjoin_eq_top (K := k) (M := E) e)
    hgen φ hi hφ C s hm T hT

theorem kernel_counts_of_pointed_presentation_over_map
    (k : Type*) (K : Type u) (E : Type*) (F : Type v)
    [Field k] [Finite k] [Field K] [IsAlgClosed K]
    [Field E] [Field F] [Algebra k E] [Algebra K F]
    [IsCurveOver k E] [IsCurveOver K F]
    (bc : E →+* F)
    (hE : ∃ e : E, Transcendental k e ∧
      FiniteDimensional (IntermediateField.adjoin k ({e} : Set E)) E)
    (hgen : IntermediateField.adjoin K (Set.range bc) = ⊤)
    (φ : F →ₐ[K] F) (hi : φ.toRingHom.IsIntegral)
    (hφ : ∀ x : E, φ (bc x) = bc (x ^ Nat.card k))
    (hmodel : ∃ (C : CurveModel K F)
      (s : {s : Spec (CommRingCat.of K) ⟶ C.C // s ≫ C.toBase = 𝟙 _}),
      HasPicardPresentationWithDegree K F C s)
    (T : Pic0 K F →+ Pic0 K F)
    (hT : ∀ Dv : Divisor.degZero (K := K) (F := F),
      T (Pic0.mk Dv) = Pic0.mk ⟨Divisor.pushforwardAlong φ hi Dv,
        Divisor.pushforwardAlong_mem_degZero φ hi Dv.2⟩) :
    ∃ Q : Polynomial ℚ, Q.Monic ∧ Even Q.natDegree ∧
      ∀ G : Polynomial ℤ, G.Monic → ((G.coeff 0 : ℤ) : K) ≠ 0 →
        Finite (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker ∧
        (Nat.card (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
          (G.map (Int.castRingHom ℚ)).resultant Q := by
  letI : Algebra E F := bc.toAlgebra
  exact kernel_counts_of_pointed_presentation k K E F hE hgen φ hi hφ hmodel T hT

end IntervalsTuran.OriginalProof.PicardFrobenius
end
#print axioms IntervalsTuran.OriginalProof.PicardFrobenius.kernel_counts_of_pointed_presentation
