/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source of trace descent: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a (Git blob 9d9498b3...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.NativeResidueTrace
public import IntervalsTuran.OriginalProof.Section2.RationalNativeGlobalResidue
public import IntervalsTuran.OriginalProof.Section2.PerfectNativeRiemannRoch

/-! # Full native global residue theorem over algebraically closed constants

A separating rational parameter gives a finite separable extension of K(X).
The actual finite-fiber residue trace formula pushes every native differential
to the rational function field. Its full global residue theorem was proved by
partial fractions, including all higher poles in arbitrary characteristic.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeResidues
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 800000
open KaehlerDifferential
open scoped IntermediateField

section Descent
variable {K E F : Type*} [Field K] [Field E] [Field F] [IsAlgClosed K]
  [Algebra K E] [Algebra K F] [Algebra E F] [IsScalarTower K E F]
  [Algebra.IsIntegral E F] [Algebra.IsSeparable E F] [FiniteDimensional E F]
  [HasCanonicalLocalResidueKStar K E] [HasCanonicalLocalResidueKStar K F]
  [HasCanonicalDivisor (K := K) (F := E)] [HasCanonicalDivisor (K := K) (F := F)]
  [HasPrincipalDivisors K E] [HasPrincipalDivisors K F]
  [Nontrivial Ω[E⁄K]] [Nontrivial Ω[F⁄K]]
  [∀ v : Place K E, v.DCoordGenerates] [∀ w : Place K F, w.DCoordGenerates]
  [∀ v : Place K E, v.FiniteResidue] [∀ w : Place K F, w.FiniteResidue]

theorem residueTheoremK_of_finite_separable_extension
    (hE : ResidueTheoremK K E) {ωE₀ : Ω[E⁄K]} (hωE₀ : ωE₀ ≠ 0)
    (hgen : kaehlerPullback K F E ωE₀ ≠ 0) : ResidueTheoremK K F := by
  intro RfamF _ ωF hωF f
  letI : HasCanonicalLocalResidueKStar K F := ⟨RfamF⟩
  rcases isEmpty_or_nonempty (Place K F) with hempty | hne
  ·
    change (∑ᶠ w : Place K F, kaehlerResidueTermKFam RfamF ωF (diagonalHom K F f) w) = 0
    exact finsum_eq_zero_of_forall_eq_zero fun w => (hempty.false w).elim
  obtain ⟨w₀⟩ := hne

  let RfamE : ∀ v : Place K E, v.CanonicalLocalResidueDataK :=
    fun v => HasCanonicalLocalResidueKStar.dataKStar v
  have hident (v : Place K E) (g : F) :
      ∑ w ∈ v.fiberOver F,
        kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE₀) (diagonalHom K F g) w =
          kaehlerResidueTermKFam RfamE ωE₀ (diagonalHom K E (Algebra.trace E F g)) v := by
    exact fiber_residue_trace ωE₀ v g

  have hcoeff : w₀.differentialCoeff (kaehlerPullback K F E ωE₀) ≠ 0 :=
    w₀.differentialCoeff_ne_zero hgen
  have hωF_eq : ωF = (w₀.differentialCoeff ωF
      * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
        • kaehlerPullback K F E ωE₀ := by
    have key : (w₀.differentialCoeff ωF
        * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
          • kaehlerPullback K F E ωE₀ = ωF := by
      calc (w₀.differentialCoeff ωF
            * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
              • kaehlerPullback K F E ωE₀
          = (w₀.differentialCoeff ωF
              * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
                • (w₀.differentialCoeff (kaehlerPullback K F E ωE₀) • w₀.dCoord) := by
            rw [w₀.differentialCoeff_smul_dCoord]
        _ = ((w₀.differentialCoeff ωF
              * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹)
                * w₀.differentialCoeff (kaehlerPullback K F E ωE₀)) • w₀.dCoord := by
            rw [smul_smul]
        _ = w₀.differentialCoeff ωF • w₀.dCoord := by
            rw [mul_assoc, inv_mul_cancel₀ hcoeff, mul_one]
        _ = ωF := w₀.differentialCoeff_smul_dCoord ωF
    exact key.symm

  have hterm : ∀ w : Place K F,
      kaehlerResidueTermKFam RfamF ωF (diagonalHom K F f) w
        = kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE₀)
            (diagonalHom K F ((w₀.differentialCoeff ωF
              * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f)) w := by
    intro w
    conv_lhs => rw [hωF_eq]
    exact kaehlerResidueTermKFam_smul_diagonal RfamF _ (kaehlerPullback K F E ωE₀) f w

  have hsup : (Function.support (kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE₀)
      (diagonalHom K F ((w₀.differentialCoeff ωF
        * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f)))).Finite :=
    kaehlerResidueTermKFam_support_finite_of_adeleSpace RfamF hgen
      (diagonal_mem_adeleSpace _)

  calc weilOfKaehlerK RfamF hωF ⟨diagonalHom K F f, diagonal_mem_adeleSpace f⟩
      = ∑ᶠ w : Place K F, kaehlerResidueTermKFam RfamF ωF (diagonalHom K F f) w :=
        weilOfKaehlerK_apply RfamF hωF _
    _ = ∑ᶠ w : Place K F, kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE₀)
          (diagonalHom K F ((w₀.differentialCoeff ωF
            * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f)) w :=
        finsum_congr hterm
    _ = ∑ᶠ v : Place K E, ∑ w ∈ v.fiberOver F,
          kaehlerResidueTermKFam RfamF (kaehlerPullback K F E ωE₀)
            (diagonalHom K F ((w₀.differentialCoeff ωF
              * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f)) w :=
        finsum_place_eq_finsum_fiber_sum (E := E) _ hsup
    _ = ∑ᶠ v : Place K E, kaehlerResidueTermKFam RfamE ωE₀
          (diagonalHom K E (Algebra.trace E F ((w₀.differentialCoeff ωF
            * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f))) v :=
        finsum_congr fun v => hident v _
    _ = 0 := by
        have h0 := hE RfamE hωE₀ (Algebra.trace E F ((w₀.differentialCoeff ωF
          * (w₀.differentialCoeff (kaehlerPullback K F E ωE₀))⁻¹) * f))
        rw [weilOfKaehlerK_apply] at h0
        exact h0

end Descent

section FunctionField
variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]
  [HasCanonicalLocalResidueKStar K F] [HasCanonicalDivisor (K := K) (F := F)]
  [∀ P : Place K F, P.DCoordGenerates]

theorem residueTheoremK_of_isAlgClosed
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) :
    ResidueTheoremK K F := by
  classical
  obtain ⟨x, hx, hxfin⟩ := hfg
  haveI := hxfin
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx hxfin
  obtain ⟨t, ht, htfin, htsep⟩ := exists_separating_transcendental_of_perfectField hx hxfin
  let E := K⟮t⟯
  haveI : FiniteDimensional E F := htfin
  haveI : Algebra.IsSeparable E F := htsep
  let e : RatFunc K ≃ₐ[K] E := RatFunc.algEquivOfTranscendental t ht
  letI : Algebra (RatFunc K) F :=
    ((algebraMap E F).comp e.toAlgHom.toRingHom).toAlgebra
  have hsq : RingHom.comp (algebraMap (RatFunc K) F) (e.symm.toRingEquiv : E →+* RatFunc K) =
      RingHom.comp (RingEquiv.refl F : F →+* F) (algebraMap E F) := by
    ext y
    show algebraMap E F (e (e.symm y)) = algebraMap E F y
    rw [e.apply_symm_apply]
  haveI : IsScalarTower K (RatFunc K) F := IsScalarTower.of_algebraMap_eq fun a => by
    show algebraMap K F a = algebraMap E F (e (algebraMap K (RatFunc K) a))
    rw [e.commutes, ← IsScalarTower.algebraMap_apply]
  haveI : FiniteDimensional (RatFunc K) F :=
    Module.Finite.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hsq
  haveI : Algebra.IsSeparable (RatFunc K) F :=
    Algebra.IsSeparable.of_equiv_equiv e.symm.toRingEquiv (RingEquiv.refl F) hsq
  have hXt : algebraMap (RatFunc K) F RatFunc.X = t :=
    RatFunc.algEquivOfTranscendental_X t ht
  haveI : HasCanonicalLocalResidueKStar K (RatFunc K) :=
    NativeRiemannRoch.canonicalLocalResidue
  haveI : IsCurveOver K (RatFunc K) := RationalNativeResidues.curve
  haveI : HasCanonicalDivisor (K := K) (F := RatFunc K) := RationalNativeResidues.canonicalDivisor
  haveI : ∀ P : Place K (RatFunc K), P.DCoordGenerates := RationalNativeResidues.coordinates
  apply residueTheoremK_of_finite_separable_extension
    (E := RatFunc K) RationalNativeResidues.residueTheoremK RationalNativeResidues.dX_ne_zero
  change kaehlerPullback K F (RatFunc K) (D K (RatFunc K) RatFunc.X) ≠ 0
  rw [kaehlerPullback_D, hXt]
  rw [← TranscendentalKaehler.basis_apply ht]
  exact (TranscendentalKaehler.basis ht).ne_zero ()

end FunctionField
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.NativeResidues
