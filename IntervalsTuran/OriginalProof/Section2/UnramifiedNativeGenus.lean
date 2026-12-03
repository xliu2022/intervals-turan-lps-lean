/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PerfectDifferentialParameters
public import IntervalsTuran.OriginalProof.Section2.AlgebraicallyClosedNativeRiemannRoch

/-!
# Native differentials and genus in a finite unramified cover

When the ramification index is one, a downstairs uniformizer is still an
upstairs uniformizer. Parameter independence computes the exact native order
of every pulled-back differential. The original canonical divisor is therefore
the conorm of the original downstairs canonical divisor. The proved native
degree theorem supplies the genus formula, without any Riemann--Hurwitz or
residue-theorem hypothesis.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

open IntermediateField KaehlerDifferential

namespace UnramifiedNative

section Local

variable {K F L : Type*} [Field K] [Field F] [Field L]
  [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
  [PerfectField K] [Algebra.IsIntegral F L]
variable {x : F} (hx : Transcendental K x) [FiniteDimensional K⟮x⟯ F]
variable {y : L} (hy : Transcendental K y) [FiniteDimensional K⟮y⟯ L]

include hx

theorem map_eq_coefficient_smul_D (w : Place K L) (ω : Ω[F⁄K]) :
    KaehlerDifferential.map K K F L ω =
      algebraMap F L ((w.restrict F).differentialCoeff ω) •
        D K L (algebraMap F L (w.restrict F).uniformizer) := by
  let v := w.restrict F
  haveI : v.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates hx v
  conv_lhs => rw [← v.differentialCoeff_smul_dCoord ω]
  rw [LinearMap.map_smul, algebra_compatible_smul L]
  change _ = algebraMap F L (v.differentialCoeff ω) • _
  rw [Place.dCoord, KaehlerDifferential.map_D]

include hy

theorem ordDifferential_map_of_ramification_eq_one (w : Place K L)
    (he : w.ramificationIndex F = 1) (ω : Ω[F⁄K]) :
    w.ordDifferential (KaehlerDifferential.map K K F L ω) =
      (w.restrict F).ordDifferential ω := by
  have ht : w.ord (algebraMap F L (w.restrict F).uniformizer) = 1 := by
    rw [w.ord_restrict, he, Nat.cast_one, (w.restrict F).ord_uniformizer, mul_one]
  rw [PerfectDifferentialParameters.ordDifferential_eq_ord_of_eq_smul_D hy w
    (algebraMap F L (w.restrict F).uniformizer) ht _ _ (map_eq_coefficient_smul_D hx w ω),
    w.ord_restrict, he, Nat.cast_one, one_mul]
  rfl

theorem map_ne_zero_of_ramification_eq_one (w : Place K L)
    (he : w.ramificationIndex F = 1) {ω : Ω[F⁄K]} (hω : ω ≠ 0) :
    KaehlerDifferential.map K K F L ω ≠ 0 := by
  let v := w.restrict F
  haveI : v.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates hx v
  have ha : v.differentialCoeff ω ≠ 0 := by
    intro h
    have heq := v.differentialCoeff_smul_dCoord ω
    rw [h, zero_smul] at heq
    exact hω heq.symm
  have hmapa : algebraMap F L (v.differentialCoeff ω) ≠ 0 :=
    (map_ne_zero_iff _ (algebraMap F L).injective).mpr ha
  have ht : w.ord (algebraMap F L v.uniformizer) = 1 := by
    rw [w.ord_restrict, he, Nat.cast_one, v.ord_uniformizer, mul_one]
  rw [map_eq_coefficient_smul_D hx w ω]
  exact smul_ne_zero hmapa (PerfectLocalDifferentials.D_ne_zero_of_ord_one hy w _ ht)

end Local

end UnramifiedNative

/-- The actual H1 genus satisfies the unramified-cover formula over algebraically
closed constants, using the actual native canonical divisors. -/
theorem genusFF_sub_one_eq_of_unramified
    {K F L : Type*} [Field K] [Field F] [Field L]
    [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
    [IsAlgClosed K] [FiniteDimensional F L] [Algebra.IsSeparable F L]
    (hF : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hL : ∃ y : L, Transcendental K y ∧ FiniteDimensional K⟮y⟯ L)
    (he : ∀ w : Place K L, w.ramificationIndex F = 1) :
    (genusFF K L : ℤ) - 1 = (Module.finrank F L : ℤ) * ((genusFF K F : ℤ) - 1) := by
  classical
  obtain ⟨x, hx, hfinx⟩ := hF
  obtain ⟨y, hy, hfiny⟩ := hL
  haveI := hfinx
  haveI := hfiny
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx hfinx
  haveI : IsCurveOver K L := isCurveOver_of_perfectField_of_transcendental hy hfiny
  haveI : HasCanonicalDivisor (K := K) (F := F) :=
    PerfectDifferentialSupport.hasCanonicalDivisor hx
  haveI : HasCanonicalDivisor (K := K) (F := L) :=
    PerfectDifferentialSupport.hasCanonicalDivisor hy
  haveI : ∀ v : Place K F, v.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates hx
  haveI : ∀ w : Place K L, w.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates hy
  obtain ⟨w₀⟩ := exists_place_of_perfectField_of_transcendental hy hfiny
  obtain ⟨ω, hω⟩ := exists_ne (0 : Ω[F⁄K])
  have hωL : KaehlerDifferential.map K K F L ω ≠ 0 :=
    UnramifiedNative.map_ne_zero_of_ramification_eq_one hx hy w₀ (he w₀) hω
  have hcanonical : canonicalDivisorOf hωL = Divisor.pullback L (canonicalDivisorOf hω) := by
    ext w
    rw [canonicalDivisorOf_apply, Divisor.pullback_apply, he w, Nat.cast_one, one_mul,
      canonicalDivisorOf_apply,
      UnramifiedNative.ordDifferential_map_of_ramification_eq_one hx hy w (he w) ω]
  have hdegree := congrArg Divisor.degree hcanonical
  rw [Divisor.degree_pullback,
    (native_degree_and_riemannRoch_of_isAlgClosed ⟨y, hy, hfiny⟩).1 hωL,
    (native_degree_and_riemannRoch_of_isAlgClosed ⟨x, hx, hfinx⟩).1 hω] at hdegree
  have htwo : (2 : ℤ) * ((genusFF K L : ℤ) - 1) =
      2 * ((Module.finrank F L : ℤ) * ((genusFF K F : ℤ) - 1)) := by
    linear_combination hdegree
  exact mul_left_cancel₀ two_ne_zero htwo

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

#print axioms IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.UnramifiedNative.ordDifferential_map_of_ramification_eq_one
#print axioms IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.genusFF_sub_one_eq_of_unramified
