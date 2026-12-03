/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.NativeParameterResidues
public import IntervalsTuran.OriginalProof.Section2.RationalParameterOrders
public import IntervalsTuran.OriginalProof.Section2.PerfectDifferentialSupport
public import IntervalsTuran.OriginalProof.Section2.NativeResidueFunctional

/-! # Actual rational differential residues in arbitrary characteristic

At a finite point the parameter is X-a; at infinity it is (X-a)⁻¹. The same
native functional is used at every place. Higher poles are evaluated by the
finite-rank Tate calculation, and regular terms vanish by integral differential
coefficients. No characteristic-zero integration or Cartier premise is used.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
open KaehlerDifferential Polynomial
open scoped IntermediateField
namespace RationalNativeResidues
open RationalFunctionField
variable {K : Type*} [Field K] [IsAlgClosed K]

theorem adjoin_X_eq_top : K⟮(RatFunc.X : RatFunc K)⟯ = ⊤ := by
  apply top_unique
  intro f _
  exact (IntermediateField.mem_adjoin_simple_iff K f).mpr ⟨f.num, f.denom, by simp⟩

scoped instance finiteDimensional_adjoin_X :
    FiniteDimensional K⟮(RatFunc.X : RatFunc K)⟯ (RatFunc K) := by
  rw [adjoin_X_eq_top]
  exact Module.Finite.of_surjective
    (Algebra.linearMap (⊤ : IntermediateField K (RatFunc K)) (RatFunc K))
    (fun x => ⟨⟨x, trivial⟩, rfl⟩)

scoped instance curve : IsCurveOver K (RatFunc K) :=
  isCurveOver_of_perfectField_of_transcendental RatFunc.transcendental_X inferInstance

scoped instance coordinates (P : Place K (RatFunc K)) : P.DCoordGenerates :=
  PerfectLocalDifferentials.dCoordGenerates RatFunc.transcendental_X P

scoped instance canonicalDivisor : HasCanonicalDivisor (K := K) (F := RatFunc K) :=
  PerfectDifferentialSupport.hasCanonicalDivisor RatFunc.transcendental_X

abbrev dX : Ω[(RatFunc K)⁄K] := D K (RatFunc K) RatFunc.X

theorem dX_ne_zero : (dX : Ω[(RatFunc K)⁄K]) ≠ 0 := by
  have h := PerfectLocalDifferentials.D_ne_zero_of_ord_one RatFunc.transcendental_X
    (placeOfPoint K 0) (RatFunc.X - algebraMap K (RatFunc K) 0)
    (ord_placeOfPoint_X_sub 0)
  simpa only [map_zero, sub_zero] using h

variable [HasCanonicalLocalResidueKStar K (RatFunc K)]

def residue (P : Place K (RatFunc K)) : Ω[(RatFunc K)⁄K] →ₗ[K] K :=
  ((Algebra.trace K P.ResidueField).comp P.localResidue).comp
    (P.differentialCoeffLinearMap.restrictScalars K)

@[simp] theorem residue_apply (P : Place K (RatFunc K)) (ω : Ω[(RatFunc K)⁄K]) :
    residue P ω = Algebra.trace K P.ResidueField (P.localResidue (P.differentialCoeff ω)) := rfl

theorem residue_eq_zero_of_integral_coeff (P : Place K (RatFunc K))
    {ω : Ω[(RatFunc K)⁄K]} (h : P.differentialCoeff ω ∈ P.toValuationSubring) :
    residue P ω = 0 := by
  rw [residue_apply, P.localResidue_of_mem h, map_zero]

theorem residue_parameter_inv (P : Place K (RatFunc K)) (t : RatFunc K)
    (ht : P.ord t = 1) : residue P (t⁻¹ • D K (RatFunc K) t) = 1 := by
  rw [residue_apply, P.differentialCoeff_smul]
  exact ModularCurve.CompletionParameters.trace_localResidue_parameter_inv P t ht

theorem residue_parameter_higherPole (P : Place K (RatFunc K)) (t : RatFunc K)
    (ht : P.ord t = 1) (n : ℕ) (hn : 1 ≤ n) :
    residue P ((t ^ (n + 1))⁻¹ • D K (RatFunc K) t) = 0 := by
  rw [residue_apply, P.differentialCoeff_smul]
  exact ModularCurve.CompletionParameters.trace_localResidue_parameter_higherPole P t ht n hn

theorem dX_sub_const (a : K) :
    D K (RatFunc K) (RatFunc.X - algebraMap K (RatFunc K) a) = dX := by
  rw [map_sub, Derivation.map_algebraMap, sub_zero]

theorem X_sub_ne_zero (a : K) : RatFunc.X - algebraMap K (RatFunc K) a ≠ 0 := by
  intro h
  apply RatFunc.transcendental_X (K := K)
  rw [sub_eq_zero.mp h]
  exact isAlgebraic_algebraMap a

theorem X_mem_finite (P : Place K (RatFunc K)) [DecidableEq (RatFunc K)]
    (hP : P ≠ placeInfty K) : (RatFunc.X : RatFunc K) ∈ P.toValuationSubring := by
  rcases eq_ofHeightOneSpectrum_or_eq_placeInfty P with ⟨w, rfl⟩ | rfl
  · simpa only [RatFunc.algebraMap_X] using algebraMap_mem_ofHeightOneSpectrum K w X
  · exact (hP rfl).elim

theorem ord_point_other (a b : K) (hab : b ≠ a) :
    (placeOfPoint K b).ord (RatFunc.X - algebraMap K (RatFunc K) a) = 0 := by
  have hn : (X - C a : Polynomial K) ∉
      (heightOneSpectrumOfIrreducible K (irreducible_X_sub_C b)).asIdeal := by
    rw [heightOneSpectrumOfIrreducible_asIdeal, Ideal.mem_span_singleton]
    intro hdiv
    have hroot := dvd_iff_isRoot.mp hdiv
    have hba : b - a = 0 := by simpa only [IsRoot, eval_sub, eval_X, eval_C] using hroot
    exact hab (sub_eq_zero.mp hba)
  have h := ord_ofHeightOneSpectrum_eq_zero_of_notMem
    (heightOneSpectrumOfIrreducible K (irreducible_X_sub_C b)) (X_sub_C_ne_zero a) hn
  simpa only [placeOfPoint, finitePlace, map_sub, RatFunc.algebraMap_X,
    RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C] using h

theorem residue_polynomial_finite [DecidableEq (RatFunc K)]
    (P : Place K (RatFunc K)) (hP : P ≠ placeInfty K) (n : ℕ) :
    residue P ((RatFunc.X : RatFunc K) ^ n • dX) = 0 := by
  apply residue_eq_zero_of_integral_coeff
  rw [P.differentialCoeff_smul]
  exact mul_mem (pow_mem (X_mem_finite P hP) n)
    (PerfectLocalDifferentials.differentialCoeff_D_mem RatFunc.transcendental_X P
      (X_mem_finite P hP))

theorem residue_atom_other [DecidableEq (RatFunc K)] (a : K) (n : ℕ)
    (P : Place K (RatFunc K)) (hpa : P ≠ placeOfPoint K a) (hpi : P ≠ placeInfty K) :
    residue P (((RatFunc.X - algebraMap K (RatFunc K) a)⁻¹) ^ (n + 1) • dX) = 0 := by
  rcases eq_placeOfPoint_or_eq_placeInfty K P with ⟨b, rfl⟩ | rfl
  · apply residue_eq_zero_of_integral_coeff
    rw [Place.differentialCoeff_smul]
    have ht0 := X_sub_ne_zero a
    have hba : b ≠ a := fun h => hpa (congrArg (placeOfPoint K) h)
    have hin : (RatFunc.X - algebraMap K (RatFunc K) a)⁻¹ ∈
        (placeOfPoint K b).toValuationSubring :=
      (placeOfPoint K b).mem_of_ord_nonneg (inv_ne_zero ht0)
        (by rw [Place.ord_inv, ord_point_other a b hba, neg_zero])
    exact mul_mem (pow_mem hin _)
      (PerfectLocalDifferentials.differentialCoeff_D_mem RatFunc.transcendental_X _
        (X_mem_finite _ (placeOfPoint_ne_placeInfty K b)))
  · exact (hpi rfl).elim

theorem residue_atom_point_simple (a : K) :
    residue (placeOfPoint K a) ((RatFunc.X - algebraMap K (RatFunc K) a)⁻¹ • dX) = 1 := by
  rw [← dX_sub_const a]
  exact residue_parameter_inv _ _ (ord_placeOfPoint_X_sub a)

theorem residue_atom_point_higher (a : K) (n : ℕ) (hn : 1 ≤ n) :
    residue (placeOfPoint K a)
      (((RatFunc.X - algebraMap K (RatFunc K) a)⁻¹) ^ (n + 1) • dX) = 0 := by
  rw [← dX_sub_const a, inv_pow]
  exact residue_parameter_higherPole _ _ (ord_placeOfPoint_X_sub a) n hn

theorem D_eq_neg_sq_smul_D_inv (t : RatFunc K) (ht : t ≠ 0) :
    D K (RatFunc K) t = (-t ^ 2) • D K (RatFunc K) t⁻¹ :=
  (D K (RatFunc K)).leibniz_of_mul_eq_one (mul_inv_cancel₀ ht)

theorem residue_polynomial_infty [DecidableEq (RatFunc K)] (n : ℕ) :
    residue (placeInfty K) ((RatFunc.X : RatFunc K) ^ n • dX) = 0 := by
  have hform : (RatFunc.X : RatFunc K) ^ n • dX =
      -(((RatFunc.X⁻¹ : RatFunc K) ^ ((n + 1) + 1))⁻¹ •
        D K (RatFunc K) RatFunc.X⁻¹) := by
    change _ • D K (RatFunc K) RatFunc.X = _
    rw [D_eq_neg_sq_smul_D_inv _ RatFunc.X_ne_zero, smul_smul,
      mul_neg, ← pow_add, neg_smul, inv_pow, inv_inv]
  rw [hform, map_neg, residue_parameter_higherPole _ _ ord_placeInfty_X_inv (n + 1) (by omega),
    neg_zero]

theorem residue_atom_infty_simple [DecidableEq (RatFunc K)] (a : K) :
    residue (placeInfty K) ((RatFunc.X - algebraMap K (RatFunc K) a)⁻¹ • dX) = -1 := by
  let t : RatFunc K := RatFunc.X - algebraMap K (RatFunc K) a
  have ht : t ≠ 0 := X_sub_ne_zero a
  have hord : (placeInfty K).ord t⁻¹ = 1 := by
    rw [Place.ord_inv, ord_placeInfty_X_sub a, neg_neg]
  have hform : t⁻¹ • dX = -(t • D K (RatFunc K) t⁻¹) := by
    rw [show dX = D K (RatFunc K) t from (dX_sub_const a).symm,
      D_eq_neg_sq_smul_D_inv t ht, smul_smul]
    have hc : t⁻¹ * (-t ^ 2) = -t := by field_simp
    rw [hc, neg_smul]
  rw [hform, map_neg]
  congr 1
  simpa only [inv_inv] using residue_parameter_inv (placeInfty K) t⁻¹ hord

theorem residue_atom_infty_higher [DecidableEq (RatFunc K)] (a : K) (n : ℕ) (hn : 1 ≤ n) :
    residue (placeInfty K)
      (((RatFunc.X - algebraMap K (RatFunc K) a)⁻¹) ^ (n + 1) • dX) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let t : RatFunc K := RatFunc.X - algebraMap K (RatFunc K) a
  have ht : t ≠ 0 := X_sub_ne_zero a
  have hord : (placeInfty K).ord t⁻¹ = 1 := by
    rw [Place.ord_inv, ord_placeInfty_X_sub a, neg_neg]
  have hmem : t⁻¹ ∈ (placeInfty K).toValuationSubring :=
    (placeInfty K).mem_of_ord_nonneg (inv_ne_zero ht) (by omega)
  have hform : t⁻¹ ^ ((m + 1) + 1) • dX =
      -(t⁻¹ ^ m • D K (RatFunc K) t⁻¹) := by
    rw [show dX = D K (RatFunc K) t from (dX_sub_const a).symm,
      D_eq_neg_sq_smul_D_inv t ht, smul_smul]
    have hc : t⁻¹ ^ ((m + 1) + 1) * (-t ^ 2) = -(t⁻¹ ^ m) := by
      rw [pow_succ, pow_succ]
      field_simp
    rw [hc, neg_smul]
  rw [hform, map_neg]
  suffices h : residue (placeInfty K) (t⁻¹ ^ m • D K (RatFunc K) t⁻¹) = 0 by rw [h, neg_zero]
  apply residue_eq_zero_of_integral_coeff
  rw [Place.differentialCoeff_smul]
  exact mul_mem (pow_mem hmem m)
    (PerfectLocalDifferentials.differentialCoeff_D_mem RatFunc.transcendental_X _ hmem)

end RationalNativeResidues
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
