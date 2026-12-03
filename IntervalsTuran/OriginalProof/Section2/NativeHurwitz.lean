/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
The finite-sum bound is from TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_AlgebraicCurve_sum_ordDiff_D_le_two_mul_genusFF_of_isSeparable.
-/
module
public import IntervalsTuran.OriginalProof.Section2.AlgebraicallyClosedNativeRiemannRoch
public import IntervalsTuran.OriginalProof.Section2.SeparablePoleBasis
public import IntervalsTuran.OriginalProof.Section2.PerfectDerivativeOrders
public import IntervalsTuran.OriginalProof.Section2.NativeFiberDegree

/-! # Native Hurwitz inequality over the rational line

The degree is the original H1 genus and the differential is the original native
Kähler differential. The canonical degree is supplied by the proved global
residue theorem. Pole degrees retain the genuine finite separable field degree.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open KaehlerDifferential
open scoped IntermediateField
namespace NativeHurwitz

theorem sum_bound {ι : Type*} [DecidableEq ι] (f m : ι → ℤ)
    (S : Finset ι) (hS : ∀ P, P ∉ S → f P = 0) (C : ℤ) (hC : ∑ P ∈ S, f P = C)
    (Poles : Finset ι) (hPoles : ∀ P, P ∈ Poles ↔ m P < 0) (n : ℤ)
    (hn : ∑ P ∈ Poles, (-m P) = n)
    (hreg : ∀ P, 0 ≤ m P → 0 ≤ f P) (hpole : ∀ P, m P - 1 ≤ f P)
    (T : Finset ι) (hT : ∀ P ∈ T, 0 ≤ m P) (Tinf : Finset ι) (hTinf : ∀ P ∈ Tinf, m P < 0) :
    ∑ P ∈ T, f P + ∑ P ∈ Tinf, (-m P - 1) ≤ C + 2 * n := by
  set U : Finset ι := S ∪ T ∪ Poles with hU
  have hSU : S ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hTU : T ⊆ U := Finset.subset_union_right.trans Finset.subset_union_left
  have hPU : Poles ⊆ U \ T := by
    intro P hP
    rw [Finset.mem_sdiff]
    refine ⟨Finset.mem_union_right _ hP, fun hPT => ?_⟩
    have h1 := (hPoles P).mp hP
    have h2 := hT P hPT
    omega

  have hUsum : ∑ P ∈ U, f P = C := by
    rw [← hC]; exact (Finset.sum_subset hSU fun P _ hPS => hS P hPS).symm

  have hsplit : ∑ P ∈ U \ T, f P + ∑ P ∈ T, f P = ∑ P ∈ U, f P := Finset.sum_sdiff hTU

  let g : ι → ℤ := fun P => if m P < 0 then m P - 1 else 0
  have hfg : ∀ P, g P ≤ f P := fun P => by
    show (if m P < 0 then m P - 1 else 0) ≤ f P
    split_ifs with h
    · exact hpole P
    · exact hreg P (not_lt.mp h)
  have hg1 : ∑ P ∈ U \ T, g P ≤ ∑ P ∈ U \ T, f P := Finset.sum_le_sum fun P _ => hfg P
  have hg2 : ∑ P ∈ Poles, g P = ∑ P ∈ U \ T, g P := by
    refine Finset.sum_subset hPU fun P _ hP => ?_
    show (if m P < 0 then m P - 1 else 0) = 0
    rw [if_neg (fun h => hP ((hPoles P).mpr h))]
  have hg3 : ∑ P ∈ Poles, g P = ∑ P ∈ Poles, (m P - 1) :=
    Finset.sum_congr rfl fun P hP => if_pos ((hPoles P).mp hP)

  have hcard : ∑ P ∈ Poles, (1 : ℤ) = Poles.card := by simp
  have hsum1 : ∑ P ∈ Poles, (m P - 1) = -n - Poles.card := by
    rw [Finset.sum_sub_distrib, hcard, ← hn, Finset.sum_neg_distrib, neg_neg]
  have hsum2 : ∑ P ∈ Poles, (-m P - 1) = n - Poles.card := by
    rw [Finset.sum_sub_distrib, hcard, hn]

  have hTP : Tinf ⊆ Poles := fun P hP => (hPoles P).mpr (hTinf P hP)
  have hinf : ∑ P ∈ Tinf, (-m P - 1) ≤ ∑ P ∈ Poles, (-m P - 1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hTP fun P hP _ => by
      have := (hPoles P).mp hP
      omega

  have hTle : ∑ P ∈ T, f P ≤ C + n + Poles.card := by
    have := hg1; rw [← hg2, hg3, hsum1] at this
    linarith
  linarith


variable {K F : Type*} [Field K] [Field F] [Algebra K F] [IsAlgClosed K]

theorem sum_poles_eq_finrank (x : F) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F] [IsCurveOver K F] :
    ∑ P ∈ SeparablePoleBasis.inftyFiber x hx, (-P.ord x) =
      (Module.finrank K⟮x⟯ F : ℤ) := by
  rw [← SeparablePoleBasis.degree_poleDivisor x hx]
  simp only [SeparablePoleBasis.poleDivisor, map_sum, Divisor.degree_single]
  apply Finset.sum_congr rfl
  intro P hP
  rw [SeparablePoleBasis.ord_parameter_of_mem_inftyFiber x hx P hP,
    IsCurveOver.deg_eq_one_of_isAlgClosed P, Nat.cast_one, mul_one, neg_neg]

theorem sum_derivative_orders_le (x : F) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F]
    (T : Finset (Place K F)) (hT : ∀ P ∈ T, 0 ≤ P.ord x)
    (Tinf : Finset (Place K F)) (hTinf : ∀ P ∈ Tinf, P.ord x < 0) :
    ∑ P ∈ T, P.ordDifferential (D K F x) + ∑ P ∈ Tinf, (-P.ord x - 1) ≤
      2 * (genusFF K F : ℤ) - 2 + 2 * (Module.finrank K⟮x⟯ F : ℤ) := by
  classical
  haveI : IsCurveOver K F := isCurveOver_of_perfectField_of_transcendental hx inferInstance
  haveI : HasCanonicalDivisor (K := K) (F := F) :=
    PerfectDifferentialSupport.hasCanonicalDivisor hx
  haveI : ∀ P : Place K F, P.DCoordGenerates := PerfectLocalDifferentials.dCoordGenerates hx
  have hω : D K F x ≠ 0 := by
    rw [← TranscendentalKaehler.basis_apply hx]
    exact (TranscendentalKaehler.basis hx).ne_zero ()
  have hx0 : x ≠ 0 := fun h => hx (h ▸ isAlgebraic_zero)
  have hdeg := (native_degree_and_riemannRoch_of_isAlgClosed ⟨x, hx, inferInstance⟩).1 hω
  have hsum : ∑ P ∈ (canonicalDivisorOf hω).support, P.ordDifferential (D K F x) =
      2 * (genusFF K F : ℤ) - 2 := by
    rw [← hdeg, NativeFiberDegree.degree_eq_sum_support']
    exact Finset.sum_congr rfl fun P _ => (canonicalDivisorOf_apply hω P).symm
  exact sum_bound (fun P : Place K F => P.ordDifferential (D K F x)) (fun P => P.ord x)
    (canonicalDivisorOf hω).support
    (fun P hP => by simpa only [canonicalDivisorOf_apply] using
      (Finsupp.notMem_support_iff.mp hP)) _ hsum
    (SeparablePoleBasis.inftyFiber x hx)
    (fun P => (SeparablePoleBasis.ord_parameter_neg_iff_mem_inftyFiber x hx P).symm)
    _ (sum_poles_eq_finrank x hx)
    (fun P hP => PerfectLocalDifferentials.ordDifferential_D_nonneg_of_ord_nonneg hx P hP)
    (fun P => PerfectDerivativeOrders.ord_sub_one_le_ordDifferential_D hx P hx0 hω)
    T hT Tinf hTinf

theorem ord_nonneg_of_ord_sub_algebraMap_pos (P : Place K F) (x : F) (a : K)
    (h : 0 < P.ord (x - algebraMap K F a)) : 0 ≤ P.ord x := by
  exact NativeFiberDegree.ord_nonneg_of_ord_sub_algebraMap_pos P a h

theorem sum_ord_sub_one_le (x : F) (hx : Transcendental K x)
    [FiniteDimensional K⟮x⟯ F] [Algebra.IsSeparable K⟮x⟯ F]
    (T : Finset (Place K F)) (a : Place K F → K)
    (hT : ∀ P ∈ T, 0 < P.ord (x - algebraMap K F (a P)))
    (Tinf : Finset (Place K F)) (hTinf : ∀ P ∈ Tinf, P.ord x < 0) :
    ∑ P ∈ T, (P.ord (x - algebraMap K F (a P)) - 1) +
        ∑ P ∈ Tinf, (-P.ord x - 1) ≤
      2 * (genusFF K F : ℤ) - 2 + 2 * (Module.finrank K⟮x⟯ F : ℤ) := by
  have hmain := sum_derivative_orders_le x hx T
    (fun P hP => ord_nonneg_of_ord_sub_algebraMap_pos P x (a P) (hT P hP)) Tinf hTinf
  have hDx : D K F x ≠ 0 := by
    rw [← TranscendentalKaehler.basis_apply hx]
    exact (TranscendentalKaehler.basis hx).ne_zero ()
  have hloc : ∀ P ∈ T,
      P.ord (x - algebraMap K F (a P)) - 1 ≤ P.ordDifferential (D K F x) := by
    intro P hP
    have heq : D K F (x - algebraMap K F (a P)) = D K F x := by
      rw [map_sub, Derivation.map_algebraMap, sub_zero]
    have hn : x - algebraMap K F (a P) ≠ 0 := by
      intro h
      exact hx (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap (a P))
    have h := PerfectDerivativeOrders.ord_sub_one_le_ordDifferential_D hx P hn
      (by rwa [heq])
    rwa [heq] at h
  have hs := Finset.sum_le_sum hloc
  linarith

end NativeHurwitz
end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
