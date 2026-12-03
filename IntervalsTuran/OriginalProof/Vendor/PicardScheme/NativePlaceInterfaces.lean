/- Exact original elementary place contracts on the same native places. -/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.NativeCore
public import IntervalsTuran.OriginalProof.Section2.PlaceApproximation
public import IntervalsTuran.OriginalProof.Section2.PlaceFiniteSupport
public import IntervalsTuran.OriginalProof.Section2.DivisorFunctionSpace

@[expose] public section
p2m_native_aliases
set_option autoImplicit false

namespace AlgebraicCurve.Place

theorem exists_forall_ord_eq_finset
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (S : Finset (Place K F)) (n : Place K F → ℤ) :
    ∃ g : F, g ≠ 0 ∧ ∀ v ∈ S, v.ord g = n v :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.exists_forall_ord_eq S n

theorem ord_add_eq_of_lt
    {K F : Type*} [Field K] [Field F] [Algebra K F] (v : Place K F)
    {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (h : v.ord f < v.ord g) :
    v.ord (f + g) = v.ord f := by
  have hval : v.adicValuation g < v.adicValuation f := by
    rw [v.adicValuation_eq_exp_neg_ord hg, v.adicValuation_eq_exp_neg_ord hf,
      WithZero.exp_lt_exp]
    omega
  unfold Place.ord
  rw [v.adicValuation.map_add_eq_of_lt_left hval]

end AlgebraicCurve.Place

namespace AlgebraicCurve.NativePlaceInterfaces

theorem min_ord_le_ord_add {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) {f g : F} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0) :
    min (v.ord f) (v.ord g) ≤ v.ord (f + g) :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.min_ord_le_ord_add v hf hg hfg

theorem mem_of_ord_nonneg {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) {f : F} (hf : f ≠ 0) (h : 0 ≤ v.ord f) :
    f ∈ v.toValuationSubring :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.mem_of_ord_nonneg v hf h

theorem ord_nonneg_of_mem {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) {f : F} (hf : f ∈ v.toValuationSubring) : 0 ≤ v.ord f :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.ord_nonneg_of_mem v hf

theorem ord_neg {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (f : F) : v.ord (-f) = v.ord f :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.ord_neg v f

theorem ord_algebraMap {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : Place K F) (c : K) : v.ord (algebraMap K F c) = 0 :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.ord_algebraMap v c

end AlgebraicCurve.NativePlaceInterfaces

#print axioms AlgebraicCurve.Place.exists_forall_ord_eq_finset
#print axioms AlgebraicCurve.Place.ord_add_eq_of_lt
#print axioms AlgebraicCurve.NativePlaceInterfaces.min_ord_le_ord_add
#print axioms AlgebraicCurve.NativePlaceInterfaces.mem_of_ord_nonneg
#print axioms AlgebraicCurve.NativePlaceInterfaces.ord_nonneg_of_mem
#print axioms AlgebraicCurve.NativePlaceInterfaces.ord_neg
#print axioms AlgebraicCurve.NativePlaceInterfaces.ord_algebraMap
