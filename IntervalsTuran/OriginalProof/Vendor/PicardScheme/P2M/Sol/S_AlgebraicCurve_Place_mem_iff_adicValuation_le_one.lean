/- The exact upstream supplier on the already-proved native Place. -/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.NativeCore
public import IntervalsTuran.OriginalProof.Section2.PlaceOrderBasics

@[expose] public section
p2m_native_aliases

namespace P2MW.S_AlgebraicCurve_Place_mem_iff_adicValuation_le_one

theorem solution {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : AlgebraicCurve.Place K F) {f : F} :
    f ∈ v.toValuationSubring ↔ v.adicValuation f ≤ 1 :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place.mem_iff_adicValuation_le_one v

end P2MW.S_AlgebraicCurve_Place_mem_iff_adicValuation_le_one
