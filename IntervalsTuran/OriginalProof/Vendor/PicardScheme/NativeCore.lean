/-
The original Picard scheme branch uses precisely the already-verified native
place, divisor, order, and Pic0 definitions. The following aliases change only
Lean name resolution. No new place or Picard-group carrier is introduced.
-/
module
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurvePicard
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveStructure
public import IntervalsTuran.OriginalProof.Section2.RationalFunctionPlaces
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
@[expose] public section
p2m_native_aliases

-- These are reflexivity checks of the actual carriers, not supplied assumptions.
example (K F : Type*) [Field K] [Field F] [Algebra K F] :
    AlgebraicCurve.Place K F =
      IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Place K F := rfl
example (K F : Type*) [Field K] [Field F] [Algebra K F] :
    AlgebraicCurve.Pic0 K F =
      IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.Pic0 K F := rfl
