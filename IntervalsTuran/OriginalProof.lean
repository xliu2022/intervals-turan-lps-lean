module

public import IntervalsTuran.OriginalProof.Main
public import IntervalsTuran.OriginalProof.ArithmeticReduction
public import IntervalsTuran.OriginalProof.WeakArithmeticReduction
public import IntervalsTuran.OriginalProof.HeckeArithmeticReduction
public import IntervalsTuran.OriginalProof.Section2.CuspHeckeGeometricBridge
public import IntervalsTuran.OriginalProof.SpectralReduction
public import IntervalsTuran.OriginalProof.Section2.SpectralConnectivity

public import IntervalsTuran.OriginalProof.Unconditional

/-!
# Original-paper proof of the terminal interval

`IntervalsTuran.OriginalProof.main_theorem` specializes the weight-two Hecke
bound at 137 and uses the original arithmetic reduction and Sections 3–5.
The separate conditional reductions are also exported for reuse.
-/
