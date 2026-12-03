/- Coefficient injection for arbitrary coefficient rings, including ℤ → ℚ. -/
module
public import IntervalsTuran.OriginalProof.Section2.LaurentCoefficientField
@[expose] public section
namespace ModularCurve
theorem coeffMap_injective_of_injective {R S : Type*} [CommRing R] [CommRing S]
    {f : R →+* S} (hf : Function.Injective f) : Function.Injective (coeffMap f) := by
  intro x y h
  ext n
  exact hf (congrArg (fun z : LaurentSeries S => z.coeff n) h)
end ModularCurve
