/- Exact pinned statement proved by the shared RegularLocalDepthCore. -/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.RegularLocalDepthCore

@[expose] public section
open IsLocalRing RingTheory
namespace P2MW.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing

theorem solution
(R : Type*) [CommRing R] [IsRegularLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (H : (Module.depth R M : WithBot ℕ∞) = ringKrullDim R) : Module.Free R M :=
  P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.No4PatchingCore.free_of_depth_eq_ringKrullDim_unconditional R M H

end P2MW.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing
#print axioms P2MW.S_Module_free_of_depth_eq_ringKrullDim_of_isRegularLocalRing.solution
