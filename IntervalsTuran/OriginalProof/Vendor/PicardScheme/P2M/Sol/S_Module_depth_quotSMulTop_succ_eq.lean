/- Exact pinned statement proved by the shared RegularLocalDepthCore. -/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.RegularLocalDepthCore

@[expose] public section
open IsLocalRing RingTheory
namespace P2MW.S_Module_depth_quotSMulTop_succ_eq

theorem solution
{R : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M]
    {x : R} (hx : x ∈ maximalIdeal R) (hxreg : IsSMulRegular M x) :
    Module.depth R (QuotSMulTop x M) + 1 = Module.depth R M :=
  P2MW.S_IsRegularLocalRing_depth_self_eq_ringKrullDim.Ws14Port.Module.depth_quotSMulTop_succ_eq M hx hxreg

end P2MW.S_Module_depth_quotSMulTop_succ_eq
#print axioms P2MW.S_Module_depth_quotSMulTop_succ_eq.solution
