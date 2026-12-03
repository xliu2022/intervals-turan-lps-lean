/- Exact original adelic/cohomology contracts, supplied on native definitions. -/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.NativeCore
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_AdelicIndex
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveCohomology

@[expose] public section
p2m_native_aliases

namespace AlgebraicCurve.NativeCechInterfaces

theorem mem_adeleSpace_iff_mem_repartitions {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] {α : Place K F → F} :
    α ∈ adeleSpace K F ↔ α ∈ repartitions K F :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.mem_adeleSpace_iff_mem_repartitions

theorem mem_repartitionsOf_iff_coe_mem_adeleBdd {K F : Type*} [Field K] [Field F] [Algebra K F]
    {D : Divisor K F} {α : ↥(repartitions K F)} :
    α ∈ repartitionsOf D ↔ (α : Place K F → F) ∈ adeleBdd D :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.mem_repartitionsOf_iff_coe_mem_adeleBdd

theorem indexOfSpecialty_eq_finrank_H1 {K F : Type*} [Field K] [Field F] [Algebra K F]
    [HasPrincipalDivisors K F] (D : Divisor K F) :
    indexOfSpecialty D = Module.finrank K (H1 D) :=
  IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.indexOfSpecialty_eq_finrank_H1 D

end AlgebraicCurve.NativeCechInterfaces

#print axioms AlgebraicCurve.NativeCechInterfaces.mem_adeleSpace_iff_mem_repartitions
#print axioms AlgebraicCurve.NativeCechInterfaces.mem_repartitionsOf_iff_coe_mem_adeleBdd
#print axioms AlgebraicCurve.NativeCechInterfaces.indexOfSpecialty_eq_finrank_H1
