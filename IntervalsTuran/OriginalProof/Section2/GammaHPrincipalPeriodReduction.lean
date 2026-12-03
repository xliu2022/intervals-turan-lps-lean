/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/

module

public import IntervalsTuran.OriginalProof.Section2.PrincipalPeriodReduction
public import IntervalsTuran.OriginalProof.Section2.LPSActualPeriodBridge

@[expose] public section

/-!
# Principal-level rank input for the actual LPS period bridge

The existing bridge works on the actual lattice for `CohCarrier.GammaH N ⊤`.
These results reduce its remaining parabolic-rank premise to the same-level
principal congruence subgroup. More generally the rank transfer works for
every `GammaH N H`. No Hecke stability, Tate comparison, reduction or purity
premise is supplied by this reduction.
-/

set_option autoImplicit false

open scoped MatrixGroups
open Module CongruenceSubgroup

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- Supply the parabolic-rank premise for any actual GammaH from the principal
congruence subgroup at the same level. -/
theorem parabolic_rank_bound_GammaH_of_principal_rank_bound
    (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (hprincipal : finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (Gamma N) ℤ) ≤
      2 * finrank ℂ (CuspForm (Gamma N) 2)) :
    finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (CohCarrier.GammaH N H) ℤ) ≤
      2 * finrank ℂ (CuspForm (CohCarrier.GammaH N H) 2) :=
  PrincipalPeriodReduction.rank_bound_of_principal_rank_bound N
    (CohCarrier.GammaH N H) (CuspForm.Gamma_le_GammaH N H) hprincipal

/-- Use the actual period lattice and its existing integer basis at the exact
GammaH-top group used by the LPS spectral bridge. -/
theorem actual_period_basis_linearIndependent_of_principal_rank_bound
    (N : ℕ) [NeZero N]
    (hprincipal : finrank ℤ (ModularCurve.Period.parabolicHoms ℤ (Gamma N) ℤ) ≤
      2 * finrank ℂ (CuspForm (Gamma N) 2)) :
    LinearIndependent ℝ (fun i =>
      (ActualPeriodLattice.periodLatticeBasis (CohCarrier.GammaH N ⊤) i :
        Module.Dual ℂ (CuspForm (CohCarrier.GammaH N ⊤) 2))) :=
  ActualPeriodRank.linearIndependent_periodLatticeBasis_of_parabolic_rank_le
    (CohCarrier.GammaH N ⊤)
    (parabolic_rank_bound_GammaH_of_principal_rank_bound N ⊤ hprincipal)

end IntervalsTuran.OriginalProof.Section2.LPS
