/-
The fixed-137 Cayley bound from the represented Picard functor of the
corresponding residual modular curve and the two geometric degree laws.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GammaHPicardPresentation
public import IntervalsTuran.OriginalProof.Section2.LPSFromGeometricKernelCounts

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
open CategoryTheory AlgebraicGeometry ModularCurve ModularCurve.ResidualCurve
open IntervalsTuran.OriginalProof.PicardFrobenius
namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- A single prime above p and a pointed Picard presentation of its residual
modular curve, including the two degree laws. -/
def GammaZeroPicardModel (M p : ℕ) [NeZero M] [Fact p.Prime] : Prop :=
  ∃ (A : ValuationSubring (AlgebraicClosure ℚ)) (_ : A.LiesOverPrime p),
    gammaHPicardPresentation A M ⊤


theorem geometric_kernel_counts_of_picard_model (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hmodel : GammaZeroPicardModel M p) : GammaZeroGeometricKernelCounts M p := by
  obtain ⟨A, hA, presentation⟩ := hmodel
  exact ⟨A, hA, gammaH_kernel_counts_of_picard_presentation A M ⊤ p hA presentation⟩

local instance : Fact (Nat.Prime 137) := ⟨by decide⟩
local instance (q : ℕ) [Fact q.Prime] : NeZero ((4 * q) ^ 2) := ⟨localCuspLevel_ne_zero q⟩

/-- At degree 138, the Picard presentation and its degree laws imply the
sharp zero-sum spectral bound and generation on the same Cayley graph. -/
theorem cayley_spectral_and_generation_of_picard_model
    (q : ℕ) [Fact q.Prime] (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q)
    (hmodel : GammaZeroPicardModel ((4 * q) ^ 2) 137) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ :=
  cayley_spectral_and_generation_of_geometric_kernel_counts q hq hq4 D
    (geometric_kernel_counts_of_picard_model _ _ hmodel)

end IntervalsTuran.OriginalProof.Section2.LPS
#print axioms IntervalsTuran.OriginalProof.Section2.LPS.geometric_kernel_counts_of_picard_model
#print axioms IntervalsTuran.OriginalProof.Section2.LPS.cayley_spectral_and_generation_of_picard_model
