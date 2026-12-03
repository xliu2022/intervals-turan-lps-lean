/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GammaZeroPureTateFromGeometry
public import IntervalsTuran.OriginalProof.Section2.GammaZeroCuspBoundFromPureTate
public import IntervalsTuran.OriginalProof.Section2.LPSLocalSpectral

@[expose] public section

/-! # The cusp Hecke and fixed-137 Cayley bounds from geometric kernel counts

A kernel formula at one place above `p` suffices. The Frobenius lift is chosen
at that same place, and `2` serves as the auxiliary prime whenever `5 ≤ p`.
-/

set_option autoImplicit false
noncomputable section

open Polynomial ModularCurve.ResidualCurve

namespace IntervalsTuran.OriginalProof.Section2.LPS

/-- The geometric kernel formula for the actual residual `Γ₀(M)` Picard
Frobenius at one place above `p`. -/
def GammaZeroGeometricKernelCounts (M p : ℕ) [NeZero M] [Fact p.Prime] : Prop :=
  ∃ (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p),
    ∃ Q : ℚ[X], Q.Monic ∧ Even Q.natDegree ∧
      ∀ G : ℤ[X], G.Monic → ((G.coeff 0 : ℤ) : IsLocalRing.ResidueField A) ≠ 0 →
        Finite (aeval (R := ℤ)
          (gammaH_frobeniusPushforward A M ⊤ p hA).toIntLinearMap G).toAddMonoidHom.ker ∧
        (Nat.card (aeval (R := ℤ)
          (gammaH_frobeniusPushforward A M ⊤ p hA).toIntLinearMap G).toAddMonoidHom.ker : ℚ) =
          (G.map (Int.castRingHom ℚ)).resultant Q

/-- The kernel formula at a single place implies the weight-two cusp Hecke
bound at any nonzero level divisible by four and coprime to `p ≥ 5`. -/
theorem cuspHeckeEigenvalueBound_of_geometric_kernel_counts
    (M p : ℕ) [NeZero M] [Fact p.Prime]
    (hp : 5 ≤ p) (hpM : p.Coprime M) (h4M : 4 ∣ M)
    (hgeometry : GammaZeroGeometricKernelCounts M p) :
    CuspHeckeEigenvalueBound M p hpM := by
  obtain ⟨A, hA, hcounts⟩ := hgeometry
  obtain ⟨σ, hσ⟩ := ValuationSubring.exists_isFrobeniusAt_of_liesOverPrime
    (Fact.out : p.Prime) A hA
  letI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hp2 : p ≠ 2 := by omega
  have hpM' : ¬ p ∣ M := (Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hpM
  obtain ⟨P, hP, hpure, hPF⟩ :=
    gammaZero_exists_pure_tate_annihilator_of_geometric_kernel_counts
      A M p hA hp hpM' h4M hcounts σ hσ 2 hp2
  apply cuspHeckeEigenvalueBound_of_actual_pure_tate_annihilator
    A M p 2 hA hp hpM h4M hp2 σ hσ P hP
  · simpa only [algebraMap_int_eq] using hpure
  · simpa only [algebraMap_int_eq] using hPF

local instance : Fact (Nat.Prime 137) := ⟨by decide⟩
local instance (q : ℕ) [Fact q.Prime] : NeZero ((4 * q) ^ 2) :=
  ⟨localCuspLevel_ne_zero q⟩

/-- The geometric formula at level `(4*q)^2` gives the sharp bound on the
zero-sum space and generation for the degree-138 Cayley graph. -/
theorem cayley_spectral_and_generation_of_geometric_kernel_counts
    (q : ℕ) [Fact q.Prime] (hq : 137 < q) (hq4 : q % 4 = 1) (D : RootData q)
    (hgeometry : GammaZeroGeometricKernelCounts ((4 * q) ^ 2) 137) :
    (cayley q hq D).HasZeroSumBound (2 * Real.sqrt 137) ∧
      Subgroup.closure (generators q hq D : Set (PSL2 q)) = ⊤ := by
  have h4 : 4 ∣ (4 * q) ^ 2 := ⟨q * (4 * q), by ring⟩
  have hHecke := cuspHeckeEigenvalueBound_of_geometric_kernel_counts
    ((4 * q) ^ 2) 137 (by decide) (localCuspLevel_coprime q hq) h4 hgeometry
  have hspectral := cayley_zeroSumBound_of_heckeEigenvalues q hq hq4 D hHecke
  exact ⟨hspectral, cayley_generates_of_zeroSumBound q hq D hspectral⟩

end IntervalsTuran.OriginalProof.Section2.LPS

#print axioms IntervalsTuran.OriginalProof.Section2.LPS.cuspHeckeEigenvalueBound_of_geometric_kernel_counts
#print axioms IntervalsTuran.OriginalProof.Section2.LPS.cayley_spectral_and_generation_of_geometric_kernel_counts
