/-
The prime modular polynomial, the actual Hasse nonmembership argument, and
the divisor-level degree induction give the full modular function field
degree in positive characteristic away from the level.
-/
module
public import IntervalsTuran.OriginalProof.Section2.ModularFullDegreeInduction
public import IntervalsTuran.OriginalProof.Section2.PrimeModularNonMembershipPositiveCharacteristic
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open IntermediateField
namespace ModularCurve

theorem modularFullDegree_of_isAlgClosed
    (K : Type*) [Field K] [IsAlgClosed K] (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ]
    (M : ℕ) [NeZero M] (hℓM : ¬ ℓ ∣ M) :
    relfinrank (IntermediateField.adjoin K ({jqModC K} : Set (LaurentSeries K)))
      (modularFunctionFieldFullC K M) = dedekindPsi M := by
  haveI : NeZero (M : K) := ⟨fun h => hℓM ((CharP.cast_eq_zero_iff K ℓ M).mp h)⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K M
  have hzu : IsUnit z := hz.isUnit (NeZero.ne M)
  have hu : IsPrimitiveRoot ((hzu.unit : Kˣ) : K) M := by
    rw [hzu.unit_spec]
    exact hz
  have hbase : ∀ (p : ℕ) [Fact p.Prime], p ∣ M →
      jqNModC K p ∉ IntermediateField.adjoin K ({jqModC K} : Set (LaurentSeries K)) := by
    intro p _ hpM
    apply StarBank.starBank (ℓ := ℓ)
    intro hpℓ
    exact hℓM (hpℓ ▸ hpM)
  obtain ⟨hdegree, hgen⟩ := package_of_socket M hzu.unit hu hbase M dvd_rfl
  have hgen' : modularFunctionFieldC K M = modularFunctionFieldFullC K M := hgen
  rw [← hgen', modularFunctionFieldC, Set.pair_comm, IntervalsTuran.OriginalProof.Section2.ModularFullDegreeInduction.Source.ModularCurve.W1.relfinrank_adjoin_insert]
  exact hdegree

end ModularCurve
#print axioms ModularCurve.modularFullDegree_of_isAlgClosed
