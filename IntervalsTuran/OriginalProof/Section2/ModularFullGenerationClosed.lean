/- Degree and two-generator statements over an algebraically closed field,
deduced from the proved prime nonmembership and divisor-level induction. -/
module
public import IntervalsTuran.OriginalProof.Section2.ModularFullDegreePositiveCharacteristic
public import IntervalsTuran.OriginalProof.Section2.PrimeModularNonMembership

@[expose] public section
set_option autoImplicit false
noncomputable section
open IntermediateField
namespace ModularCurve

theorem prime_nonmembership_of_natCast_ne_zero
    (K : Type*) [Field K] (p : ℕ) [Fact p.Prime] (hpK : (p : K) ≠ 0) :
    jqNModC K p ∉ K⟮jqModC K⟯ := by
  rcases CharP.exists' K with hK | ⟨ℓ, hℓ, hKℓ⟩
  · haveI := hK
    exact jqNModC_prime_not_mem_adjoin_of_charZero p
  · haveI := hℓ
    haveI := hKℓ
    refine StarBank.starBank (ℓ := ℓ) ?_
    rintro rfl
    exact hpK (CharP.cast_eq_zero K p)

theorem fullPackage_of_isAlgClosed
    (K : Type*) [Field K] [IsAlgClosed K] (M : ℕ) [NeZero M] (hM : (M : K) ≠ 0) :
    Module.finrank K⟮jqModC K⟯ K⟮jqModC K⟯⟮jqNModC K M⟯ = dedekindPsi M ∧
      modularFunctionFieldC K M = modularFunctionFieldFullC K M := by
  haveI : NeZero (M : K) := ⟨hM⟩
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K M
  have hu := hz.isUnit (NeZero.ne M)
  have hζ : IsPrimitiveRoot (hu.unit : K) M := by
    rw [hu.unit_spec]
    exact hz
  apply package_of_socket M hu.unit hζ _ M dvd_rfl
  intro p _ hpM
  apply prime_nonmembership_of_natCast_ne_zero K p
  obtain ⟨n, hn⟩ := hpM
  intro hp
  apply hM
  rw [hn, Nat.cast_mul, hp, zero_mul]

end ModularCurve
#print axioms ModularCurve.fullPackage_of_isAlgClosed
