/- Complete pinned residue valuation and residue scaling proofs. -/
module
public import IntervalsTuran.OriginalProof.Section2.RegularProlongationMultiDegree
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Tactic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

set_option autoImplicit false

namespace ValuationSubring

open IsLocalRing

variable {L : Type*} [Field L]

noncomputable def residueValuationSubring (A S : ValuationSubring L) (h : A ≤ S) :
    ValuationSubring (ResidueField S) :=
  ValuationSubring.ofSubring ((residue S).comp (A.inclusion S h)).range <| by
    intro x
    obtain ⟨s, rfl⟩ := residue_surjective x
    rcases A.mem_or_inv_mem (s : L) with hs | hs
    · exact Or.inl ⟨⟨s, hs⟩, rfl⟩
    · by_cases hu : IsUnit s
      · obtain ⟨u, rfl⟩ := hu
        have hinv : (((u⁻¹ : Sˣ) : S) : L) = ((u : S) : L)⁻¹ := map_units_inv S.subtype u
        refine Or.inr ⟨⟨((u⁻¹ : Sˣ) : S), hinv ▸ hs⟩, ?_⟩
        change residue S (A.inclusion S h ⟨((u⁻¹ : Sˣ) : S), hinv ▸ hs⟩) = (residue S u)⁻¹
        rw [← map_units_inv]
        rfl
      · refine Or.inl ⟨0, ?_⟩
        rw [map_zero, eq_comm, residue_eq_zero_iff]
        exact (_root_.mem_nonunits_iff.mpr hu)

noncomputable def toResidueValuationSubring (A S : ValuationSubring L) (h : A ≤ S) :
    A →+* A.residueValuationSubring S h :=
  ((residue S).comp (A.inclusion S h)).codRestrict (A.residueValuationSubring S h) fun a => ⟨a, rfl⟩

variable (A S : ValuationSubring L) (h : A ≤ S)

theorem mem_residueValuationSubring_iff {x : ResidueField S} :
    x ∈ A.residueValuationSubring S h ↔ ∃ a : A, residue S (A.inclusion S h a) = x :=
  Iff.rfl

@[simp]
theorem coe_toResidueValuationSubring (a : A) :
    (A.toResidueValuationSubring S h a : ResidueField S) = residue S (A.inclusion S h a) :=
  rfl

theorem toResidueValuationSubring_surjective :
    Function.Surjective (A.toResidueValuationSubring S h) := by
  rintro ⟨x, a, rfl⟩
  exact ⟨a, rfl⟩

theorem ker_toResidueValuationSubring :
    RingHom.ker (A.toResidueValuationSubring S h) = A.idealOfLE S h := by
  ext a
  rw [RingHom.mem_ker, ← Subtype.coe_inj, coe_toResidueValuationSubring, ZeroMemClass.coe_zero,
    residue_eq_zero_iff]
  rfl

end ValuationSubring



open IsLocalRing

namespace CompVUnitSol

variable {L : Type*} [Field L] (A S : ValuationSubring L) (h : A ≤ S)

theorem isUnit_iff (a : A) : IsUnit (A.toResidueValuationSubring S h a) ↔ IsUnit a := by
  refine ⟨fun hu => ?_, fun hu => hu.map _⟩

  obtain ⟨b, hb⟩ := A.toResidueValuationSubring_surjective S h
    ((hu.unit⁻¹ : (A.residueValuationSubring S h)ˣ) : A.residueValuationSubring S h)
  have hab : A.toResidueValuationSubring S h (a * b) = 1 := by
    rw [map_mul, hb, IsUnit.mul_val_inv]

  have hmem : a * b - 1 ∈ RingHom.ker (A.toResidueValuationSubring S h) := by
    rw [RingHom.mem_ker, map_sub, hab, map_one, sub_self]
  rw [A.ker_toResidueValuationSubring S h] at hmem
  have hmax : a * b - 1 ∈ maximalIdeal A :=
    IsLocalRing.le_maximalIdeal (Ideal.IsPrime.ne_top inferInstance) hmem
  have hunit : IsUnit (a * b) := by
    by_contra hnu
    have h1 : a * b ∈ maximalIdeal A := (IsLocalRing.mem_maximalIdeal _).mpr hnu
    have : (1 : A) ∈ maximalIdeal A := by
      have := sub_mem h1 hmax
      rwa [sub_sub_cancel] at this
    exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
      (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
  exact isUnit_of_mul_isUnit_left hunit

private theorem valuation_lt_one_iff (a : A) :
    (A.residueValuationSubring S h).valuation (residue S (A.inclusion S h a)) < 1 ↔
      A.valuation (a : L) < 1 := by
  rw [← ValuationSubring.coe_toResidueValuationSubring, ← ValuationSubring.valuation_lt_one_iff,
    ← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff, isUnit_iff]

end CompVUnitSol

theorem ValuationSubring.residueValuationSubring_valuation_lt_one_iff
    {L : Type*} [Field L] (A S : ValuationSubring L) (h : A ≤ S) (a : A) :
    (A.residueValuationSubring S h).valuation (IsLocalRing.residue S (A.inclusion S h a)) < 1 ↔
      A.valuation (a : L) < 1 :=
  CompVUnitSol.valuation_lt_one_iff A S h a

