/-
Existence of a place above p for the actual coefficient field of the LPS proof.
-/
module
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.Data.ZMod.Basic
public import IntervalsTuran.OriginalProof.Vendor.TianyiFrobenius.Basic

@[expose] public section
set_option autoImplicit false
universe u
namespace ValuationSubring

/-- A characteristic-zero field has a valuation subring in which p is a
nonunit. Dominate the reduction kernel on its prime subring. -/
theorem exists_liesOverPrime_charZero
    (K : Type u) [Field K] [CharZero K] (p : ℕ) [Fact p.Prime] :
    ∃ A : ValuationSubring K, A.LiesOverPrime p := by
  classical
  let i := Int.castRingHom K
  let e : ℤ ≃+* i.range := RingEquiv.ofBijective i.rangeRestrict
    ⟨fun x y h => Int.cast_injective (congrArg Subtype.val h), i.rangeRestrict_surjective⟩
  let red : i.range →+* ZMod p := (Int.castRingHom (ZMod p)).comp e.symm.toRingHom
  obtain ⟨A, _, hmem⟩ := (RingHom.ker red).image_subset_nonunits_valuationSubring (RingHom.ker_ne_top red)
  have hp : e (p : ℤ) ∈ RingHom.ker red := by
    change ((e.symm (e (p : ℤ)) : ℤ) : ZMod p) = 0
    simp
  refine ⟨A, hmem ⟨e (p : ℤ), hp, ?_⟩⟩
  change ((p : ℤ) : K) = (p : K)
  exact Int.cast_natCast p

end ValuationSubring
end
#print axioms ValuationSubring.exists_liesOverPrime_charZero
