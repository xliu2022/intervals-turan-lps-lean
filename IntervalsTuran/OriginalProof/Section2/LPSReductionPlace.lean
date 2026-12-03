/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.TianyiFrobenius.ResidueField
public import Mathlib.Algebra.CharP.Basic

/-!
# Actual reduction places and Frobenius witnesses

The ported existence theorem supplies a valuation subring of the algebraic
closure of Q and a Frobenius lift. The same valuation subring supplies the
algebraically closed residue field of characteristic p. A different prime r
is nonzero there, as required by the torsion-purity theorem.

These are actual arithmetic witnesses; this file does not assume a chosen
place or Frobenius lift. Modular-curve reduction and purity are separate
geometric inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace IntervalsTuran.OriginalProof.Section2.LPS

open IsLocalRing

/-- A different prime stays nonzero in the actual residue field. -/
theorem auxiliary_prime_ne_zero_in_residue
    (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r)
    (A : ValuationSubring (AlgebraicClosure ℚ)) (hA : A.LiesOverPrime p) :
    (r : ResidueField A) ≠ 0 := by
  let : CharP (ResidueField A) p :=
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA
  intro hzero
  have hdiv : p ∣ r := (CharP.cast_eq_zero_iff (ResidueField A) p r).mp hzero
  exact hpr ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime)
    (Fact.out : r.Prime)).mp hdiv)

/-- One actual place supplies all field and Frobenius data needed by the
reduction-to-Tate argument. The two field properties can be installed as
local instances at a geometric application. -/
theorem exists_frobenius_place_of_distinct_primes
    (p r : ℕ) [Fact p.Prime] [Fact r.Prime] (hpr : p ≠ r) :
    ∃ (A : ValuationSubring (AlgebraicClosure ℚ))
      (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ),
      A.LiesOverPrime p ∧ A.IsFrobeniusAt σ p ∧
      IsAlgClosed (ResidueField A) ∧ CharP (ResidueField A) p ∧
      (r : ResidueField A) ≠ 0 := by
  obtain ⟨A, hA, σ, hσ⟩ :=
    ValuationSubring.exists_isFrobeniusAt_rat p (Fact.out : p.Prime)
  exact ⟨A, σ, hA, hσ, ValuationSubring.isAlgClosed_residueField A,
    ValuationSubring.charP_residueField_of_liesOverPrime p A hA,
    auxiliary_prime_ne_zero_in_residue p r hpr A hA⟩

end IntervalsTuran.OriginalProof.Section2.LPS
