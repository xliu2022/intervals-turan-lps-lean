/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSGenerators
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The order of the actual projective special linear group

This identifies the actual group cardinality, independently of any
connectivity or spectral theorem for the LPS generators.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped MatrixGroups

theorem card_SL2 (q : ℕ) [Fact q.Prime] (hq : 2 < q) :
    Nat.card (SL2 q) = q * (q^2 - 1) := by
  have h := Matrix.card_SL_field (𝔽 := ZMod q) 2
  simp only [ZMod.card, Fin.prod_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one] at h
  have hs : q^2 - q = q * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, pow_two, mul_one]
  rw [hs] at h
  have hm : (q^2 - 1) * (q * (q - 1)) = (q * (q^2 - 1)) * (q - 1) := by ring
  rw [hm, Nat.mul_div_cancel _ (by omega : 0 < q - 1)] at h
  exact h

theorem card_center_SL2 (q : ℕ) [Fact q.Prime] (hq : 2 < q) :
    Nat.card (Subgroup.center (SL2 q)) = 2 := by
  have he := Nat.card_congr
    (Matrix.SpecialLinearGroup.center_equiv_rootsOfUnity' (R := ZMod q) (0 : Fin 2)).toEquiv
  simp only [Fintype.card_fin] at he
  rw [he]
  exact (IsPrimitiveRoot.neg_one (R := ZMod q) q (by omega)).card_rootsOfUnity

theorem card_PSL2 (q : ℕ) [Fact q.Prime] (hq : 2 < q) :
    Nat.card (PSL2 q) = q * (q^2 - 1) / 2 := by
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (Subgroup.center (SL2 q))
  rw [card_SL2 q hq, card_center_SL2 q hq] at h
  change q * (q^2 - 1) = Nat.card (PSL2 q) * 2 at h
  rw [h, Nat.mul_div_cancel _ (by decide : 0 < 2)]

end IntervalsTuran.OriginalProof.Section2.LPS
