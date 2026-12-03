/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSQuaternionShell

/-!
# The actual quadratic representation count and closed quaternion shells

Representations of `137^n` by `a² + 4q²(b²+c²+d²)` correspond to integer
quaternions in the full closed shell. Choosing the sign of the nonzero odd
real coordinate gives exactly two elements for each positive closed shell.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

noncomputable section

abbrev FullReturnShell (q n : ℕ) :=
  {a : Quaternion ℤ // Quaternion.normSq a = (137 : ℤ)^n ∧ LPSParity a ∧
    (q : ℤ) ∣ a.imI ∧ (q : ℤ) ∣ a.imJ ∧ (q : ℤ) ∣ a.imK}

def signedClosedShell (q n : ℕ) : Bool × ClosedShell q n → FullReturnShell q n
  | (false, a) => ⟨a.val.val, a.val.property.1, normalizedShell_parity a.val, a.property⟩
  | (true, a) => ⟨-a.val.val, by
      refine ⟨?_, (normalizedShell_parity a.val).neg, ?_⟩
      · simpa only [Quaternion.normSq_neg] using a.val.property.1
      · simpa only [Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
          dvd_neg] using a.property⟩

theorem signedClosedShell_injective (q n : ℕ) :
    Function.Injective (signedClosedShell q n) := by
  rintro ⟨b, a⟩ ⟨c, z⟩ h
  have hv := congrArg Subtype.val h
  cases b <;> cases c
  · exact Prod.ext rfl (Subtype.ext (Subtype.ext hv))
  · have hr := congrArg QuaternionAlgebra.re hv
    have ha := a.val.property.2.1
    have hz := z.val.property.2.1
    change a.val.val.re = -z.val.val.re at hr
    omega
  · have hr := congrArg QuaternionAlgebra.re hv
    have ha := a.val.property.2.1
    have hz := z.val.property.2.1
    change -a.val.val.re = z.val.val.re at hr
    omega
  · exact Prod.ext rfl (Subtype.ext (Subtype.ext (neg_injective hv)))

theorem signedClosedShell_surjective (q n : ℕ) :
    Function.Surjective (signedClosedShell q n) := by
  intro a
  by_cases hp : 0 < a.val.re
  · exact ⟨(false, ⟨⟨a.val, a.property.1, hp, a.property.2.1.1⟩,
      a.property.2.2⟩), rfl⟩
  · have hre := Int.odd_iff.mp a.property.2.1.1
    have hn : 0 < -a.val.re := by omega
    refine ⟨(true, ⟨⟨-a.val, ?_, ?_, ?_⟩, ?_⟩), ?_⟩
    · simpa only [Quaternion.normSq_neg] using a.property.1
    · exact hn
    · exact a.property.2.1.neg.1
    · simpa only [Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg,
        dvd_neg] using a.property.2.2
    · apply Subtype.ext
      exact neg_neg a.val

def signedClosedShellEquiv (q n : ℕ) : Bool × ClosedShell q n ≃ FullReturnShell q n :=
  Equiv.ofBijective (signedClosedShell q n)
    ⟨signedClosedShell_injective q n, signedClosedShell_surjective q n⟩

instance fullReturnShellFintype (q n : ℕ) : Fintype (FullReturnShell q n) :=
  Fintype.ofEquiv (Bool × ClosedShell q n) (signedClosedShellEquiv q n)

theorem fullReturnShell_card (q n : ℕ) :
    Fintype.card (FullReturnShell q n) = 2 * closedShellCount q n := by
  rw [← Fintype.card_congr (signedClosedShellEquiv q n), Fintype.card_prod,
    Fintype.card_bool]
  rfl

abbrev QuadraticRepresentation (q n : ℕ) :=
  {x : ℤ × ℤ × ℤ × ℤ //
    returnQuadraticForm q x.1 x.2.1 x.2.2.1 x.2.2.2 = (137 : ℤ)^n}

def representationQuaternion (q : ℕ) (x : ℤ × ℤ × ℤ × ℤ) : Quaternion ℤ :=
  ⟨x.1, 2 * (q : ℤ) * x.2.1, 2 * (q : ℤ) * x.2.2.1, 2 * (q : ℤ) * x.2.2.2⟩

theorem normSq_representationQuaternion (q : ℕ) (x : ℤ × ℤ × ℤ × ℤ) :
    Quaternion.normSq (representationQuaternion q x) =
      returnQuadraticForm q x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  simp only [Quaternion.normSq_def', representationQuaternion, returnQuadraticForm]
  ring

theorem quadraticRepresentation_real_odd {q n : ℕ} (x : QuadraticRepresentation q n) :
    Odd x.val.1 := by
  have hn := x.property
  dsimp [returnQuadraticForm] at hn
  rw [mul_assoc] at hn
  have hsq := Int.sq_emod_four x.val.1
  have hp := normPower_mod_four n
  rw [Int.odd_iff]
  omega

def quadraticRepresentationToShell (q n : ℕ) (x : QuadraticRepresentation q n) :
    FullReturnShell q n :=
  ⟨representationQuaternion q x.val, by
    refine ⟨?_, ?_, ?_⟩
    · rw [normSq_representationQuaternion]
      exact x.property
    · refine ⟨quadraticRepresentation_real_odd x, ?_, ?_, ?_⟩
      · exact ⟨(q : ℤ) * x.val.2.1, by dsimp [representationQuaternion]; ring⟩
      · exact ⟨(q : ℤ) * x.val.2.2.1, by dsimp [representationQuaternion]; ring⟩
      · exact ⟨(q : ℤ) * x.val.2.2.2, by dsimp [representationQuaternion]; ring⟩
    · refine ⟨?_, ?_, ?_⟩
      · exact ⟨2 * x.val.2.1, by dsimp [representationQuaternion]; ring⟩
      · exact ⟨2 * x.val.2.2.1, by dsimp [representationQuaternion]; ring⟩
      · exact ⟨2 * x.val.2.2.2, by dsimp [representationQuaternion]; ring⟩⟩

theorem quadraticRepresentationToShell_injective (q n : ℕ) (hq : q ≠ 0) :
    Function.Injective (quadraticRepresentationToShell q n) := by
  intro x y h
  have hv := congrArg Subtype.val h
  have hr := congrArg QuaternionAlgebra.re hv
  have hi := congrArg QuaternionAlgebra.imI hv
  have hj := congrArg QuaternionAlgebra.imJ hv
  have hk := congrArg QuaternionAlgebra.imK hv
  have hc : (2 : ℤ) * q ≠ 0 := mul_ne_zero (by norm_num) (Int.natCast_ne_zero.mpr hq)
  apply Subtype.ext
  exact Prod.ext hr (Prod.ext (mul_left_cancel₀ hc hi)
    (Prod.ext (mul_left_cancel₀ hc hj) (mul_left_cancel₀ hc hk)))

theorem quadraticRepresentationToShell_surjective (q n : ℕ) (hq : Odd (q : ℤ)) :
    Function.Surjective (quadraticRepresentationToShell q n) := by
  intro a
  obtain ⟨b, hb⟩ := exists_two_mul_multiple_of_even hq a.property.2.1.2.1 a.property.2.2.1
  obtain ⟨c, hc⟩ := exists_two_mul_multiple_of_even hq a.property.2.1.2.2.1 a.property.2.2.2.1
  obtain ⟨d, hd⟩ := exists_two_mul_multiple_of_even hq a.property.2.1.2.2.2 a.property.2.2.2.2
  have he : representationQuaternion q (a.val.re, b, c, d) = a.val := by
    ext <;> dsimp [representationQuaternion]
    · exact hb.symm
    · exact hc.symm
    · exact hd.symm
  refine ⟨⟨(a.val.re, b, c, d), ?_⟩, Subtype.ext he⟩
  rw [← normSq_representationQuaternion, he]
  exact a.property.1

def quadraticRepresentationShellEquiv (q n : ℕ) [Fact q.Prime] (hq : 137 < q) :
    QuadraticRepresentation q n ≃ FullReturnShell q n :=
  Equiv.ofBijective (quadraticRepresentationToShell q n)
    ⟨quadraticRepresentationToShell_injective q n (by omega),
      quadraticRepresentationToShell_surjective q n
        ((Fact.out : q.Prime).odd_of_ne_two (by omega)).natCast⟩

theorem quadraticRepresentation_finite (q n : ℕ) [Fact q.Prime] (hq : 137 < q) :
    Finite (QuadraticRepresentation q n) :=
  Finite.of_equiv (FullReturnShell q n) (quadraticRepresentationShellEquiv q n hq).symm

/-- The ordinary number of integral representations by the displayed quadratic form. -/
def quadraticRepresentationCount (q n : ℕ) : ℕ := Nat.card (QuadraticRepresentation q n)

theorem quadraticRepresentationCount_eq_twice_closedShellCount
    (q n : ℕ) [Fact q.Prime] (hq : 137 < q) :
    quadraticRepresentationCount q n = 2 * closedShellCount q n := by
  rw [quadraticRepresentationCount, Nat.card_congr (quadraticRepresentationShellEquiv q n hq),
    Nat.card_eq_fintype_card, fullReturnShell_card]

end

end IntervalsTuran.OriginalProof.Section2.LPS
