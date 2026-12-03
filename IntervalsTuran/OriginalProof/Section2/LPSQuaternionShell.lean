/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The finite-coordinate-box construction follows the pattern in
QudeLeap/Lean-QECert, commit c0ff74952c65b48e2ba5430fc4dfa4459d120440
(Apache-2.0), QEC/Coding/ExpanderCodes/LPSQuaternionShell.lean.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSQuaternionFactor
public import IntervalsTuran.OriginalProof.Section2.LPSWalkArithmetic
public import Mathlib.Data.Int.Interval

/-!
# Actual finite quaternion shells and their central-factor recursion

`NormalizedShell n` consists of the native integer quaternions of norm
`137^n`, positive real part and odd real part. Finiteness follows from
coordinate bounds, independently of a shell-count formula.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

noncomputable section

abbrev NormalizedShell (n : ℕ) :=
  {a : Quaternion ℤ // Quaternion.normSq a = (137 : ℤ)^n ∧ 0 < a.re ∧ Odd a.re}

def quaternionBox (N : ℤ) : Finset (Quaternion ℤ) := by
  classical
  let r := Finset.Icc (-N) N
  exact (r.product (r.product (r.product r))).map (Quaternion.equivProd ℤ).symm.toEmbedding

theorem mem_quaternionBox (N : ℤ) (a : Quaternion ℤ) :
    a ∈ quaternionBox N ↔
      (-N ≤ a.re ∧ a.re ≤ N) ∧ (-N ≤ a.imI ∧ a.imI ≤ N) ∧
        (-N ≤ a.imJ ∧ a.imJ ≤ N) ∧ (-N ≤ a.imK ∧ a.imK ≤ N) := by
  simp [quaternionBox, Quaternion.equivProd, QuaternionAlgebra.equivProd]

theorem coordinate_bounds_of_normSq {N : ℤ} (hN : 0 < N) (a : Quaternion ℤ)
    (ha : Quaternion.normSq a = N) : a ∈ quaternionBox N := by
  rw [Quaternion.normSq_def'] at ha
  have bound (x : ℤ) (hx : x^2 ≤ N) : -N ≤ x ∧ x ≤ N := by
    constructor
    · by_contra h
      have h' : x < -N := lt_of_not_ge h
      nlinarith [sq_nonneg (x + 1)]
    · by_contra h
      have h' : N < x := lt_of_not_ge h
      nlinarith [sq_nonneg (x - 1)]
  apply (mem_quaternionBox N a).mpr
  exact ⟨bound a.re (by nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK]),
    bound a.imI (by nlinarith [sq_nonneg a.re, sq_nonneg a.imJ, sq_nonneg a.imK]),
    bound a.imJ (by nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imK]),
    bound a.imK (by nlinarith [sq_nonneg a.re, sq_nonneg a.imI, sq_nonneg a.imJ])⟩

def normalizedShellFinset (n : ℕ) : Finset (Quaternion ℤ) := by
  classical
  exact (quaternionBox ((137 : ℤ)^n)).filter
    (fun a => Quaternion.normSq a = (137 : ℤ)^n ∧ 0 < a.re ∧ Odd a.re)

theorem mem_normalizedShellFinset (n : ℕ) (a : Quaternion ℤ) :
    a ∈ normalizedShellFinset n ↔
      Quaternion.normSq a = (137 : ℤ)^n ∧ 0 < a.re ∧ Odd a.re := by
  classical
  rw [normalizedShellFinset, Finset.mem_filter]
  exact and_iff_right_of_imp (fun ha =>
    coordinate_bounds_of_normSq (pow_pos (by norm_num) n) a ha.1)

instance normalizedShellFintype (n : ℕ) : Fintype (NormalizedShell n) := by
  classical
  exact Fintype.ofEquiv (↥(normalizedShellFinset n))
    { toFun := fun a => ⟨a.val, (mem_normalizedShellFinset n a.val).mp a.property⟩
      invFun := fun a => ⟨a.val, (mem_normalizedShellFinset n a.val).mpr a.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem normPower_mod_four (n : ℕ) : ((137 : ℤ)^n) % 4 = 1 := by
  induction n with
  | zero => norm_num
  | succ n ih => rw [pow_succ, Int.mul_emod, ih]; norm_num

theorem normalizedShell_parity {n : ℕ} (a : NormalizedShell n) : LPSParity a.val := by
  have hn := a.property.1
  rw [Quaternion.normSq_def'] at hn
  have hr4 := Int.sq_emod_four a.val.re
  have hi4 := Int.sq_emod_four a.val.imI
  have hj4 := Int.sq_emod_four a.val.imJ
  have hk4 := Int.sq_emod_four a.val.imK
  have hp4 := normPower_mod_four n
  have hre := Int.odd_iff.mp a.property.2.2
  refine ⟨a.property.2.2, ?_, ?_, ?_⟩ <;> rw [Int.even_iff] <;> omega

abbrev ClosedShell (q n : ℕ) :=
  {a : NormalizedShell n // (q : ℤ) ∣ a.val.imI ∧
    (q : ℤ) ∣ a.val.imJ ∧ (q : ℤ) ∣ a.val.imK}

abbrev PrimitiveShell (n : ℕ) :=
  {a : NormalizedShell n // ¬ CoordinatesDvd 137 a.val}

abbrev PrimitiveClosedShell (q n : ℕ) :=
  {a : ClosedShell q n // ¬ CoordinatesDvd 137 a.val.val}

instance closedShellFintype (q n : ℕ) : Fintype (ClosedShell q n) := by
  classical
  infer_instance

instance primitiveShellFintype (n : ℕ) : Fintype (PrimitiveShell n) := by
  classical
  infer_instance

instance primitiveClosedShellFintype (q n : ℕ) : Fintype (PrimitiveClosedShell q n) := by
  classical
  infer_instance

def shellCount (n : ℕ) : ℕ := Fintype.card (NormalizedShell n)
def closedShellCount (q n : ℕ) : ℕ := Fintype.card (ClosedShell q n)
def primitiveShellCount (n : ℕ) : ℕ := Fintype.card (PrimitiveShell n)
def primitiveClosedShellCount (q n : ℕ) : ℕ := Fintype.card (PrimitiveClosedShell q n)

theorem coordinatesDvd_scale137 (a : Quaternion ℤ) : CoordinatesDvd 137 ((137 : ℤ) • a) := by
  change (137 : ℤ) ∣ 137 * a.re ∧ (137 : ℤ) ∣ 137 * a.imI ∧
    (137 : ℤ) ∣ 137 * a.imJ ∧ (137 : ℤ) ∣ 137 * a.imK
  exact ⟨dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩

def scaleShell {n : ℕ} (a : NormalizedShell n) : NormalizedShell (n + 2) :=
  ⟨(137 : ℤ) • a.val, by
    refine ⟨?_, ?_, ?_⟩
    · rw [Quaternion.normSq_smul, a.property.1]
      ring
    · change 0 < (137 : ℤ) * a.val.re
      exact mul_pos (by norm_num) a.property.2.1
    · change Odd ((137 : ℤ) * a.val.re)
      exact (by decide : Odd (137 : ℤ)).mul a.property.2.2⟩

def divideShell {n : ℕ} (a : NormalizedShell (n + 2))
    (hdiv : CoordinatesDvd 137 a.val) : NormalizedShell n :=
  ⟨divideCoordinates 137 a.val, by
    refine ⟨normSq_divideCoordinates hdiv a.property.1, ?_,
      ((normalizedShell_parity a).divide137 hdiv).1⟩
    have hr := congrArg QuaternionAlgebra.re (scale_divideCoordinates hdiv)
    change (137 : ℤ) * (divideCoordinates 137 a.val).re = a.val.re at hr
    have hp := a.property.2.1
    nlinarith⟩

theorem scaleShell_divideShell {n : ℕ} (a : NormalizedShell (n + 2))
    (hdiv : CoordinatesDvd 137 a.val) : scaleShell (divideShell a hdiv) = a :=
  Subtype.ext (scale_divideCoordinates hdiv)

theorem divideShell_scaleShell {n : ℕ} (a : NormalizedShell n) :
    divideShell (scaleShell a) (coordinatesDvd_scale137 a.val) = a := by
  apply Subtype.ext
  apply quaternion_smul_injective (s := 137) (by norm_num)
  exact scale_divideCoordinates (coordinatesDvd_scale137 a.val)

def nonprimitiveShellEquiv (n : ℕ) :
    {a : NormalizedShell (n + 2) // CoordinatesDvd 137 a.val} ≃ NormalizedShell n where
  toFun a := divideShell a.val a.property
  invFun a := ⟨scaleShell a, coordinatesDvd_scale137 a.val⟩
  left_inv a := Subtype.ext (scaleShell_divideShell a.val a.property)
  right_inv a := divideShell_scaleShell a

theorem residue_dvd_scale137_iff (q : ℕ) [Fact q.Prime] (hq : 137 < q) (x : ℤ) :
    (q : ℤ) ∣ 137 * x ↔ (q : ℤ) ∣ x := by
  constructor
  · intro h
    have hm : (137 : ZMod q) * (x : ZMod q) = 0 := by
      have h' := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
      simpa only [Int.cast_mul, Int.cast_ofNat] using h'
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      ((mul_eq_zero.mp hm).resolve_left (cast_137_ne_zero hq))
  · exact fun h => h.mul_left 137

theorem closed_return_scale137_iff (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (a : Quaternion ℤ) :
    ((q : ℤ) ∣ ((137 : ℤ) • a).imI ∧
      (q : ℤ) ∣ ((137 : ℤ) • a).imJ ∧ (q : ℤ) ∣ ((137 : ℤ) • a).imK) ↔
      (q : ℤ) ∣ a.imI ∧ (q : ℤ) ∣ a.imJ ∧ (q : ℤ) ∣ a.imK := by
  simp only [Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
    smul_eq_mul, residue_dvd_scale137_iff q hq]

def scaleClosedShell (q : ℕ) [Fact q.Prime] (hq : 137 < q) {n : ℕ}
    (a : ClosedShell q n) : ClosedShell q (n + 2) :=
  ⟨scaleShell a.val, (closed_return_scale137_iff q hq a.val.val).mpr a.property⟩

def divideClosedShell (q : ℕ) [Fact q.Prime] (hq : 137 < q) {n : ℕ}
    (a : ClosedShell q (n + 2)) (hdiv : CoordinatesDvd 137 a.val.val) : ClosedShell q n :=
  ⟨divideShell a.val hdiv, by
    apply (closed_return_scale137_iff q hq (divideCoordinates 137 a.val.val)).mp
    rw [scale_divideCoordinates hdiv]
    exact a.property⟩

def nonprimitiveClosedShellEquiv (q : ℕ) [Fact q.Prime] (hq : 137 < q) (n : ℕ) :
    {a : ClosedShell q (n + 2) // CoordinatesDvd 137 a.val.val} ≃ ClosedShell q n where
  toFun a := divideClosedShell q hq a.val a.property
  invFun a := ⟨scaleClosedShell q hq a, coordinatesDvd_scale137 a.val.val⟩
  left_inv a := Subtype.ext (Subtype.ext (scaleShell_divideShell a.val.val a.property))
  right_inv a := Subtype.ext (divideShell_scaleShell a.val)

theorem shellCount_add_two (n : ℕ) :
    shellCount (n + 2) = primitiveShellCount (n + 2) + shellCount n := by
  classical
  have he := Fintype.card_congr (nonprimitiveShellEquiv n)
  change Fintype.card (NormalizedShell (n + 2)) =
    Fintype.card {a : NormalizedShell (n + 2) // ¬ CoordinatesDvd 137 a.val} +
      Fintype.card (NormalizedShell n)
  rw [Fintype.card_subtype_compl, ← he, Nat.sub_add_cancel (Fintype.card_subtype_le _)]

theorem closedShellCount_add_two (q : ℕ) [Fact q.Prime] (hq : 137 < q) (n : ℕ) :
    closedShellCount q (n + 2) = primitiveClosedShellCount q (n + 2) + closedShellCount q n := by
  classical
  have he := Fintype.card_congr (nonprimitiveClosedShellEquiv q hq n)
  change Fintype.card (ClosedShell q (n + 2)) =
    Fintype.card {a : ClosedShell q (n + 2) // ¬ CoordinatesDvd 137 a.val.val} +
      Fintype.card (ClosedShell q n)
  rw [Fintype.card_subtype_compl, ← he, Nat.sub_add_cancel (Fintype.card_subtype_le _)]

theorem normalizedShell_zero_primitive (a : NormalizedShell 0) :
    ¬ CoordinatesDvd 137 a.val := by
  intro h
  have hn := congrArg (fun z : Quaternion ℤ => Quaternion.normSq z) (scale_divideCoordinates h)
  have ha : Quaternion.normSq a.val = 1 := by simpa only [pow_zero] using a.property.1
  rw [Quaternion.normSq_smul, ha] at hn
  omega

theorem normalizedShell_one_primitive (a : NormalizedShell 1) :
    ¬ CoordinatesDvd 137 a.val :=
  norm137_not_coordinatesDvd (by simpa only [pow_one] using a.property.1)

def primitiveClosedShellZeroEquiv (q : ℕ) : PrimitiveClosedShell q 0 ≃ ClosedShell q 0 where
  toFun a := a.val
  invFun a := ⟨a, normalizedShell_zero_primitive a.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

def primitiveClosedShellOneEquiv (q : ℕ) : PrimitiveClosedShell q 1 ≃ ClosedShell q 1 where
  toFun a := a.val
  invFun a := ⟨a, normalizedShell_one_primitive a.val⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem closedShellCount_zero_eq_primitive (q : ℕ) :
    closedShellCount q 0 = primitiveClosedShellCount q 0 :=
  (Fintype.card_congr (primitiveClosedShellZeroEquiv q)).symm

theorem closedShellCount_one (q : ℕ) : closedShellCount q 1 = primitiveClosedShellCount q 1 :=
  (Fintype.card_congr (primitiveClosedShellOneEquiv q)).symm

theorem normalizedShell_zero_eq_one (a : NormalizedShell 0) : a.val = 1 := by
  rcases eq_one_or_neg_one_of_normSq_eq_one
      (by simpa only [pow_zero] using a.property.1) (normalizedShell_parity a) with h | h
  · exact h
  · have hp := a.property.2.1
    rw [h] at hp
    norm_num at hp

def oneNormalizedShell : NormalizedShell 0 := ⟨1, by norm_num⟩

def closedShellZeroEquiv (q : ℕ) : ClosedShell q 0 ≃ PUnit.{1} where
  toFun _ := PUnit.unit
  invFun _ := ⟨oneNormalizedShell, by
    change (q : ℤ) ∣ 0 ∧ (q : ℤ) ∣ 0 ∧ (q : ℤ) ∣ 0
    simp⟩
  left_inv a := Subtype.ext (Subtype.ext (normalizedShell_zero_eq_one a.val).symm)
  right_inv _ := rfl

theorem closedShellCount_zero (q : ℕ) : closedShellCount q 0 = 1 := by
  have h := Fintype.card_congr (closedShellZeroEquiv q)
  simpa only [closedShellCount, Fintype.card_punit] using h

end

end IntervalsTuran.OriginalProof.Section2.LPS
