/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSGenerators

/-!
# Simplicity of the fixed-prime LPS generator set

The quotient by the center identifies determinant-one matrices precisely
up to a sign. Small integer-coordinate bounds and positive real parts
prevent collisions between the `138` normalized quaternion generators.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped Quaternion MatrixGroups

theorem int_cast_injective_small {q : ℕ} (hq : 22 < q) {a b : ℤ}
    (ha : -11 ≤ a ∧ a ≤ 11) (hb : -11 ≤ b ∧ b ≤ 11)
    (heq : (a : ZMod q) = (b : ZMod q)) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b q).mp heq
  have hqz : (22 : ℤ) < q := by exact_mod_cast hq
  have habs : |b - a| < (q : ℤ) := abs_lt.mpr ⟨by omega, by omega⟩
  have habs' : ((b - a).natAbs : ℤ) < (q : ℤ) := by
    simpa only [Int.natCast_natAbs] using habs
  have hn : (b - a).natAbs < (q : ℤ).natAbs := by exact_mod_cast habs'
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hn
  omega

theorem generator_reduction_injective {q : ℕ} (hq : 137 < q) :
    Function.Injective (fun a : IntegerGenerator => reduceQuaternion (R := ZMod q) a.val) := by
  intro a b h
  have ha := coordinate_bounds ((mem_integerGenerators_iff _).mp a.property)
  have hb := coordinate_bounds ((mem_integerGenerators_iff _).mp b.property)
  apply Subtype.ext
  apply Quaternion.ext
  · exact int_cast_injective_small (by omega) ⟨by omega, ha.1.2⟩ ⟨by omega, hb.1.2⟩
      (congrArg QuaternionAlgebra.re h)
  · exact int_cast_injective_small (by omega) ha.2.1 hb.2.1
      (congrArg QuaternionAlgebra.imI h)
  · exact int_cast_injective_small (by omega) ha.2.2.1 hb.2.2.1
      (congrArg QuaternionAlgebra.imJ h)
  · exact int_cast_injective_small (by omega) ha.2.2.2 hb.2.2.2
      (congrArg QuaternionAlgebra.imK h)

theorem generator_reduction_ne_neg {q : ℕ} (hq : 137 < q)
    (a b : IntegerGenerator) :
    reduceQuaternion (R := ZMod q) a.val ≠ -reduceQuaternion b.val := by
  intro h
  have ha := coordinate_bounds ((mem_integerGenerators_iff _).mp a.property)
  have hb := coordinate_bounds ((mem_integerGenerators_iff _).mp b.property)
  have hre : (a.val.re : ZMod q) = ((-b.val.re : ℤ) : ZMod q) := by
    simpa only [reduceQuaternion, Quaternion.re_neg, Int.cast_neg] using
      congrArg QuaternionAlgebra.re h
  have heq := int_cast_injective_small (by omega : 22 < q)
    ⟨by omega, ha.1.2⟩ (show -11 ≤ -b.val.re ∧ -b.val.re ≤ 11 by omega) hre
  omega

theorem generator_reduction_not_scalar {q : ℕ} (hq : 137 < q)
    (a : IntegerGenerator) (r : ZMod q) :
    reduceQuaternion (R := ZMod q) a.val ≠ (r : Quaternion (ZMod q)) := by
  intro h
  have ha := coordinate_bounds ((mem_integerGenerators_iff _).mp a.property)
  have hi : a.val.imI = 0 := int_cast_injective_small (q := q) (by omega) ha.2.1
    (by norm_num) (by simpa [reduceQuaternion] using congrArg QuaternionAlgebra.imI h)
  have hj : a.val.imJ = 0 := int_cast_injective_small (q := q) (by omega) ha.2.2.1
    (by norm_num) (by simpa [reduceQuaternion] using congrArg QuaternionAlgebra.imJ h)
  have hk : a.val.imK = 0 := int_cast_injective_small (q := q) (by omega) ha.2.2.2
    (by norm_num) (by simpa [reduceQuaternion] using congrArg QuaternionAlgebra.imK h)
  have hn := normSq_eq_of_mem a.property
  simp only [Quaternion.normSq_def', hi, hj, hk, zero_pow (by decide : 2 ≠ 0), add_zero] at hn
  have hs : a.val.re^2 ≤ (11 : ℤ)^2 :=
    (sq_le_sq₀ (by omega) (by norm_num)).mpr ha.1.2
  omega

theorem project_eq_matrix_eq_or_neg {q : ℕ} [Fact q.Prime] (A B : SL2 q)
    (h : project q A = project q B) :
    (A : Matrix (Fin 2) (Fin 2) (ZMod q)) = B ∨
      (A : Matrix (Fin 2) (Fin 2) (ZMod q)) = -(B : Matrix (Fin 2) (Fin 2) (ZMod q)) := by
  have hc : A / B ∈ Subgroup.center (SL2 q) := QuotientGroup.eq_iff_div_mem.mp h
  obtain ⟨r, hr, hscalar⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp hc
  have hr2 : r^2 = 1 := by simpa only [Fintype.card_fin] using hr
  have heq : r • (B : Matrix (Fin 2) (Fin 2) (ZMod q)) = A := by
    rw [Matrix.smul_eq_diagonal_mul]
    change Matrix.scalar (Fin 2) r * (B : Matrix (Fin 2) (Fin 2) (ZMod q)) = A
    rw [hscalar, ← Matrix.SpecialLinearGroup.coe_mul, div_mul_cancel]
  rcases sq_eq_one_iff.mp hr2 with hr | hr
  · left
    simpa only [hr, one_smul] using heq.symm
  · right
    simpa only [hr, neg_one_smul] using heq.symm

theorem cast_two_ne_zero {q : ℕ} (hq : 137 < q) : (2 : ZMod q) ≠ 0 := by
  change ¬((2 : ℕ) : ZMod q) = 0
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)

theorem generatorPSL_injective (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    Function.Injective (generatorPSL q hq D) := by
  intro a b h
  have hm := project_eq_matrix_eq_or_neg (generatorSL q hq D a) (generatorSL q hq D b) h
  rcases hm with hm | hm
  · have hm' := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => D.scale • M) hm
    have hi : integerMatrixHom D.imag D.imag_sq a.val = integerMatrixHom D.imag D.imag_sq b.val := by
      simpa only [generatorSL, smul_smul, mul_inv_cancel₀ (D.scale_ne_zero hq), one_smul] using hm'
    exact generator_reduction_injective hq
      (matrixRep_injective D.imag D.imag_sq (cast_two_ne_zero hq) hi)
  · have hm' := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => D.scale • M) hm
    have hi : integerMatrixHom D.imag D.imag_sq a.val = -integerMatrixHom D.imag D.imag_sq b.val := by
      simpa only [generatorSL, smul_neg, smul_smul,
        mul_inv_cancel₀ (D.scale_ne_zero hq), one_smul] using hm'
    have hred : reduceQuaternion (R := ZMod q) a.val = -reduceQuaternion b.val := by
      apply matrixRep_injective D.imag D.imag_sq (cast_two_ne_zero hq)
      change integerMatrixHom D.imag D.imag_sq a.val =
        matrixHom D.imag D.imag_sq (-reduceQuaternion b.val)
      rw [map_neg]
      exact hi
    exact False.elim (generator_reduction_ne_neg hq a b hred)

theorem generatorPSL_ne_one (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (a : IntegerGenerator) : generatorPSL q hq D a ≠ 1 := by
  intro h
  have hm := project_eq_matrix_eq_or_neg (generatorSL q hq D a) 1
    (by simpa only [generatorPSL, map_one] using h)
  rcases hm with hm | hm
  · have hm' := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => D.scale • M) hm
    have hi : integerMatrixHom D.imag D.imag_sq a.val = D.scale • 1 := by
      simpa only [generatorSL, Matrix.SpecialLinearGroup.coe_one, smul_smul,
        mul_inv_cancel₀ (D.scale_ne_zero hq), one_smul] using hm'
    apply generator_reduction_not_scalar hq a D.scale
    apply matrixRep_injective D.imag D.imag_sq (cast_two_ne_zero hq)
    rw [matrixRep_coe]
    exact hi
  · have hm' := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod q) => D.scale • M) hm
    have hi : integerMatrixHom D.imag D.imag_sq a.val = (-D.scale) • 1 := by
      simpa only [generatorSL, Matrix.SpecialLinearGroup.coe_one, smul_neg, neg_smul,
        smul_smul, mul_inv_cancel₀ (D.scale_ne_zero hq), one_smul] using hm'
    apply generator_reduction_not_scalar hq a (-D.scale)
    apply matrixRep_injective D.imag D.imag_sq (cast_two_ne_zero hq)
    rw [matrixRep_coe]
    exact hi

theorem generators_card (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    (generators q hq D).card = 138 := by
  classical
  rw [generators, Finset.card_image_of_injective _ (generatorPSL_injective q hq D),
    Finset.card_univ]
  simpa only [IntegerGenerator, Fintype.card_coe] using integerGenerators_card

theorem one_not_mem_generators (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) :
    (1 : PSL2 q) ∉ generators q hq D := by
  classical
  intro h
  obtain ⟨a, _, ha⟩ := Finset.mem_image.mp h
  exact generatorPSL_ne_one q hq D a ha

end IntervalsTuran.OriginalProof.Section2.LPS
