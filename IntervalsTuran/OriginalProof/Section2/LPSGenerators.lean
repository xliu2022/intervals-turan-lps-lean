/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSMatrix

/-!
# Actual LPS elements in the projective special linear group

The square roots needed for the original construction follow from the
congruence `q ≡ 1 (mod 548)` by quadratic reciprocity. The normalized
matrices below are actual elements of mathlib's `SL(2, ZMod q)`, and their
images lie in its quotient by the center.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped Quaternion MatrixGroups

abbrev IntegerGenerator := ↥integerGenerators

def conjugateGenerator (a : IntegerGenerator) : IntegerGenerator :=
  ⟨star a.val, star_mem_integerGenerators a.property⟩

@[simp] theorem conjugateGenerator_involutive (a : IntegerGenerator) :
    conjugateGenerator (conjugateGenerator a) = a := by
  apply Subtype.ext
  exact star_star a.val

structure RootData (q : ℕ) where
  imag : ZMod q
  imag_sq : imag^2 = -1
  scale : ZMod q
  scale_sq : scale^2 = 137

theorem exists_rootData (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (hmod : q ≡ 1 [MOD 548]) : Nonempty (RootData q) := by
  have h4 : q % 4 = 1 := by
    exact Nat.ModEq.of_dvd (by norm_num : 4 ∣ 548) hmod
  have hm137 : (q : ZMod 137) = 1 := by
    exact (ZMod.natCast_eq_natCast_iff q 1 137).mpr
      (Nat.ModEq.of_dvd (by norm_num : 137 ∣ 548) hmod)
  have himag : IsSquare (-1 : ZMod q) :=
    ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  let : Fact (Nat.Prime 137) := ⟨by norm_num⟩
  have hscale : IsSquare (137 : ZMod q) :=
    (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one
      (p := 137) (q := q) (by norm_num) (by omega)).mp (by rw [hm137]; exact ⟨1, by norm_num⟩)
  obtain ⟨ι, hι⟩ := himag
  obtain ⟨s, hs⟩ := hscale
  exact ⟨⟨ι, by simpa only [pow_two] using hι.symm,
    s, by simpa only [pow_two] using hs.symm⟩⟩

theorem cast_137_ne_zero {q : ℕ} (hq : 137 < q) : (137 : ZMod q) ≠ 0 := by
  change ¬((137 : ℕ) : ZMod q) = 0
  rw [ZMod.natCast_eq_zero_iff]
  exact Nat.not_dvd_of_pos_of_lt (by norm_num) hq

theorem RootData.scale_ne_zero {q : ℕ} (D : RootData q) (hq : 137 < q) : D.scale ≠ 0 := by
  intro h
  have hs := D.scale_sq
  rw [h, zero_pow (by decide : 2 ≠ 0)] at hs
  exact cast_137_ne_zero hq hs.symm

abbrev SL2 (q : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod q)
abbrev PSL2 (q : ℕ) := Matrix.ProjectiveSpecialLinearGroup (Fin 2) (ZMod q)

def project (q : ℕ) : SL2 q →* PSL2 q := QuotientGroup.mk' _

def generatorSL (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    (a : IntegerGenerator) : SL2 q :=
  ⟨D.scale⁻¹ • integerMatrixHom D.imag D.imag_sq a.val, by
    rw [Matrix.det_smul, Fintype.card_fin, det_integerMatrixHom_of_mem _ _ a.property,
      ← D.scale_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 (D.scale_ne_zero hq))]⟩

theorem generatorSL_mul_conjugate (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (a : IntegerGenerator) :
    generatorSL q hq D a * generatorSL q hq D (conjugateGenerator a) = 1 := by
  apply Subtype.ext
  change (D.scale⁻¹ • integerMatrixHom D.imag D.imag_sq a.val) *
    (D.scale⁻¹ • integerMatrixHom D.imag D.imag_sq (star a.val)) = 1
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    integerMatrixHom_mul_star _ _ a.property, smul_smul]
  have hs : D.scale⁻¹ * D.scale⁻¹ * (137 : ZMod q) = 1 := by
    rw [← D.scale_sq]
    field_simp [D.scale_ne_zero hq]
  rw [hs, one_smul]

theorem generatorSL_conjugate (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (a : IntegerGenerator) :
    generatorSL q hq D (conjugateGenerator a) = (generatorSL q hq D a)⁻¹ :=
  eq_inv_of_mul_eq_one_right (generatorSL_mul_conjugate q hq D a)

def generatorPSL (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q)
    (a : IntegerGenerator) : PSL2 q := project q (generatorSL q hq D a)

theorem generatorPSL_conjugate (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (a : IntegerGenerator) :
    generatorPSL q hq D (conjugateGenerator a) = (generatorPSL q hq D a)⁻¹ := by
  simp only [generatorPSL, generatorSL_conjugate, map_inv]

noncomputable def generators (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) : Finset (PSL2 q) := by
  classical
  exact Finset.univ.image (generatorPSL q hq D)

theorem inv_mem_generators (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) {g : PSL2 q} (hg : g ∈ generators q hq D) :
    g⁻¹ ∈ generators q hq D := by
  classical
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
  exact Finset.mem_image.mpr ⟨conjugateGenerator a, Finset.mem_univ _,
    generatorPSL_conjugate q hq D a⟩

end IntervalsTuran.OriginalProof.Section2.LPS
