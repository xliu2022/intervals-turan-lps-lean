/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSProjective

/-!
# Independence of the square roots in the concrete LPS construction

The two square roots used to write the quaternion matrices are auxiliary
choices. Changing the square root of `137` changes a determinant-one lift
only by a central sign. Changing the square root of `-1` permutes the
integer quaternion generators. Consequently the actual generating subset
of `PSL₂(ZMod q)`, and not merely its isomorphism class, is independent of
both choices. This is an algebraic theorem and uses no spectral hypothesis.
-/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped Quaternion MatrixGroups BigOperators

theorem project_eq_iff_matrix_eq_or_neg {q : ℕ} [Fact q.Prime] (A B : SL2 q) :
    project q A = project q B ↔
      (A : Matrix (Fin 2) (Fin 2) (ZMod q)) = B ∨
      (A : Matrix (Fin 2) (Fin 2) (ZMod q)) = -(B : Matrix (Fin 2) (Fin 2) (ZMod q)) := by
  refine ⟨project_eq_matrix_eq_or_neg A B, ?_⟩
  rintro (h | h)
  · exact congrArg (project q) (Subtype.ext h)
  · apply QuotientGroup.eq_iff_div_mem.mpr
    apply Matrix.SpecialLinearGroup.mem_center_iff.mpr
    refine ⟨-1, by simp, ?_⟩
    rw [div_eq_mul_inv, Matrix.SpecialLinearGroup.coe_mul, h,
      Matrix.neg_mul, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
      Matrix.SpecialLinearGroup.coe_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.scalar, Matrix.diagonal, Matrix.one_apply]

/-- Quaternion conjugation by `j`, written without using division. -/
def imagFlip (a : Quaternion ℤ) : Quaternion ℤ :=
  ⟨a.re, -a.imI, a.imJ, -a.imK⟩

@[simp] theorem imagFlip_involutive (a : Quaternion ℤ) : imagFlip (imagFlip a) = a := by
  ext <;> simp [imagFlip]

@[simp] theorem normSq_imagFlip (a : Quaternion ℤ) :
    Quaternion.normSq (imagFlip a) = Quaternion.normSq a := by
  simp [Quaternion.normSq_def', imagFlip]

theorem imagFlip_mem_integerGenerators {a : Quaternion ℤ} (ha : a ∈ integerGenerators) :
    imagFlip a ∈ integerGenerators := by
  rw [mem_integerGenerators_iff] at ha ⊢
  exact ⟨(normSq_imagFlip a).trans ha.1, ha.2⟩

def imagFlipGenerator (a : IntegerGenerator) : IntegerGenerator :=
  ⟨imagFlip a.val, imagFlip_mem_integerGenerators a.property⟩

@[simp] theorem imagFlipGenerator_involutive (a : IntegerGenerator) :
    imagFlipGenerator (imagFlipGenerator a) = a := by
  apply Subtype.ext
  exact imagFlip_involutive a.val

theorem integerMatrixHom_imagFlip {q : ℕ} (D E : RootData q)
    (h : D.imag = -E.imag) (a : Quaternion ℤ) :
    integerMatrixHom D.imag D.imag_sq a =
      integerMatrixHom E.imag E.imag_sq (imagFlip a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [integerMatrixHom_apply, imagFlip, h]

theorem generatorPSL_eq_of_imag_eq (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D E : RootData q) (hi : D.imag = E.imag) (a : IntegerGenerator) :
    generatorPSL q hq D a = generatorPSL q hq E a := by
  apply (project_eq_iff_matrix_eq_or_neg _ _).mpr
  have hs : D.scale = E.scale ∨ D.scale = -E.scale :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (D.scale_sq.trans E.scale_sq.symm)
  rcases hs with hs | hs
  · left
    simp only [generatorSL, hi, hs]
  · right
    simp only [generatorSL, hi, hs, inv_neg, neg_smul]

theorem generatorPSL_eq_imagFlip (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D E : RootData q) (hi : D.imag = -E.imag) (a : IntegerGenerator) :
    generatorPSL q hq D a = generatorPSL q hq E (imagFlipGenerator a) := by
  apply (project_eq_iff_matrix_eq_or_neg _ _).mpr
  have hs : D.scale = E.scale ∨ D.scale = -E.scale :=
    sq_eq_sq_iff_eq_or_eq_neg.mp (D.scale_sq.trans E.scale_sq.symm)
  have hm := integerMatrixHom_imagFlip D E hi a.val
  rcases hs with hs | hs
  · left
    change D.scale⁻¹ • integerMatrixHom D.imag D.imag_sq a.val =
      E.scale⁻¹ • integerMatrixHom E.imag E.imag_sq (imagFlip a.val)
    rw [hs, hm]
  · right
    change D.scale⁻¹ • integerMatrixHom D.imag D.imag_sq a.val =
      -(E.scale⁻¹ • integerMatrixHom E.imag E.imag_sq (imagFlip a.val))
    rw [hs, hm, inv_neg, neg_smul]

/-- The actual projective generating set is independent of both square roots. -/
theorem generators_eq_of_rootData (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D E : RootData q) : generators q hq D = generators q hq E := by
  classical
  apply Finset.Subset.antisymm
  all_goals
    intro g hg
    unfold generators at hg ⊢
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hg
  · have hi : D.imag = E.imag ∨ D.imag = -E.imag :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (D.imag_sq.trans E.imag_sq.symm)
    rcases hi with hi | hi
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
        (generatorPSL_eq_of_imag_eq q hq D E hi a).symm⟩
    · exact Finset.mem_image.mpr ⟨imagFlipGenerator a, Finset.mem_univ _,
        (generatorPSL_eq_imagFlip q hq D E hi a).symm⟩
  · have hi : E.imag = D.imag ∨ E.imag = -D.imag :=
      sq_eq_sq_iff_eq_or_eq_neg.mp (E.imag_sq.trans D.imag_sq.symm)
    rcases hi with hi | hi
    · exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _,
        (generatorPSL_eq_of_imag_eq q hq E D hi a).symm⟩
    · exact Finset.mem_image.mpr ⟨imagFlipGenerator a, Finset.mem_univ _,
        (generatorPSL_eq_imagFlip q hq E D hi a).symm⟩

theorem mem_generators_iff (q : ℕ) [Fact q.Prime] (hq : 137 < q)
    (D : RootData q) (g : PSL2 q) :
    g ∈ generators q hq D ↔ ∃ a : IntegerGenerator, generatorPSL q hq D a = g := by
  classical
  simp only [generators, Finset.mem_image, Finset.mem_univ, true_and]

theorem sum_generators {M : Type*} [AddCommMonoid M]
    (q : ℕ) [Fact q.Prime] (hq : 137 < q) (D : RootData q) (f : PSL2 q → M) :
    (∑ s ∈ generators q hq D, f s) = ∑ a : IntegerGenerator, f (generatorPSL q hq D a) := by
  classical
  exact Finset.sum_image (fun a _ b _ h => generatorPSL_injective q hq D h)

end IntervalsTuran.OriginalProof.Section2.LPS
