/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSConstruction

/-!
# The LPS quaternion matrix representation

If `ι² = -1`, the Hamilton quaternion algebra is represented by two by two
matrices. Multiplication and the norm-determinant identity are proved here
by ring identities; no spectral or generation hypothesis is used.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped Quaternion MatrixGroups

variable {R : Type*} [CommRing R]

def matrixRep (ι : R) (a : Quaternion R) : Matrix (Fin 2) (Fin 2) R :=
  !![a.re + ι * a.imI, a.imJ + ι * a.imK;
    -a.imJ + ι * a.imK, a.re - ι * a.imI]

theorem matrixRep_mul (ι : R) (hι : ι^2 = -1) (a b : Quaternion R) :
    matrixRep ι (a * b) = matrixRep ι a * matrixRep ι b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixRep, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring_nf <;> (try rw [hι]) <;> ring

theorem matrixRep_one (ι : R) : matrixRep ι (1 : Quaternion R) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixRep]

theorem matrixRep_add (ι : R) (a b : Quaternion R) :
    matrixRep ι (a + b) = matrixRep ι a + matrixRep ι b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixRep] <;> ring

theorem matrixRep_coe (ι r : R) : matrixRep ι (r : Quaternion R) = r • 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [matrixRep]

def matrixHom (ι : R) (hι : ι^2 = -1) : Quaternion R →+* Matrix (Fin 2) (Fin 2) R where
  toFun := matrixRep ι
  map_one' := matrixRep_one ι
  map_mul' := matrixRep_mul ι hι
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp [matrixRep]
  map_add' := matrixRep_add ι

theorem det_matrixRep (ι : R) (hι : ι^2 = -1) (a : Quaternion R) :
    (matrixRep ι a).det = Quaternion.normSq a := by
  rw [Matrix.det_fin_two, Quaternion.normSq_def']
  simp only [matrixRep, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf
  simp only [hι]
  ring

/-- Reduction of integer Hamilton coordinates to a commutative ring. -/
def reduceQuaternion (a : Quaternion ℤ) : Quaternion R :=
  ⟨(a.re : R), (a.imI : R), (a.imJ : R), (a.imK : R)⟩

theorem reduceQuaternion_mul (a b : Quaternion ℤ) :
    reduceQuaternion (R := R) (a * b) = reduceQuaternion a * reduceQuaternion b := by
  ext <;> simp [reduceQuaternion] <;> ring

theorem reduceQuaternion_star (a : Quaternion ℤ) :
    reduceQuaternion (R := R) (star a) = star (reduceQuaternion a) := by
  ext <;> simp [reduceQuaternion]

def reductionHom : Quaternion ℤ →+* Quaternion R where
  toFun := reduceQuaternion
  map_one' := by ext <;> simp [reduceQuaternion]
  map_mul' := reduceQuaternion_mul
  map_zero' := by ext <;> simp [reduceQuaternion]
  map_add' := by intro a b; ext <;> simp [reduceQuaternion]

def integerMatrixHom (ι : R) (hι : ι^2 = -1) :
    Quaternion ℤ →+* Matrix (Fin 2) (Fin 2) R :=
  (matrixHom ι hι).comp reductionHom

theorem integerMatrixHom_apply (ι : R) (hι : ι^2 = -1) (a : Quaternion ℤ) :
    integerMatrixHom ι hι a =
      !![(a.re : R) + ι * (a.imI : R), (a.imJ : R) + ι * (a.imK : R);
        -(a.imJ : R) + ι * (a.imK : R), (a.re : R) - ι * (a.imI : R)] := rfl

theorem det_integerMatrixHom (ι : R) (hι : ι^2 = -1) (a : Quaternion ℤ) :
    (integerMatrixHom ι hι a).det = ((Quaternion.normSq a : ℤ) : R) := by
  change (matrixRep ι (reduceQuaternion a)).det = _
  rw [det_matrixRep ι hι]
  simp [Quaternion.normSq_def', reduceQuaternion]

theorem det_integerMatrixHom_of_mem (ι : R) (hι : ι^2 = -1)
    {a : Quaternion ℤ} (ha : a ∈ integerGenerators) :
    (integerMatrixHom ι hι a).det = (137 : R) := by
  rw [det_integerMatrixHom, normSq_eq_of_mem ha]
  norm_num

theorem integerMatrixHom_mul_star (ι : R) (hι : ι^2 = -1)
    {a : Quaternion ℤ} (ha : a ∈ integerGenerators) :
    integerMatrixHom ι hι a * integerMatrixHom ι hι (star a) = (137 : R) • 1 := by
  rw [← map_mul, mul_star_of_mem ha]
  simp only [map_ofNat]
  ext i j
  simp [Matrix.ofNat_apply, Matrix.smul_apply, Matrix.one_apply]

section Field

variable {F : Type*} [Field F]

theorem root_neg_one_ne_zero {ι : F} (hι : ι^2 = -1) : ι ≠ 0 := by
  intro h
  subst ι
  norm_num at hι

theorem matrixRep_injective (ι : F) (hι : ι^2 = -1) (h2 : (2 : F) ≠ 0) :
    Function.Injective (matrixRep ι) := by
  intro a b h
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 0) h
  have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 0 1) h
  have h10 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 0) h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) F => M 1 1) h
  simp only [matrixRep, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at h00 h01 h10 h11
  have hi : 2 * ι ≠ 0 := mul_ne_zero h2 (root_neg_one_ne_zero hι)
  apply Quaternion.ext
  · apply mul_left_cancel₀ h2
    linear_combination h00 + h11
  · apply mul_left_cancel₀ hi
    linear_combination h00 - h11
  · apply mul_left_cancel₀ h2
    linear_combination h01 - h10
  · apply mul_left_cancel₀ hi
    linear_combination h01 + h10

end Field

end IntervalsTuran.OriginalProof.Section2.LPS
