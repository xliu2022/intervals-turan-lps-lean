/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The kernel-line argument is adapted from QudeLeap/Lean-QECert,
commit c0ff74952c65b48e2ba5430fc4dfa4459d120440 (Apache-2.0),
QEC/Coding/ExpanderCodes/LPSQuaternionPrimeFactor.lean.
Only this argument is reused. Here the degree prime is 137, the quaternions
are mathlib's Quaternion ℤ, and the shell cardinality is our independently
kernel-checked finite count; no general Jacobi theorem is imported.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSQuaternionDivision
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Genuine prime right factors at degree prime 137

The 138 actual norm-137 generators give distinct kernel lines over F₁₃₇.
The projective line has exactly 138 points, so every primitive quaternion
of norm divisible by 137 admits an integral right factor from that set.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open scoped LinearAlgebra.Projectivization

instance degreePrimeFact : Fact (Nat.Prime 137) := ⟨by norm_num⟩

theorem degreeImag_sq : (37 : ZMod 137)^2 = -1 := by decide

def degreeMatrix : Quaternion ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod 137) :=
  integerMatrixHom 37 degreeImag_sq

theorem degreeMatrix_det (a : Quaternion ℤ) :
    (degreeMatrix a).det = ((Quaternion.normSq a : ℤ) : ZMod 137) :=
  det_integerMatrixHom 37 degreeImag_sq a

theorem degreeMatrix_star (a : Quaternion ℤ) :
    degreeMatrix (star a) = (degreeMatrix a).adjugate := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [degreeMatrix, integerMatrixHom_apply, Matrix.adjugate_fin_two] <;> ring

theorem degreeMatrix_eq_zero_iff (a : Quaternion ℤ) :
    degreeMatrix a = 0 ↔ CoordinatesDvd 137 a := by
  have hz : matrixRep (37 : ZMod 137) (0 : Quaternion (ZMod 137)) = 0 :=
    (matrixHom 37 degreeImag_sq).map_zero
  constructor
  · intro h
    have ha : reduceQuaternion (R := ZMod 137) a = 0 :=
      matrixRep_injective 37 degreeImag_sq (by decide) (h.trans hz.symm)
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuaternionAlgebra.re ha),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuaternionAlgebra.imI ha),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuaternionAlgebra.imJ ha),
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (congrArg QuaternionAlgebra.imK ha)⟩
  · intro h
    have ha : reduceQuaternion (R := ZMod 137) a = 0 := by
      apply Quaternion.ext
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h.1
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h.2.1
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h.2.2.1
      · exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h.2.2.2
    change matrixRep 37 (reduceQuaternion a) = 0
    rw [ha]
    exact hz

theorem degreeMatrix_kernel_finrank (a : Quaternion ℤ)
    (hn : (137 : ℤ) ∣ Quaternion.normSq a) (hp : ¬ CoordinatesDvd 137 a) :
    Module.finrank (ZMod 137)
      (LinearMap.ker (Matrix.toLin' (degreeMatrix a))) = 1 := by
  let f := Matrix.toLin' (degreeMatrix a)
  have hm : degreeMatrix a ≠ 0 := fun h => hp ((degreeMatrix_eq_zero_iff a).mp h)
  have hf : f ≠ 0 := fun hf0 => hm (Matrix.toLin'.injective (by simpa [f] using hf0))
  have hd : (degreeMatrix a).det = 0 := by
    rw [degreeMatrix_det]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hn
  have hkbot : LinearMap.ker f ≠ ⊥ := by
    rw [← LinearMap.det_eq_zero_iff_ker_ne_bot, LinearMap.det_toLin']
    exact hd
  have hktop : LinearMap.ker f ≠ ⊤ := by
    intro ht
    apply hf
    apply LinearMap.ext
    intro v
    have hv : v ∈ LinearMap.ker f := by rw [ht]; trivial
    simpa using hv
  have hlo : 1 ≤ Module.finrank (ZMod 137) (LinearMap.ker f) :=
    Submodule.one_le_finrank_iff.mpr hkbot
  have hhi : Module.finrank (ZMod 137) (LinearMap.ker f) < 2 := by
    simpa [f] using Submodule.finrank_lt hktop
  exact Nat.le_antisymm (Nat.lt_succ_iff.mp hhi) hlo

noncomputable def degreeKernelPoint (a : Quaternion ℤ)
    (hn : (137 : ℤ) ∣ Quaternion.normSq a) (hp : ¬ CoordinatesDvd 137 a) :
    ℙ (ZMod 137) (Fin 2 → ZMod 137) :=
  Projectivization.mk'' (LinearMap.ker (Matrix.toLin' (degreeMatrix a)))
    (degreeMatrix_kernel_finrank a hn hp)

@[simp] theorem degreeKernelPoint_submodule (a : Quaternion ℤ)
    (hn : (137 : ℤ) ∣ Quaternion.normSq a) (hp : ¬ CoordinatesDvd 137 a) :
    (degreeKernelPoint a hn hp).submodule = LinearMap.ker (Matrix.toLin' (degreeMatrix a)) :=
  Projectivization.submodule_mk'' _ _

theorem matrix_mul_adjugate_eq_zero_of_ker_eq {K : Type*} [Field K]
    (B C : Matrix (Fin 2) (Fin 2) K) (hdet : C.det = 0)
    (hker : LinearMap.ker (Matrix.toLin' B) = LinearMap.ker (Matrix.toLin' C)) :
    B * C.adjugate = 0 := by
  apply Matrix.toLin'.injective
  rw [Matrix.toLin'_mul]
  apply LinearMap.ext
  intro v
  have hprod : C * C.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet]; simp
  have hv : Matrix.toLin' C (Matrix.toLin' C.adjugate v) = 0 := by
    have h := congrArg (fun M => Matrix.toLin' M v) hprod
    simpa [Matrix.toLin'_mul_apply] using h
  have hm : Matrix.toLin' C.adjugate v ∈ LinearMap.ker (Matrix.toLin' B) := by
    rw [hker]
    exact hv
  simpa [LinearMap.comp_apply] using hm

noncomputable def generatorKernelPoint (a : IntegerGenerator) :
    ℙ (ZMod 137) (Fin 2 → ZMod 137) :=
  degreeKernelPoint a.val
    (by rw [normSq_eq_of_mem a.property])
    (norm137_not_coordinatesDvd (normSq_eq_of_mem a.property))

theorem generatorKernelPoint_injective : Function.Injective generatorKernelPoint := by
  intro a b hab
  have hnA := normSq_eq_of_mem a.property
  have hnB := normSq_eq_of_mem b.property
  have hker : LinearMap.ker (Matrix.toLin' (degreeMatrix a.val)) =
      LinearMap.ker (Matrix.toLin' (degreeMatrix b.val)) := by
    have h := congrArg Projectivization.submodule hab
    simpa only [generatorKernelPoint, degreeKernelPoint_submodule] using h
  have hdet : (degreeMatrix b.val).det = 0 := by
    rw [degreeMatrix_det, hnB]
    decide
  have hprod : degreeMatrix (a.val * star b.val) = 0 := by
    rw [map_mul, degreeMatrix_star]
    exact matrix_mul_adjugate_eq_zero_of_ker_eq _ _ hdet hker
  have hdiv := (degreeMatrix_eq_zero_iff _).mp hprod
  let u := divideCoordinates 137 (a.val * star b.val)
  have hfactor : u * b.val = a.val := divide_mul_star_factor hnB hdiv
  have hun : Quaternion.normSq u = 1 := by
    simpa only [pow_zero] using normSq_divide_mul_star (n := 0)
      (by simpa only [Nat.zero_add, pow_one] using hnA) hnB hdiv
  have hup : LPSParity u :=
    ((lpsParity_of_generator a.property).mul (lpsParity_of_generator b.property).star).divide137 hdiv
  rcases eq_one_or_neg_one_of_normSq_eq_one hun hup with hu | hu
  · exact Subtype.ext (by simpa only [hu, one_mul] using hfactor.symm)
  · rw [hu, neg_one_mul] at hfactor
    have h := congrArg QuaternionAlgebra.re hfactor
    simp only [Quaternion.re_neg] at h
    have ha := ((mem_integerGenerators_iff a.val).mp a.property).2.1
    have hb := ((mem_integerGenerators_iff b.val).mp b.property).2.1
    omega

theorem natCard_degreeProjectiveLine :
    Nat.card (ℙ (ZMod 137) (Fin 2 → ZMod 137)) = 138 := by
  simpa only [Nat.card_eq_fintype_card, ZMod.card, Nat.reduceAdd] using
    (Projectivization.card_of_finrank_two (ZMod 137) (Fin 2 → ZMod 137) (by simp))

/-- Surjectivity uses the already checked cardinality of the actual
138-element generator set, rather than a new enumeration or a Jacobi axiom. -/
theorem generatorKernelPoint_surjective : Function.Surjective generatorKernelPoint := by
  classical
  let : Fintype (ℙ (ZMod 137) (Fin 2 → ZMod 137)) := Fintype.ofFinite _
  have hcard : Fintype.card IntegerGenerator =
      Fintype.card (ℙ (ZMod 137) (Fin 2 → ZMod 137)) := by
    rw [Fintype.card_coe, integerGenerators_card, ← Nat.card_eq_fintype_card,
      natCard_degreeProjectiveLine]
  exact ((Fintype.bijective_iff_injective_and_card generatorKernelPoint).mpr
    ⟨generatorKernelPoint_injective, hcard⟩).2

theorem exists_rightFactor_divisibility_of_primitive (a : Quaternion ℤ)
    (hn : (137 : ℤ) ∣ Quaternion.normSq a) (hp : ¬ CoordinatesDvd 137 a) :
    ∃ b : IntegerGenerator, CoordinatesDvd 137 (a * star b.val) := by
  obtain ⟨b, hb⟩ := generatorKernelPoint_surjective (degreeKernelPoint a hn hp)
  have hker : LinearMap.ker (Matrix.toLin' (degreeMatrix a)) =
      LinearMap.ker (Matrix.toLin' (degreeMatrix b.val)) := by
    have h := congrArg Projectivization.submodule hb
    simpa only [generatorKernelPoint, degreeKernelPoint_submodule] using h.symm
  have hdet : (degreeMatrix b.val).det = 0 := by
    rw [degreeMatrix_det, normSq_eq_of_mem b.property]
    decide
  refine ⟨b, (degreeMatrix_eq_zero_iff _).mp ?_⟩
  rw [map_mul, degreeMatrix_star]
  exact matrix_mul_adjugate_eq_zero_of_ker_eq _ _ hdet hker

theorem CoordinatesDvd.mul_right137 {a : Quaternion ℤ}
    (ha : CoordinatesDvd 137 a) (b : Quaternion ℤ) : CoordinatesDvd 137 (a * b) := by
  apply (degreeMatrix_eq_zero_iff _).mp
  rw [map_mul, (degreeMatrix_eq_zero_iff a).mpr ha, zero_mul]

/-- Existence also holds for nonprimitive inputs: then every generator
has an integral quotient. -/
theorem exists_rightFactor_divisibility (a : Quaternion ℤ)
    (hn : (137 : ℤ) ∣ Quaternion.normSq a) :
    ∃ b : IntegerGenerator, CoordinatesDvd 137 (a * star b.val) := by
  by_cases hp : CoordinatesDvd 137 a
  · have hpos : 0 < integerGenerators.card := by rw [integerGenerators_card]; norm_num
    obtain ⟨b, hb⟩ := Finset.card_pos.mp hpos
    exact ⟨⟨b, hb⟩, hp.mul_right137 (star b)⟩
  · exact exists_rightFactor_divisibility_of_primitive a hn hp

/-- The right-factor divisibility condition identifies the unique kernel
line when the dividend is primitive. -/
theorem degreeMatrix_ker_eq_of_rightFactor (a : Quaternion ℤ)
    (hn : (137 : ℤ) ∣ Quaternion.normSq a) (hp : ¬ CoordinatesDvd 137 a)
    (b : IntegerGenerator) (hdiv : CoordinatesDvd 137 (a * star b.val)) :
    LinearMap.ker (Matrix.toLin' (degreeMatrix a)) =
      LinearMap.ker (Matrix.toLin' (degreeMatrix b.val)) := by
  let L := Matrix.toLin' (degreeMatrix (star b.val))
  have hnb := normSq_eq_of_mem b.property
  have hns : Quaternion.normSq (star b.val) = 137 := by
    rw [Quaternion.normSq_star, hnb]
  have hs : Module.finrank (ZMod 137) (LinearMap.ker L) = 1 :=
    degreeMatrix_kernel_finrank _ (by rw [hns]) (norm137_not_coordinatesDvd hns)
  have hrank := L.finrank_range_add_finrank_ker
  have hdim : Module.finrank (ZMod 137) (LinearMap.range L) = 1 := by
    simp only [hs, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrank
    omega
  have hinclusion (c : Quaternion ℤ) (hc : CoordinatesDvd 137 (c * star b.val)) :
      LinearMap.range L ≤ LinearMap.ker (Matrix.toLin' (degreeMatrix c)) := by
    rintro x ⟨v, rfl⟩
    have hm : degreeMatrix c * degreeMatrix (star b.val) = 0 := by
      rw [← map_mul]
      exact (degreeMatrix_eq_zero_iff _).mpr hc
    have hv := congrArg (fun M => Matrix.toLin' M v) hm
    change Matrix.toLin' (degreeMatrix c) (L v) = 0
    simpa only [L, Matrix.toLin'_mul_apply, map_zero, LinearMap.zero_apply] using hv
  have hself : CoordinatesDvd 137 (b.val * star b.val) := by
    rw [mul_star_of_mem b.property]
    change (137 : ℤ) ∣ 137 ∧ (137 : ℤ) ∣ 0 ∧ (137 : ℤ) ∣ 0 ∧ (137 : ℤ) ∣ 0
    norm_num
  have haKer : LinearMap.range L = LinearMap.ker (Matrix.toLin' (degreeMatrix a)) :=
    Submodule.eq_of_le_of_finrank_le (hinclusion a hdiv)
      (by rw [degreeMatrix_kernel_finrank a hn hp, hdim])
  have hbKer : LinearMap.range L = LinearMap.ker (Matrix.toLin' (degreeMatrix b.val)) :=
    Submodule.eq_of_le_of_finrank_le (hinclusion b.val hself)
      (by rw [degreeMatrix_kernel_finrank b.val (by rw [hnb])
        (norm137_not_coordinatesDvd hnb), hdim])
  exact haKer.symm.trans hbKer

theorem rightFactor_divisibility_unique (a : Quaternion ℤ)
    (hn : (137 : ℤ) ∣ Quaternion.normSq a) (hp : ¬ CoordinatesDvd 137 a)
    {b c : IntegerGenerator}
    (hb : CoordinatesDvd 137 (a * star b.val))
    (hc : CoordinatesDvd 137 (a * star c.val)) : b = c := by
  apply generatorKernelPoint_injective
  apply Projectivization.submodule_injective
  simp only [generatorKernelPoint, degreeKernelPoint_submodule]
  exact (degreeMatrix_ker_eq_of_rightFactor a hn hp b hb).symm.trans
    (degreeMatrix_ker_eq_of_rightFactor a hn hp c hc)

theorem existsUnique_rightFactor_divisibility (a : Quaternion ℤ)
    (hn : (137 : ℤ) ∣ Quaternion.normSq a) (hp : ¬ CoordinatesDvd 137 a) :
    ∃! b : IntegerGenerator, CoordinatesDvd 137 (a * star b.val) := by
  obtain ⟨b, hb⟩ := exists_rightFactor_divisibility_of_primitive a hn hp
  exact ⟨b, hb, fun c hc => rightFactor_divisibility_unique a hn hp hc hb⟩

/-- Actual integral right factorization with exact norm descent. -/
theorem exists_right_factor (a : Quaternion ℤ) (n : ℕ)
    (hn : Quaternion.normSq a = (137 : ℤ)^(n + 1)) :
    ∃ b : IntegerGenerator, ∃ u : Quaternion ℤ,
      u * b.val = a ∧ Quaternion.normSq u = (137 : ℤ)^n := by
  have hdivn : (137 : ℤ) ∣ Quaternion.normSq a := by
    rw [hn, pow_succ']
    exact dvd_mul_right _ _
  obtain ⟨b, hb⟩ := exists_rightFactor_divisibility a hdivn
  exact ⟨b, divideCoordinates 137 (a * star b.val),
    divide_mul_star_factor (normSq_eq_of_mem b.property) hb,
    normSq_divide_mul_star hn (normSq_eq_of_mem b.property) hb⟩

/-- The factorization stays in the original LPS parity class. -/
theorem exists_right_factor_with_parity (a : Quaternion ℤ) (n : ℕ)
    (hn : Quaternion.normSq a = (137 : ℤ)^(n + 1)) (hp : LPSParity a) :
    ∃ b : IntegerGenerator, ∃ u : Quaternion ℤ,
      u * b.val = a ∧ Quaternion.normSq u = (137 : ℤ)^n ∧ LPSParity u := by
  have hdivn : (137 : ℤ) ∣ Quaternion.normSq a := by
    rw [hn, pow_succ']
    exact dvd_mul_right _ _
  obtain ⟨b, hb⟩ := exists_rightFactor_divisibility a hdivn
  exact ⟨b, divideCoordinates 137 (a * star b.val),
    divide_mul_star_factor (normSq_eq_of_mem b.property) hb,
    normSq_divide_mul_star hn (normSq_eq_of_mem b.property) hb,
    (hp.mul (lpsParity_of_generator b.property).star).divide137 hb⟩

theorem coordinatesDvd_of_right_factor {a u : Quaternion ℤ} (b : IntegerGenerator)
    (h : u * b.val = a) : CoordinatesDvd 137 (a * star b.val) := by
  apply (degreeMatrix_eq_zero_iff _).mp
  rw [← h, mul_assoc, mul_star_of_mem b.property, map_mul]
  have hz : degreeMatrix (137 : Quaternion ℤ) = 0 := by
    rw [map_ofNat]
    decide
  rw [hz, mul_zero]

/-- A primitive input has one and only one generator as a right factor;
its exact quotient remains primitive and has the required norm and parity. -/
theorem existsUnique_primitive_right_factor (a : Quaternion ℤ) (n : ℕ)
    (hn : Quaternion.normSq a = (137 : ℤ)^(n + 1)) (hp : LPSParity a)
    (hprimitive : ¬ CoordinatesDvd 137 a) :
    ∃! b : IntegerGenerator, ∃ u : Quaternion ℤ,
      u * b.val = a ∧ Quaternion.normSq u = (137 : ℤ)^n ∧
        LPSParity u ∧ ¬ CoordinatesDvd 137 u := by
  obtain ⟨b, u, hu, hun, hup⟩ := exists_right_factor_with_parity a n hn hp
  have huprimitive : ¬ CoordinatesDvd 137 u := by
    intro hd
    apply hprimitive
    rw [← hu]
    exact hd.mul_right137 b.val
  refine ⟨b, ⟨u, hu, hun, hup, huprimitive⟩, ?_⟩
  rintro c ⟨v, hv, _, _, _⟩
  have hdivn : (137 : ℤ) ∣ Quaternion.normSq a := by
    rw [hn, pow_succ']
    exact dvd_mul_right _ _
  exact rightFactor_divisibility_unique a hdivn hprimitive
    (coordinatesDvd_of_right_factor c hv) (coordinatesDvd_of_right_factor b hu)

end IntervalsTuran.OriginalProof.Section2.LPS
