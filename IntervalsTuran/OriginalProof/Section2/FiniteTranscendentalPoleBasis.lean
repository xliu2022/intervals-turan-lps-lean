/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and generic-field integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Generalizes the already verified FunctionFieldPoleBasis argument on the actual
specified finite-transcendental field, using the native infinity place and
ramification identity. The pinned upstream growth proof is retained at
verification/jacobian-work/source/upstream/P2M/Sol/
S_AlgebraicCurve_RationalFunctionField_stichtenothGenusExists.lean.txt
from TianyiPeng/fermats-last-theorem, 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module

public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveFiniteExtension
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldConstants
public import IntervalsTuran.OriginalProof.Section2.SimpleFieldLinearDivisor
public import IntervalsTuran.OriginalProof.Section2.TranscendentalIntegralChart
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.AlgebraTower

/-! # Pole-divisor growth on a specified finite transcendental field

The divisor is the genuine pole divisor of the given transcendental parameter.
Its degree is the actual finite field-extension degree. An integral basis over
K(t), multiplied by powers of t, gives the full linear growth estimate. No
Fricke-field identification or genus hypothesis enters the construction.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FiniteTranscendentalPoleBasis

open Module IntermediateField
open scoped Classical IntermediateField.algebraAdjoinAdjoin

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [IsAlgClosed K] [CharZero K] (t : F) (ht : Transcendental K t)
variable [FiniteDimensional K⟮t⟯ F]

local instance : CharZero K⟮t⟯ :=
  charZero_of_injective_algebraMap (algebraMap K K⟮t⟯).injective

local instance : Algebra.IsSeparable K⟮t⟯ F :=
  Algebra.IsAlgebraic.isSeparable_of_perfectField

def inftyFiber : Finset (Place K F) := (SimpleFieldPlace.inftyPlace t ht).fiberOver F

omit [IsAlgClosed K] in
theorem mem_inftyFiber (P : Place K F) :
    P ∈ inftyFiber t ht ↔ P.restrict K⟮t⟯ = SimpleFieldPlace.inftyPlace t ht :=
  Place.mem_fiberOver _

omit [IsAlgClosed K] in
theorem ord_parameter_of_mem_inftyFiber (P : Place K F) (hP : P ∈ inftyFiber t ht) :
    P.ord t = -(P.ramificationIndex (F := K⟮t⟯) : ℤ) := by
  have heq := Place.ord_restrict (F := K⟮t⟯) P (IntermediateField.AdjoinSimple.gen K t)
  rw [IntermediateField.AdjoinSimple.algebraMap_gen] at heq
  simpa only [(mem_inftyFiber t ht P).mp hP, SimpleFieldPlace.ord_inftyPlace_gen,
    mul_neg_one] using heq

omit [IsAlgClosed K] in
theorem ord_parameter_neg_iff_mem_inftyFiber (P : Place K F) :
    P.ord t < 0 ↔ P ∈ inftyFiber t ht := by
  constructor
  · intro hneg
    apply (mem_inftyFiber t ht P).mpr
    apply SimpleFieldPlace.eq_inftyPlace_of_ord_neg t ht
    have heq := Place.ord_restrict (F := K⟮t⟯) P (IntermediateField.AdjoinSimple.gen K t)
    rw [IntermediateField.AdjoinSimple.algebraMap_gen] at heq
    by_contra hnonneg
    have h := mul_nonneg (Nat.cast_nonneg (P.ramificationIndex (F := K⟮t⟯)))
      (le_of_not_gt hnonneg)
    rw [← heq] at h
    omega
  · intro hP
    rw [ord_parameter_of_mem_inftyFiber t ht P hP]
    have hpos : (0 : ℤ) < P.ramificationIndex (F := K⟮t⟯) := by
      exact_mod_cast P.ramificationIndex_pos (F := K⟮t⟯)
    omega

theorem sum_ramificationIndex_inftyFiber :
    ∑ P ∈ inftyFiber t ht, (P.ramificationIndex (F := K⟮t⟯) : ℤ) =
      (Module.finrank K⟮t⟯ F : ℤ) := by
  have hd : (SimpleFieldPlace.inftyPlace t ht).deg ≠ 0 := by
    rw [SimpleFieldPlace.deg_eq_one t ht]
    exact one_ne_zero
  calc
    _ = ∑ P ∈ inftyFiber t ht,
        (P.ramificationIndex (F := K⟮t⟯) : ℤ) * (P.inertiaDeg K⟮t⟯ : ℤ) := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [P.inertiaDeg_eq_one_of_restrict_eq hd ((mem_inftyFiber t ht P).mp hP)]
      simp
    _ = _ := Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver (SimpleFieldPlace.inftyPlace t ht)

def poleDivisor : Divisor K F :=
  ∑ P ∈ inftyFiber t ht, Finsupp.single P (P.ramificationIndex (F := K⟮t⟯) : ℤ)

omit [IsAlgClosed K] in
theorem poleDivisor_apply (P : Place K F) :
    poleDivisor t ht P = if P ∈ inftyFiber t ht then
      (P.ramificationIndex (F := K⟮t⟯) : ℤ) else 0 := by
  simp [poleDivisor, Finsupp.single_apply, eq_comm]

omit [IsAlgClosed K] in
theorem poleDivisor_nonneg : 0 ≤ poleDivisor t ht := by
  intro P
  change 0 ≤ poleDivisor t ht P
  rw [poleDivisor_apply]
  split_ifs <;> positivity

theorem degree_poleDivisor :
    Divisor.degree (poleDivisor t ht) = (Module.finrank K⟮t⟯ F : ℤ) := by
  have hd : (SimpleFieldPlace.inftyPlace t ht).deg ≠ 0 := by
    rw [SimpleFieldPlace.deg_eq_one t ht]
    exact one_ne_zero
  simp only [poleDivisor, map_sum, Divisor.degree_single]
  calc
    _ = ∑ P ∈ inftyFiber t ht, (P.ramificationIndex (F := K⟮t⟯) : ℤ) := by
      apply Finset.sum_congr rfl
      intro P hP
      rw [P.deg_eq_one_of_restrict_eq hd ((mem_inftyFiber t ht P).mp hP)]
      simp
    _ = _ := sum_ramificationIndex_inftyFiber t ht

omit [IsAlgClosed K] in
theorem parameter_mem_lSpace_poleDivisor : t ∈ LSpace (poleDivisor t ht) := by
  rw [mem_lSpace_iff_ord]
  refine Or.inr fun P => ?_
  rw [poleDivisor_apply]
  by_cases hP : P ∈ inftyFiber t ht
  · rw [ite_eq_left hP, ord_parameter_of_mem_inftyFiber t ht P hP]
  · rw [ite_eq_right hP, neg_zero]
    exact le_of_not_gt ((ord_parameter_neg_iff_mem_inftyFiber t ht P).not.mpr hP)

omit [IsAlgClosed K] [CharZero K] in
theorem exists_integral_basis :
    ∃ b : Basis (Fin (Module.finrank K⟮t⟯ F)) K⟮t⟯ F,
      ∀ i, IsIntegral (Algebra.adjoin K ({t} : Set F)) (b i) := by
  classical
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral
    (Algebra.adjoin K ({t} : Set F)) K⟮t⟯ F
  have hcard : Fintype.card s = (Module.finrank K⟮t⟯ F) :=
    (Module.finrank_eq_card_basis b).symm
  let e : s ≃ Fin (Module.finrank K⟮t⟯ F) := Fintype.equivFinOfCardEq hcard
  refine ⟨b.reindex e, ?_⟩
  intro i
  simpa only [Basis.reindex_apply] using hb (e.symm i)

omit [IsAlgClosed K] in
theorem ord_nonneg_of_integral_of_not_mem_inftyFiber
    {f : F}
    (hf : IsIntegral (Algebra.adjoin K ({t} : Set F)) f)
    (P : Place K F) (hP : P ∉ inftyFiber t ht) :
    0 ≤ P.ord f := by
  have hj : t ∈ P.toValuationSubring :=
    P.mem_of_ord_nonneg ht.ne_zero
      (le_of_not_gt ((ord_parameter_neg_iff_mem_inftyFiber t ht P).not.mpr hP))
  apply P.ord_nonneg_of_mem
  exact TranscendentalIntegralChart.chart_subset_valuationSubring_of_mem P hj hf

omit [IsAlgClosed K] in
theorem exists_integral_basis_regular_outside :
    ∃ b : Basis (Fin (Module.finrank K⟮t⟯ F)) K⟮t⟯ F,
      ∀ i, ∀ P : Place K F, P ∉ inftyFiber t ht →
        0 ≤ P.ord (b i) := by
  obtain ⟨b, hb⟩ := exists_integral_basis (K := K) t
  exact ⟨b, fun i P hP => ord_nonneg_of_integral_of_not_mem_inftyFiber t ht (hb i) P hP⟩

omit [IsAlgClosed K] in
theorem exists_common_pole_bound {n : ℕ} (u : Fin n → F)
    (hu : ∀ i, ∀ P : Place K F, P ∉ inftyFiber t ht →
      0 ≤ P.ord (u i)) :
    ∃ c : ℕ, ∀ i, u i ∈ LSpace (c • poleDivisor t ht) := by
  classical
  let c := (Finset.univ : Finset (Fin n)).sup fun i =>
    (inftyFiber t ht).sup fun P => (-(P.ord (u i))).toNat
  refine ⟨c, fun i => ?_⟩
  rw [mem_lSpace_iff_ord]
  refine Or.inr fun P => ?_
  simp only [Finsupp.smul_apply, nsmul_eq_mul, poleDivisor_apply]
  by_cases hP : P ∈ inftyFiber t ht
  · rw [ite_eq_left hP]
    have h₁ : (-(P.ord (u i))).toNat ≤
        (inftyFiber t ht).sup (fun Q => (-(Q.ord (u i))).toNat) :=
      Finset.le_sup (f := fun Q => (-(Q.ord (u i))).toNat) hP
    have h₂ : (inftyFiber t ht).sup (fun Q => (-(Q.ord (u i))).toNat) ≤ c :=
      Finset.le_sup (f := fun k =>
        (inftyFiber t ht).sup fun Q => (-(Q.ord (u k))).toNat)
        (Finset.mem_univ i)
    have h₃ : -(P.ord (u i)) ≤ (c : ℤ) := by
      have := Int.self_le_toNat (-(P.ord (u i)))
      omega
    have he : (1 : ℤ) ≤ P.ramificationIndex (F := K⟮t⟯) := by
      exact_mod_cast P.ramificationIndex_pos (F := K⟮t⟯)
    nlinarith [Int.natCast_nonneg c]
  · rw [ite_eq_right hP, mul_zero, neg_zero]
    exact hu i P hP

omit [IsAlgClosed K] in
theorem exists_basis_in_lSpace :
    ∃ (b : Basis (Fin (Module.finrank K⟮t⟯ F)) K⟮t⟯ F)
      (c : ℕ), ∀ i, b i ∈ LSpace (c • poleDivisor t ht) := by
  obtain ⟨b, hb⟩ := exists_integral_basis_regular_outside t ht
  obtain ⟨c, hc⟩ := exists_common_pole_bound t ht b hb
  exact ⟨b, c, hc⟩

omit [IsAlgClosed K] [CharZero K] in
theorem mul_mem_lSpace_add {D E : Divisor K F} {f g : F}
    (hf : f ∈ LSpace D) (hg : g ∈ LSpace E) : f * g ∈ LSpace (D + E) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [zero_mul]; exact (LSpace _).zero_mem
  rcases eq_or_ne g 0 with rfl | hg0
  · rw [mul_zero]; exact (LSpace _).zero_mem
  rw [mem_lSpace_iff_ord]
  refine Or.inr fun P => ?_
  rw [Finsupp.add_apply, neg_add, P.ord_mul hf0 hg0]
  exact add_le_add ((mem_lSpace_iff_ord.mp hf).resolve_left hf0 P)
    ((mem_lSpace_iff_ord.mp hg).resolve_left hg0 P)

omit [IsAlgClosed K] [CharZero K] in
theorem pow_mem_lSpace_nsmul {B : Divisor K F} {f : F}
    (hf : f ∈ LSpace B) (k : ℕ) : f ^ k ∈ LSpace (k • B) := by
  induction k with
  | zero => simpa using one_mem_lSpace_zero (K := K) (F := F)
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_lSpace_add ih hf

omit [IsAlgClosed K] in
theorem pow_mul_mem_lSpace {c : ℕ} {f : F}
    (hf : f ∈ LSpace (c • poleDivisor t ht)) (k : ℕ) :
    t ^ k * f ∈ LSpace ((k + c) • poleDivisor t ht) := by
  rw [add_nsmul]
  exact mul_mem_lSpace_add
    (pow_mem_lSpace_nsmul (parameter_mem_lSpace_poleDivisor t ht) k) hf

omit [IsAlgClosed K] in
omit [IsAlgClosed K] in
theorem pow_mul_mem_lSpace_of_le {c k m : ℕ} {f : F}
    (hf : f ∈ LSpace (c • poleDivisor t ht)) (hkm : k + c ≤ m) :
    t ^ k * f ∈ LSpace (m • poleDivisor t ht) := by
  apply lSpace_mono (show (k + c) • poleDivisor t ht ≤ m • poleDivisor t ht from ?_)
    (pow_mul_mem_lSpace t ht hf k)
  intro P
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) (poleDivisor_nonneg t ht P)

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K⟮t⟯ F] in
include ht in
theorem linearIndependent_powers_gen :
    LinearIndependent K (fun k : ℕ => (IntermediateField.AdjoinSimple.gen K t) ^ k) := by
  have ht : Transcendental K ((IntermediateField.AdjoinSimple.gen K t)) :=
    (transcendental_algebraMap_iff (R := K) (S := K⟮t⟯) (A := F)
      (algebraMap K⟮t⟯ F).injective).mp ht
  have hinj : Function.Injective (Polynomial.aeval ((IntermediateField.AdjoinSimple.gen K t)) :
      Polynomial K →ₐ[K] K⟮t⟯) := transcendental_iff_injective.mp ht
  have hX : LinearIndependent K (fun k : ℕ => (Polynomial.X : Polynomial K) ^ k) := by
    have hb := (Polynomial.basisMonomials K).linearIndependent
    simp only [Polynomial.coe_basisMonomials] at hb
    convert hb using 2 with k
    exact (Polynomial.monomial_one_right_eq_X_pow k).symm
  have heq : (fun k : ℕ => (IntermediateField.AdjoinSimple.gen K t) ^ k) =
      (fun k : ℕ => (Polynomial.aeval ((IntermediateField.AdjoinSimple.gen K t)) : Polynomial K →ₐ[K] K⟮t⟯)
        (Polynomial.X ^ k)) := by
    funext k
    simp
  rw [heq]
  exact hX.map' (Polynomial.aeval ((IntermediateField.AdjoinSimple.gen K t))).toLinearMap
    (LinearMap.ker_eq_bot_of_injective hinj)

omit [IsAlgClosed K] [CharZero K] [FiniteDimensional K⟮t⟯ F] in
include ht in
theorem linearIndependent_powers_mul_basis
    (b : Basis (Fin (Module.finrank K⟮t⟯ F)) K⟮t⟯ F) :
    LinearIndependent K
      (fun p : ℕ × Fin (Module.finrank K⟮t⟯ F) => t ^ p.1 * b p.2) := by
  have h := linearIndependent_smul (R := K) (S := K⟮t⟯) (A := F)
    (linearIndependent_powers_gen t ht) b.linearIndependent
  have hj : algebraMap K⟮t⟯ F ((IntermediateField.AdjoinSimple.gen K t)) = t :=
    IntermediateField.AdjoinSimple.algebraMap_gen K t
  simpa only [Algebra.smul_def, map_pow, hj] using h

variable [IsCurveOver K F]

omit [IsAlgClosed K] in
theorem ell_poleDivisor_lower_bound
    (b : Basis (Fin (Module.finrank K⟮t⟯ F)) K⟮t⟯ F)
    {c : ℕ} (hc : ∀ i, b i ∈ LSpace (c • poleDivisor t ht))
    {m : ℕ} (hm : c ≤ m) :
    ((Module.finrank K⟮t⟯ F) : ℤ) * ((m : ℤ) - c + 1) ≤
      ell (m • poleDivisor t ht) := by
  classical
  have := exists_place_of_finite_transcendental t ht
  have := finiteDimensional_lSpace (K := K) (m • poleDivisor t ht)
  let g : Fin (m - c + 1) × Fin (Module.finrank K⟮t⟯ F) →
      LSpace (m • poleDivisor t ht) := fun p =>
    ⟨t ^ (p.1 : ℕ) * b p.2,
      pow_mul_mem_lSpace_of_le t ht (hc p.2) (by have := p.1.isLt; omega)⟩
  have hsub : LinearIndependent K (fun p => (g p : F)) := by
    have heq : (fun p => (g p : F)) =
        (fun p : ℕ × Fin (Module.finrank K⟮t⟯ F) => t ^ p.1 * b p.2) ∘
          (fun p : Fin (m - c + 1) × Fin (Module.finrank K⟮t⟯ F) =>
            ((p.1 : ℕ), p.2)) := rfl
    rw [heq]
    refine (linearIndependent_powers_mul_basis t ht b).comp _ ?_
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Fin.val_injective hpq.1) hpq.2
  have hg : LinearIndependent K g := hsub.of_comp (LSpace (m • poleDivisor t ht)).subtype
  have hcard := hg.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hZ : (((m - c + 1) * (Module.finrank K⟮t⟯ F) : ℕ) : ℤ) ≤
      (ell (m • poleDivisor t ht) : ℤ) := by exact_mod_cast hcard
  push_cast [Nat.cast_sub hm] at hZ
  nlinarith

omit [IsAlgClosed K] in
theorem exists_poleDivisor_linear_growth :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m →
      ((Module.finrank K⟮t⟯ F) : ℤ) * ((m : ℤ) - c + 1) ≤
        ell (m • poleDivisor t ht) := by
  obtain ⟨b, c, hc⟩ := exists_basis_in_lSpace t ht
  exact ⟨c, fun m hm => ell_poleDivisor_lower_bound t ht b hc hm⟩

theorem exists_degree_sub_ell_poleDivisor_bounded :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m →
      Divisor.degree (m • poleDivisor t ht) - ell (m • poleDivisor t ht) ≤
        ((Module.finrank K⟮t⟯ F) : ℤ) * ((c : ℤ) - 1) := by
  obtain ⟨c, hc⟩ := exists_poleDivisor_linear_growth t ht
  refine ⟨c, fun m hm => ?_⟩
  have h := hc m hm
  rw [map_nsmul, nsmul_eq_mul, degree_poleDivisor]
  nlinarith


end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.FiniteTranscendentalPoleBasis
