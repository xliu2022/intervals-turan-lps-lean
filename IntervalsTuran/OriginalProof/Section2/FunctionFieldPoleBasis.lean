/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and actual-field integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The integral-basis and polynomial-growth argument adapts selected declarations
from the fixed upstream Riemann--Roch source retained at
verification/hdimension-work/genus/source-readings/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldFunctionSpace
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPoleCounting
public import IntervalsTuran.OriginalProof.Section2.TranscendentalIntegralChart
public import Mathlib.Algebra.Polynomial.Basis
public import Mathlib.RingTheory.AlgebraTower

/-! # An integral basis and pole-divisor growth on the actual Fricke field

The integral basis is supplied over the literal C(j) subfield. Its elements
are regular outside the complete infinity fiber and have a common pole bound.
Multiplying the basis by powers of j gives an explicit linear family in L(mB),
where B is the actual pole divisor of j and deg B is the actual modular index.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldPoleBasis

open AlgebraicCurve LevelNFunctionField FunctionFieldRamification FunctionFieldFiber
open FunctionFieldFiberCounting FunctionFieldPoleCounting Module
open scoped Classical
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField FunctionFieldCurve
open scoped FunctionFieldRamification FunctionFieldFiber FunctionFieldFunctionSpace
open scoped IntermediateField.algebraAdjoinAdjoin

variable (N : ℕ) [NeZero N]

def poleDivisor : Divisor ℂ (FunctionField N) :=
  ∑ P ∈ fiber N (inftyBasePlace N),
    Finsupp.single P (P.ramificationIndex (F := BaseField N) : ℤ)

theorem poleDivisor_apply (P : Place ℂ (FunctionField N)) :
    poleDivisor N P = if P ∈ fiber N (inftyBasePlace N) then
      (P.ramificationIndex (F := BaseField N) : ℤ) else 0 := by
  classical
  simp [poleDivisor, Finsupp.single_apply, eq_comm]

theorem poleDivisor_nonneg : 0 ≤ poleDivisor N := by
  intro P
  change 0 ≤ poleDivisor N P
  rw [poleDivisor_apply]
  split_ifs <;> positivity

theorem degree_poleDivisor :
    Divisor.degree (poleDivisor N) = ((PrincipalCuspWidth.Gpm N).index : ℤ) := by
  classical
  simp only [poleDivisor, map_sum, Divisor.degree_single,
    FunctionFieldGlobalResidue.deg_eq_one, Nat.cast_one, mul_one]
  exact_mod_cast sum_ramificationIndex N (inftyBasePlace N)

theorem jField_mem_lSpace_poleDivisor : jField N ∈ LSpace (poleDivisor N) := by
  classical
  rw [mem_lSpace_iff_ord]
  refine Or.inr fun P => ?_
  rw [poleDivisor_apply]
  by_cases hP : P ∈ fiber N (inftyBasePlace N)
  · rw [ite_eq_left hP, ord_j_of_restrict_eq_infty N P ((mem_fiber N _).mp hP)]
  · rw [ite_eq_right hP, neg_zero]
    exact le_of_not_gt ((ord_j_neg_iff_mem_inftyFiber N P).not.mpr hP)

theorem exists_integral_basis :
    ∃ b : Basis (Fin (PrincipalCuspWidth.Gpm N).index) (BaseField N) (FunctionField N),
      ∀ i, IsIntegral (Algebra.adjoin ℂ ({jField N} : Set (FunctionField N))) (b i) := by
  classical
  obtain ⟨s, b, hb⟩ := FiniteDimensional.exists_is_basis_integral
    (Algebra.adjoin ℂ ({jField N} : Set (FunctionField N))) (BaseField N) (FunctionField N)
  have hcard : Fintype.card s = (PrincipalCuspWidth.Gpm N).index :=
    (Module.finrank_eq_card_basis b).symm.trans
      (LevelNExactDegree.finrank_adjoin_jField_eq_Gpm_index N)
  let e : s ≃ Fin (PrincipalCuspWidth.Gpm N).index := Fintype.equivFinOfCardEq hcard
  refine ⟨b.reindex e, ?_⟩
  intro i
  simpa only [Basis.reindex_apply] using hb (e.symm i)

theorem ord_nonneg_of_integral_of_not_mem_inftyFiber
    {f : FunctionField N}
    (hf : IsIntegral (Algebra.adjoin ℂ ({jField N} : Set (FunctionField N))) f)
    (P : Place ℂ (FunctionField N)) (hP : P ∉ fiber N (inftyBasePlace N)) :
    0 ≤ P.ord f := by
  have hj : jField N ∈ P.toValuationSubring :=
    P.mem_of_ord_nonneg (transcendental_jField N).ne_zero
      (le_of_not_gt ((ord_j_neg_iff_mem_inftyFiber N P).not.mpr hP))
  apply P.ord_nonneg_of_mem
  exact TranscendentalIntegralChart.chart_subset_valuationSubring_of_mem P hj hf

theorem exists_integral_basis_regular_outside :
    ∃ b : Basis (Fin (PrincipalCuspWidth.Gpm N).index) (BaseField N) (FunctionField N),
      ∀ i, ∀ P : Place ℂ (FunctionField N), P ∉ fiber N (inftyBasePlace N) →
        0 ≤ P.ord (b i) := by
  obtain ⟨b, hb⟩ := exists_integral_basis N
  exact ⟨b, fun i P hP => ord_nonneg_of_integral_of_not_mem_inftyFiber N (hb i) P hP⟩

theorem exists_common_pole_bound {n : ℕ} (u : Fin n → FunctionField N)
    (hu : ∀ i, ∀ P : Place ℂ (FunctionField N), P ∉ fiber N (inftyBasePlace N) →
      0 ≤ P.ord (u i)) :
    ∃ c : ℕ, ∀ i, u i ∈ LSpace (c • poleDivisor N) := by
  classical
  let c := (Finset.univ : Finset (Fin n)).sup fun i =>
    (fiber N (inftyBasePlace N)).sup fun P => (-(P.ord (u i))).toNat
  refine ⟨c, fun i => ?_⟩
  rw [mem_lSpace_iff_ord]
  refine Or.inr fun P => ?_
  simp only [Finsupp.smul_apply, nsmul_eq_mul, poleDivisor_apply]
  by_cases hP : P ∈ fiber N (inftyBasePlace N)
  · rw [ite_eq_left hP]
    have h₁ : (-(P.ord (u i))).toNat ≤
        (fiber N (inftyBasePlace N)).sup (fun Q => (-(Q.ord (u i))).toNat) :=
      Finset.le_sup (f := fun Q => (-(Q.ord (u i))).toNat) hP
    have h₂ : (fiber N (inftyBasePlace N)).sup (fun Q => (-(Q.ord (u i))).toNat) ≤ c :=
      Finset.le_sup (f := fun k =>
        (fiber N (inftyBasePlace N)).sup fun Q => (-(Q.ord (u k))).toNat)
        (Finset.mem_univ i)
    have h₃ : -(P.ord (u i)) ≤ (c : ℤ) := by
      have := Int.self_le_toNat (-(P.ord (u i)))
      omega
    have he : (1 : ℤ) ≤ P.ramificationIndex (F := BaseField N) := by
      exact_mod_cast ramificationIndex_pos N P
    nlinarith [Int.natCast_nonneg c]
  · rw [ite_eq_right hP, mul_zero, neg_zero]
    exact hu i P hP

theorem exists_basis_in_lSpace :
    ∃ (b : Basis (Fin (PrincipalCuspWidth.Gpm N).index) (BaseField N) (FunctionField N))
      (c : ℕ), ∀ i, b i ∈ LSpace (c • poleDivisor N) := by
  obtain ⟨b, hb⟩ := exists_integral_basis_regular_outside N
  obtain ⟨c, hc⟩ := exists_common_pole_bound N b hb
  exact ⟨b, c, hc⟩

theorem mul_mem_lSpace_add {D E : Divisor ℂ (FunctionField N)} {f g : FunctionField N}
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

theorem pow_mem_lSpace_nsmul {B : Divisor ℂ (FunctionField N)} {f : FunctionField N}
    (hf : f ∈ LSpace B) (k : ℕ) : f ^ k ∈ LSpace (k • B) := by
  induction k with
  | zero => simpa using one_mem_lSpace_zero (K := ℂ) (F := FunctionField N)
  | succ k ih =>
    rw [pow_succ, succ_nsmul]
    exact mul_mem_lSpace_add N ih hf

theorem pow_mul_mem_lSpace {c : ℕ} {f : FunctionField N}
    (hf : f ∈ LSpace (c • poleDivisor N)) (k : ℕ) :
    jField N ^ k * f ∈ LSpace ((k + c) • poleDivisor N) := by
  rw [add_nsmul]
  exact mul_mem_lSpace_add N
    (pow_mem_lSpace_nsmul N (jField_mem_lSpace_poleDivisor N) k) hf

theorem pow_mul_mem_lSpace_of_le {c k m : ℕ} {f : FunctionField N}
    (hf : f ∈ LSpace (c • poleDivisor N)) (hkm : k + c ≤ m) :
    jField N ^ k * f ∈ LSpace (m • poleDivisor N) := by
  apply lSpace_mono (show (k + c) • poleDivisor N ≤ m • poleDivisor N from ?_)
    (pow_mul_mem_lSpace N hf k)
  intro P
  simp only [Finsupp.smul_apply, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkm) (poleDivisor_nonneg N P)

theorem linearIndependent_powers_jBase :
    LinearIndependent ℂ (fun k : ℕ => jBase N ^ k) := by
  have ht : Transcendental ℂ (jBase N) :=
    (transcendental_algebraMap_iff (R := ℂ) (S := BaseField N) (A := FunctionField N)
      (algebraMap (BaseField N) (FunctionField N)).injective).mp (transcendental_jField N)
  have hinj : Function.Injective (Polynomial.aeval (jBase N) :
      Polynomial ℂ →ₐ[ℂ] BaseField N) := transcendental_iff_injective.mp ht
  have hX : LinearIndependent ℂ (fun k : ℕ => (Polynomial.X : Polynomial ℂ) ^ k) := by
    have hb := (Polynomial.basisMonomials ℂ).linearIndependent
    simp only [Polynomial.coe_basisMonomials] at hb
    convert hb using 2 with k
    exact (Polynomial.monomial_one_right_eq_X_pow k).symm
  have heq : (fun k : ℕ => jBase N ^ k) =
      (fun k : ℕ => (Polynomial.aeval (jBase N) : Polynomial ℂ →ₐ[ℂ] BaseField N)
        (Polynomial.X ^ k)) := by
    funext k
    simp
  rw [heq]
  exact hX.map' (Polynomial.aeval (jBase N)).toLinearMap
    (LinearMap.ker_eq_bot_of_injective hinj)

theorem linearIndependent_powers_mul_basis
    (b : Basis (Fin (PrincipalCuspWidth.Gpm N).index) (BaseField N) (FunctionField N)) :
    LinearIndependent ℂ
      (fun p : ℕ × Fin (PrincipalCuspWidth.Gpm N).index => jField N ^ p.1 * b p.2) := by
  have h := linearIndependent_smul (R := ℂ) (S := BaseField N) (A := FunctionField N)
    (linearIndependent_powers_jBase N) b.linearIndependent
  have hj : algebraMap (BaseField N) (FunctionField N) (jBase N) = jField N :=
    IntermediateField.AdjoinSimple.algebraMap_gen ℂ (jField N)
  simpa only [Algebra.smul_def, map_pow, hj] using h

theorem ell_poleDivisor_lower_bound
    (b : Basis (Fin (PrincipalCuspWidth.Gpm N).index) (BaseField N) (FunctionField N))
    {c : ℕ} (hc : ∀ i, b i ∈ LSpace (c • poleDivisor N))
    {m : ℕ} (hm : c ≤ m) :
    ((PrincipalCuspWidth.Gpm N).index : ℤ) * ((m : ℤ) - c + 1) ≤
      ell (m • poleDivisor N) := by
  classical
  let g : Fin (m - c + 1) × Fin (PrincipalCuspWidth.Gpm N).index →
      LSpace (m • poleDivisor N) := fun p =>
    ⟨jField N ^ (p.1 : ℕ) * b p.2,
      pow_mul_mem_lSpace_of_le N (hc p.2) (by have := p.1.isLt; omega)⟩
  have hsub : LinearIndependent ℂ (fun p => (g p : FunctionField N)) := by
    have heq : (fun p => (g p : FunctionField N)) =
        (fun p : ℕ × Fin (PrincipalCuspWidth.Gpm N).index => jField N ^ p.1 * b p.2) ∘
          (fun p : Fin (m - c + 1) × Fin (PrincipalCuspWidth.Gpm N).index =>
            ((p.1 : ℕ), p.2)) := rfl
    rw [heq]
    refine (linearIndependent_powers_mul_basis N b).comp _ ?_
    intro p q hpq
    simp only [Prod.mk.injEq] at hpq
    exact Prod.ext (Fin.val_injective hpq.1) hpq.2
  have hg : LinearIndependent ℂ g := hsub.of_comp (LSpace (m • poleDivisor N)).subtype
  have hcard := hg.fintype_card_le_finrank
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at hcard
  have hZ : (((m - c + 1) * (PrincipalCuspWidth.Gpm N).index : ℕ) : ℤ) ≤
      (ell (m • poleDivisor N) : ℤ) := by exact_mod_cast hcard
  push_cast [Nat.cast_sub hm] at hZ
  nlinarith

theorem exists_poleDivisor_linear_growth :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m →
      ((PrincipalCuspWidth.Gpm N).index : ℤ) * ((m : ℤ) - c + 1) ≤
        ell (m • poleDivisor N) := by
  obtain ⟨b, c, hc⟩ := exists_basis_in_lSpace N
  exact ⟨c, fun m hm => ell_poleDivisor_lower_bound N b hc hm⟩

theorem exists_degree_sub_ell_poleDivisor_bounded :
    ∃ c : ℕ, ∀ m : ℕ, c ≤ m →
      Divisor.degree (m • poleDivisor N) - ell (m • poleDivisor N) ≤
        ((PrincipalCuspWidth.Gpm N).index : ℤ) * ((c : ℤ) - 1) := by
  obtain ⟨c, hc⟩ := exists_poleDivisor_linear_growth N
  refine ⟨c, fun m hm => ?_⟩
  have h := hc m hm
  rw [map_nsmul, nsmul_eq_mul, degree_poleDivisor]
  nlinarith

end IntervalsTuran.OriginalProof.Section2.FunctionFieldPoleBasis
