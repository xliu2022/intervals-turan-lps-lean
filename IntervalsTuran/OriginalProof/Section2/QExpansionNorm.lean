/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/jacobian-work/source/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionFunctionField
public import Mathlib.NumberTheory.ModularForms.NormTrace
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.Polynomial.Homogenize

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite

namespace JOneESNorm

open ModularForm UpperHalfPlane SlashInvariantForm Polynomial
open scoped MatrixGroups ModularForm

variable {Γ : Subgroup SL(2, ℤ)} [Γ.FiniteIndex] {k : ℤ}

abbrev Cos (Γ : Subgroup SL(2, ℤ)) : Type := ↥𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ

noncomputable scoped instance : Fintype (Cos Γ) := Fintype.ofFinite _

omit [Γ.FiniteIndex] in

theorem one_mem_strictPeriods (hT : ModularGroup.T ∈ Γ) : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, hT, ?_⟩
  ext i j
  change (((ModularGroup.T i j : ℤ) : ℝ)) = _
  fin_cases i <;> fin_cases j <;>
    norm_num [ModularGroup.T, Matrix.GeneralLinearGroup.upperRightHom]

section Linear

variable (f g : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)

omit [Γ.FiniteIndex] in
theorem quotientFunc_smul_sub (c : ℂ) (q : (Cos Γ)) :
    quotientFunc (c • g - f) q = c • quotientFunc g q - quotientFunc f q := by
  induction q using Quotient.inductionOn with
  | h r =>
    simp only [quotientFunc_mk]
    obtain ⟨γ, hγ⟩ := r.2
    have hr : (r.val)⁻¹ = ((γ⁻¹ : SL(2, ℤ)) : GL (Fin 2) ℝ) := by rw [← hγ, ← map_inv]; rfl
    rw [hr, ← ModularForm.SL_slash, ← ModularForm.SL_slash, ← ModularForm.SL_slash,
      FunLike.coe_sub, FunLike.coe_smul, sub_eq_add_neg, SlashAction.add_slash,
      SlashAction.neg_slash, ModularForm.SL_smul_slash, sub_eq_add_neg]

theorem norm_smul_sub_apply (c : ℂ) (τ : ℍ) :
    (ModularForm.norm 𝒮ℒ (c • g - f)) τ = ∏ q : (Cos Γ), (c * quotientFunc g q τ - quotientFunc f q τ) := by
  have h := ModularForm.coe_norm 𝒮ℒ (c • g - f)
  rw [h]
  rw [Finset.prod_apply]
  refine Fintype.prod_congr _ _ (fun q => ?_)
  rw [quotientFunc_smul_sub]
  simp

noncomputable def charPolyAt (τ : ℍ) : ℂ[X] :=
  ∏ q : (Cos Γ), (C (quotientFunc g q τ) * X - C (quotientFunc f q τ))

theorem eval_charPolyAt (c : ℂ) (τ : ℍ) :
    (charPolyAt f g τ).eval c = (ModularForm.norm 𝒮ℒ (c • g - f)) τ := by
  rw [norm_smul_sub_apply, charPolyAt, eval_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  ring

theorem natDegree_linear_le (a b : ℂ) : (C a * X - C b).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans ?_
  refine max_le ?_ (by simp)
  exact (natDegree_C_mul_le _ _).trans (by simp)

theorem card_cos : (Finset.univ : Finset (Cos Γ)).card = Nat.card (Cos Γ) := by
  rw [Nat.card_eq_fintype_card, Finset.card_univ]

theorem natDegree_charPolyAt_le (τ : ℍ) : (charPolyAt f g τ).natDegree ≤ Nat.card (Cos Γ) := by
  rw [charPolyAt]
  refine (natDegree_prod_le _ _).trans ?_
  refine (Finset.sum_le_sum fun q _ => natDegree_linear_le
    (quotientFunc g q τ) (quotientFunc f q τ)).trans ?_
  rw [Finset.sum_const, smul_eq_mul, mul_one, card_cos]

theorem coeff_charPolyAt_card (τ : ℍ) :
    (charPolyAt f g τ).coeff (Nat.card (Cos Γ)) = (ModularForm.norm 𝒮ℒ g) τ := by
  have hc : (Finset.univ : Finset (Cos Γ)).card * 1 = Nat.card (Cos Γ) := by rw [mul_one, card_cos]
  rw [charPolyAt]
  conv_lhs => rw [← hc, coeff_prod_of_natDegree_le (s := Finset.univ) (n := 1)
    (f := fun q : Cos Γ => C (quotientFunc g q τ) * X - C (quotientFunc f q τ))
    (h := fun q _ => natDegree_linear_le _ _)]
  rw [ModularForm.coe_norm, Finset.prod_apply]
  refine Fintype.prod_congr _ _ (fun q => ?_)
  simp

def node (n : ℕ) (j : Fin (n + 1)) : ℂ := (j : ℕ)

theorem node_injOn (n : ℕ) : Set.InjOn (node n) (Finset.univ : Finset (Fin (n + 1))) := by
  intro i _ j _ h
  simp only [node, Nat.cast_inj] at h
  exact Fin.ext h

noncomputable def lag (n : ℕ) (j : Fin (n + 1)) : ℂ[X] :=
  Lagrange.basis (Finset.univ : Finset (Fin (n + 1))) (node n) j

theorem charPolyAt_eq_sum (τ : ℍ) :
    charPolyAt f g τ = ∑ j : Fin (Nat.card (Cos Γ) + 1),
      C ((ModularForm.norm 𝒮ℒ ((node _ j) • g - f)) τ) * lag (Nat.card (Cos Γ)) j := by
  classical
  have hdeg : (charPolyAt f g τ).degree < (Finset.univ : Finset (Fin (Nat.card (Cos Γ) + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    refine lt_of_le_of_lt (degree_le_natDegree) ?_
    exact_mod_cast Nat.lt_succ_of_le (natDegree_charPolyAt_le f g τ)
  have h := Lagrange.eq_interpolate (f := charPolyAt f g τ) (node_injOn (Nat.card (Cos Γ))) hdeg
  rw [h, Lagrange.interpolate_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_charPolyAt]
  rfl

noncomputable def coeffForm (i : ℕ) : ModularForm 𝒮ℒ (k * Nat.card (Cos Γ)) :=
  ∑ j : Fin (Nat.card (Cos Γ) + 1), ((lag (Nat.card (Cos Γ)) j).coeff i) • ModularForm.norm 𝒮ℒ ((node _ j) • g - f)

omit [Γ.FiniteIndex] in
theorem coe_finset_sum {ι : Type*} {k' : ℤ} (s : Finset ι) (F : ι → ModularForm 𝒮ℒ k') :
    ((∑ i ∈ s, F i : ModularForm 𝒮ℒ k') : ℍ → ℂ) = ∑ i ∈ s, (F i : ℍ → ℂ) :=
  map_sum (FunLike.coeAddMonoidHom (ModularForm 𝒮ℒ k') UpperHalfPlane ℂ) F s

theorem coeffForm_apply (i : ℕ) (τ : ℍ) : coeffForm f g i τ = (charPolyAt f g τ).coeff i := by
  rw [coeffForm, coe_finset_sum, Finset.sum_apply, charPolyAt_eq_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_apply, coeff_C_mul, smul_eq_mul, mul_comm]

theorem coe_coeffForm_card : (coeffForm f g (Nat.card (Cos Γ)) : ℍ → ℂ) = ModularForm.norm 𝒮ℒ g := by
  funext τ
  rw [coeffForm_apply, coeff_charPolyAt_card]

theorem eval_homogenize_linear (a b x y : ℂ) :
    MvPolynomial.eval ![x, y] ((C a * X - C b).homogenize 1) = a * x - b * y := by
  rw [homogenize_sub, homogenize_C_mul, homogenize_X one_ne_zero, homogenize_C]
  simp

theorem eval_homogenize_eq_sum (p : ℂ[X]) (n : ℕ) (x y : ℂ) :
    MvPolynomial.eval ![x, y] (p.homogenize n) =
      ∑ i ∈ Finset.range (n + 1), p.coeff i * x ^ i * y ^ (n - i) := by
  simp only [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.update_eq_add_single, Finsupp.prod_add_index',
    Finsupp.prod_single_index, Finsupp.prod_single_index]
  · simp [mul_assoc]
  all_goals simp [pow_add]

theorem sum_coeffForm_mul_pow_eq_zero (τ : ℍ) :
    ∑ i ∈ Finset.range (Nat.card (Cos Γ) + 1),
      coeffForm f g i τ * f τ ^ i * g τ ^ (Nat.card (Cos Γ) - i) = 0 := by
  simp_rw [coeffForm_apply]
  rw [← eval_homogenize_eq_sum]

  have hcard : Nat.card (Cos Γ) = ∑ _q ∈ (Finset.univ : Finset (Cos Γ)), 1 := by
    simp [Nat.card_eq_fintype_card]
  rw [charPolyAt, hcard, homogenize_finsetProd (fun q _ => natDegree_linear_le _ _), map_prod]
  simp_rw [eval_homogenize_linear]

  refine Finset.prod_eq_zero (Finset.mem_univ (QuotientGroup.mk (1 : ↥𝒮ℒ) : (Cos Γ))) ?_
  have h1 : ∀ (φ : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k),
      quotientFunc φ (QuotientGroup.mk (1 : ↥𝒮ℒ) : (Cos Γ)) = (φ : ℍ → ℂ) ∣[k] ((1 : ↥𝒮ℒ) : GL (Fin 2) ℝ)⁻¹ :=
    fun φ => rfl
  rw [h1, h1]
  simp only [OneMemClass.coe_one, inv_one, SlashAction.slash_one]
  ring

def Nice (F : ℍ → ℂ) : Prop := AnalyticAt ℂ (cuspFunction 1 F) 0

theorem Nice.mul {F G : ℍ → ℂ} (hF : Nice F) (hG : Nice G) : Nice (F * G) := by
  unfold Nice at *
  rw [cuspFunction_mul hF.continuousAt hG.continuousAt]
  exact hF.mul hG

theorem Nice.add {F G : ℍ → ℂ} (hF : Nice F) (hG : Nice G) : Nice (F + G) := by
  unfold Nice at *
  rw [cuspFunction_add hF.continuousAt hG.continuousAt]
  exact hF.add hG

theorem nice_one : Nice (1 : ℍ → ℂ) := by
  have : (1 : ℍ → ℂ) = ⇑(1 : ModularForm 𝒮ℒ 0) := rfl
  unfold Nice; rw [this]
  exact ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL

theorem nice_zero : Nice (0 : ℍ → ℂ) := by
  have : (0 : ℍ → ℂ) = ⇑(0 : ModularForm 𝒮ℒ 0) := rfl
  unfold Nice; rw [this]
  exact ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL

theorem Nice.pow {F : ℍ → ℂ} (hF : Nice F) : ∀ n : ℕ, Nice (F ^ n)
  | 0 => by rw [pow_zero]; exact nice_one
  | n + 1 => by rw [pow_succ]; exact (Nice.pow hF n).mul hF

theorem qExpansion_pow' {F : ℍ → ℂ} (hF : Nice F) :
    ∀ n : ℕ, qExpansion 1 (F ^ n) = qExpansion 1 F ^ n
  | 0 => by rw [pow_zero, pow_zero, qExpansion_one]
  | n + 1 => by
    rw [pow_succ, pow_succ, qExpansion_mul (Nice.pow hF n) hF, qExpansion_pow' hF n]

theorem Nice.sum {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, Nice (F i)) :
    Nice (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact nice_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem qExpansion_sum' {ι : Type*} (s : Finset ι) {F : ι → ℍ → ℂ} (hF : ∀ i ∈ s, Nice (F i)) :
    qExpansion 1 (∑ i ∈ s, F i) = ∑ i ∈ s, qExpansion 1 (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, qExpansion_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      qExpansion_add (hF a (Finset.mem_insert_self a s))
        (Nice.sum s fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hF i (Finset.mem_insert_of_mem hi)]

variable (hT : ModularGroup.T ∈ Γ)
include hT

omit [Γ.FiniteIndex] in
theorem nice_of_modularForm {k' : ℤ} (h : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k') : Nice (h : ℍ → ℂ) :=
  ModularFormClass.analyticAt_cuspFunction_zero _ one_pos (one_mem_strictPeriods hT)

omit hT in
theorem nice_of_levelOne {k' : ℤ} (h : ModularForm 𝒮ℒ k') : Nice (h : ℍ → ℂ) :=
  ModularFormClass.analyticAt_cuspFunction_zero _ one_pos one_mem_strictPeriods_SL

theorem sum_qExpansion_coeffForm_mul_pow_eq_zero :
    ∑ i ∈ Finset.range (Nat.card (Cos Γ) + 1),
      qExpansion 1 (coeffForm f g i : ℍ → ℂ) * qExpansion 1 (f : ℍ → ℂ) ^ i *
        qExpansion 1 (g : ℍ → ℂ) ^ (Nat.card (Cos Γ) - i) = 0 := by

  set R : ℍ → ℂ := ∑ i ∈ Finset.range (Nat.card (Cos Γ) + 1),
    (coeffForm f g i : ℍ → ℂ) * (f : ℍ → ℂ) ^ i * (g : ℍ → ℂ) ^ (Nat.card (Cos Γ) - i) with hR
  have hR0 : R = 0 := by
    funext τ
    simp only [hR, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply]
    exact sum_coeffForm_mul_pow_eq_zero f g τ
  have hnice : ∀ i ∈ Finset.range (Nat.card (Cos Γ) + 1),
      Nice ((coeffForm f g i : ℍ → ℂ) * (f : ℍ → ℂ) ^ i * (g : ℍ → ℂ) ^ (Nat.card (Cos Γ) - i)) :=
    fun i _ => ((nice_of_levelOne _).mul ((nice_of_modularForm hT f).pow i)).mul
      ((nice_of_modularForm hT g).pow _)
  have h := congrArg (qExpansion 1) hR0
  rw [qExpansion_zero, hR, qExpansion_sum' _ hnice] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [qExpansion_mul ((nice_of_levelOne _).mul ((nice_of_modularForm hT f).pow i))
      ((nice_of_modularForm hT g).pow _),
    qExpansion_mul (nice_of_levelOne _) ((nice_of_modularForm hT f).pow i),
    qExpansion_pow' (nice_of_modularForm hT f), qExpansion_pow' (nice_of_modularForm hT g)]

omit hT in

theorem qExpansion_coeffForm_card_ne_zero (hg : g ≠ 0) :
    qExpansion 1 (coeffForm f g (Nat.card (Cos Γ)) : ℍ → ℂ) ≠ 0 := by
  rw [coe_coeffForm_card]
  intro h
  rw [ModularForm.qExpansion_eq_zero_iff one_pos one_mem_strictPeriods_SL] at h
  exact ModularForm.norm_ne_zero 𝒮ℒ (f := g) (by
    intro h0; exact hg (DFunLike.coe_injective (by simpa using h0))) h

end Linear

end JOneESNorm

end IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite
