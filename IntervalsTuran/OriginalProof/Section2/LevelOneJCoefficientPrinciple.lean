/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The triangular Fourier coefficient proof is adapted from the fixed upstream
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_WLight_levelOne_hauptmodul_package (originally Anthropic, PBC).
The pre-existing retained source is in verification/next-v0.12/hdimension-route-sources.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularPoleCoefficientRing
public import IntervalsTuran.OriginalProof.Section2.LevelOneJHauptmodul

/-! # The coefficient field of a polynomial in j

For a full modular invariant holomorphic function whose cleared Fourier
coefficients lie in K, the actual Hauptmodul polynomial has coefficients in K.
The triangular basis E4^(3i) Δ^(m-i) proves this without a rational-structure
assumption.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open UpperHalfPlane ModularForm CuspForm ModularForm.CuspForm Polynomial Real.Polynomial
open EisensteinSeries
open scoped MatrixGroups Manifold ModularForm

namespace IntervalsTuran.OriginalProof.Section2.LevelOneJCoefficientPrinciple

open AnalyticJBasic
open LevelOneJHauptmodul (discPowForm discPowForm_coe)
open WeierstrassTorsionQExpansion (qExpansion_coeff_width)

lemma coeff_pow_eq_zero_of_lt {D : PowerSeries ℂ} (hD0 : D.coeff 0 = 0) {k n : ℕ}
    (hn : n < k) : (D ^ k).coeff n = 0 := by
  have hX : (PowerSeries.X : PowerSeries ℂ) ∣ D :=
    PowerSeries.X_dvd_iff.mpr (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff])
  exact PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hX k) n hn

lemma coeff_pow_self {D : PowerSeries ℂ} (hD0 : D.coeff 0 = 0) (k : ℕ) :
    (D ^ k).coeff k = (D.coeff 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    rw [Finset.sum_eq_single (k, 1)]
    · rw [ih, pow_succ]
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
      have hab' : a + b = k + 1 := hab
      rcases lt_or_ge a k with ha | ha
      · rw [coeff_pow_eq_zero_of_lt hD0 ha, zero_mul]
      · have hb : b = 0 ∨ b = 1 := by omega
        rcases hb with rfl | rfl
        · rw [hD0, mul_zero]
        · have hak : a = k := by omega
          exact absurd (by rw [hak]) hne
    · intro hmem
      exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr
        (show (k, 1).1 + (k, 1).2 = k + 1 from rfl)) hmem

lemma coeff_mul_pow_at_order {p D : PowerSeries ℂ} (hD0 : D.coeff 0 = 0) (k : ℕ) :
    (p * D ^ k).coeff k = p.coeff 0 * (D.coeff 1) ^ k := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (0, k)]
  · rw [coeff_pow_self hD0]
  · rintro ⟨a, b⟩ hab hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
    have hab' : a + b = k := hab
    rcases Nat.lt_or_ge b k with h | h
    · rw [coeff_pow_eq_zero_of_lt hD0 h, mul_zero]
    · have ha0 : a = 0 := by omega
      have hbk : b = k := by omega
      subst ha0 hbk
      exact absurd rfl hne
  · intro hmem
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.mpr
      (show (0, k).1 + (0, k).2 = k from Nat.zero_add k)) hmem

lemma coeff_mul_pow_eq_zero_of_lt {p D : PowerSeries ℂ} (hD0 : D.coeff 0 = 0) {k n : ℕ}
    (hn : n < k) : (p * D ^ k).coeff n = 0 := by
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun ⟨a, b⟩ hab => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  have hab' : a + b = n := hab
  rw [coeff_pow_eq_zero_of_lt hD0 (show b < k by omega), mul_zero]

def polyDiscSeries (m : ℕ) (P : Polynomial ℂ) : PowerSeries ℂ :=
  ∑ i ∈ Finset.range (m + 1),
    PowerSeries.C (P.coeff i) * (qExpansion 1 E₄) ^ (3 * i) *
      (qExpansion 1 ModularForm.discriminant) ^ (m - i)

lemma discriminant_qExpansion_coeff_zero :
    (qExpansion 1 ModularForm.discriminant).coeff 0 = 0 :=
  CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

section A3K

open UpperHalfPlane ModularForm _root_.ModularFormClass CuspForm ModularForm.CuspForm EisensteinSeries
open scoped MatrixGroups

variable (k : IntermediateField ℚ ℂ)

lemma kCoeff_mul {p q : PowerSeries ℂ} (hp : ∀ n : ℕ, p.coeff n ∈ k)
    (hq : ∀ n : ℕ, q.coeff n ∈ k) : ∀ n : ℕ, (p * q).coeff n ∈ k := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact sum_mem fun ij _ => mul_mem (hp ij.1) (hq ij.2)

lemma kCoeff_pow {p : PowerSeries ℂ} (hp : ∀ n : ℕ, p.coeff n ∈ k) (m : ℕ) :
    ∀ n : ℕ, (p ^ m).coeff n ∈ k := by
  induction m with
  | zero =>
    intro n
    rw [pow_zero, PowerSeries.coeff_one]
    split <;> simp [one_mem, zero_mem]
  | succ m ih =>
    rw [pow_succ]
    exact kCoeff_mul k ih hp

lemma kCoeff_of_rat {p : PowerSeries ℂ} (hp : ∀ n : ℕ, ∃ q : ℚ, p.coeff n = (q : ℂ)) :
    ∀ n : ℕ, p.coeff n ∈ k := by
  intro n
  obtain ⟨q, hq⟩ := hp n
  rw [hq]
  exact SubfieldClass.ratCast_mem k q

lemma kCoeff_E4 : ∀ n : ℕ, (qExpansion 1 E₄).coeff n ∈ k := by
  intro n
  rw [← QExpansionFieldFinite.JOneESRat.isIntegralQExp_E4, PowerSeries.coeff_map]
  exact k.intCast_mem _

lemma kCoeff_discriminant : ∀ n : ℕ, (qExpansion 1 ModularForm.discriminant).coeff n ∈ k := by
  intro n
  simpa only [pow_one, CuspForm.coe_discriminant, Nat.cast_one] using
    ModularPoleCoefficientRing.qExpansion_discPow_coeff_mem k (N := 1) 1 n

lemma triangular_aux_mem (m : ℕ) :
    ∀ d : ℕ, d ≤ m → ∀ c : ℕ → ℂ,
      (∀ n : ℕ, (∑ i ∈ Finset.range (d + 1),
        PowerSeries.C (c i) * (qExpansion 1 E₄) ^ (3 * i) *
          (qExpansion 1 ModularForm.discriminant) ^ (m - i)).coeff n ∈ k) →
      ∀ i : ℕ, i ≤ d → c i ∈ k := by
  intro d
  induction d with
  | zero =>
    intro _ c hser i hi
    obtain rfl : i = 0 := Nat.le_zero.mp hi
    have hq := hser m
    rwa [Finset.sum_range_one, Nat.mul_zero, pow_zero, mul_one, Nat.sub_zero,
      coeff_mul_pow_at_order discriminant_qExpansion_coeff_zero,
      ModularForm.discriminant_qExpansion_coeff_one, one_pow, mul_one,
      PowerSeries.coeff_zero_C] at hq
  | succ d ihd =>
    intro hd1 c hser
    have htop : c (d + 1) ∈ k := by
      have hq := hser (m - (d + 1))
      rw [Finset.sum_range_succ, map_add] at hq
      have hlow : (∑ i ∈ Finset.range (d + 1),
          PowerSeries.C (c i) * (qExpansion 1 E₄) ^ (3 * i) *
            (qExpansion 1 ModularForm.discriminant) ^ (m - i)).coeff (m - (d + 1)) = 0 := by
        rw [map_sum]
        refine Finset.sum_eq_zero fun i hi' => ?_
        rw [Finset.mem_range] at hi'
        exact coeff_mul_pow_eq_zero_of_lt discriminant_qExpansion_coeff_zero (by omega)
      rwa [hlow, zero_add, coeff_mul_pow_at_order discriminant_qExpansion_coeff_zero,
        ModularForm.discriminant_qExpansion_coeff_one, one_pow, mul_one,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_eq_constantCoeff, map_pow,
        ← PowerSeries.coeff_zero_eq_constantCoeff,
        E_qExpansion_coeff_zero (by norm_num) ⟨2, rfl⟩, one_pow, mul_one] at hq
    intro i hi
    rcases Nat.lt_or_ge i (d + 1) with hil | hig
    · refine ihd (by omega) c (fun n => ?_) i (by omega)
      have hq := hser n
      have hterm : (PowerSeries.C (c (d + 1)) *
          (qExpansion 1 E₄) ^ (3 * (d + 1)) *
          (qExpansion 1 ModularForm.discriminant) ^ (m - (d + 1))).coeff n ∈ k := by
        refine kCoeff_mul k (kCoeff_mul k ?_ (kCoeff_pow k (kCoeff_E4 k) _))
          (kCoeff_pow k (kCoeff_discriminant k) _) n
        intro n'
        rw [PowerSeries.coeff_C]
        split
        · exact htop
        · exact zero_mem k
      rw [Finset.sum_range_succ, map_add] at hq
      have := sub_mem hq hterm
      rwa [add_sub_cancel_right] at this
    · obtain rfl : i = d + 1 := by omega
      exact htop

theorem levelOne_qexp_principle_mem (m : ℕ) (P : Polynomial ℂ) (hdeg : P.natDegree ≤ m)
    (hrat : ∀ n : ℕ, (polyDiscSeries m P).coeff n ∈ k) :
    ∀ i : ℕ, P.coeff i ∈ k := by
  intro i
  rcases Nat.lt_or_ge m i with him | him
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact zero_mem k
  · refine triangular_aux_mem k m m le_rfl (fun i => P.coeff i) (fun n => ?_) i him
    simpa [polyDiscSeries] using hrat n

end A3K

section KBridge

open UpperHalfPlane ModularForm _root_.ModularFormClass CuspForm ModularForm.CuspForm Polynomial Real.Polynomial
open scoped MatrixGroups

noncomputable def polyDiscForm (m : ℕ) (P : Polynomial ℂ) : ModularForm 𝒮ℒ (12 * m) :=
  ∑ i ∈ (Finset.range (m + 1)).attach,
    P.coeff i.1 • ModularForm.mcast
      (by
        have hi := Finset.mem_range.mp i.2
        rw [Nat.cast_sub (by omega : i.1 ≤ m)]
        push_cast
        ring)
      ((E₄.pow (3 * i.1)).mul (discPowForm (m - i.1)))

lemma polyDiscForm_term_apply {m i : ℕ} (c : ℂ)
    (h : ((3 * i : ℕ) : ℤ) * 4 + 12 * ((m - i : ℕ) : ℤ) = 12 * (m : ℤ)) (τ : ℍ) :
    (c • ModularForm.mcast h ((E₄.pow (3 * i)).mul (discPowForm (m - i)))) τ =
      c * (E₄ τ ^ (3 * i) * CuspForm.discriminant τ ^ (m - i)) := by
  rw [smul_apply, smul_eq_mul,
    congrFun (ModularForm.coe_mcast h _) τ,
    congrFun (ModularForm.coe_mul _ _) τ, Pi.mul_apply,
    congrFun (ModularForm.coe_pow E₄ (3 * i)) τ, Pi.pow_apply,
    congrFun (discPowForm_coe (m - i)) τ, Pi.pow_apply]

lemma polyDiscForm_coe {m : ℕ} {P : Polynomial ℂ} (hdeg : P.natDegree ≤ m) :
    ⇑(polyDiscForm m P) =
      (fun τ : ℍ => Polynomial.eval (j τ) P) * ⇑CuspForm.discriminant ^ m := by
  funext τ
  have hΔ0 : CuspForm.discriminant τ ≠ 0 := by
    rw [congrFun CuspForm.coe_discriminant τ]
    exact ModularForm.discriminant_ne_zero τ
  have hsum : (polyDiscForm m P) τ = ∑ i ∈ (Finset.range (m + 1)).attach,
      P.coeff i.1 * (E₄ τ ^ (3 * i.1) * CuspForm.discriminant τ ^ (m - i.1)) := by
    rw [polyDiscForm, ← FunLike.coeAddMonoidHom_apply (F := ModularForm 𝒮ℒ (12 * m)), map_sum]
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => polyDiscForm_term_apply _ _ τ
  rw [hsum, Pi.mul_apply, Pi.pow_apply]
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_mul,
    Finset.sum_attach (Finset.range (m + 1))
      (fun i => P.coeff i * (E₄ τ ^ (3 * i) * CuspForm.discriminant τ ^ (m - i)))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have him : i ≤ m := by
    rw [Finset.mem_range] at hi
    omega
  have hj : j τ = E₄ τ ^ 3 / CuspForm.discriminant τ := by
    rw [j, congrFun CuspForm.coe_discriminant τ]
  rw [hj, div_pow, ← pow_mul, mul_comm 3 i,
    show CuspForm.discriminant τ ^ m = CuspForm.discriminant τ ^ i *
      CuspForm.discriminant τ ^ (m - i) from by rw [← pow_add, Nat.add_sub_cancel' him]]
  have hcancel : E₄ τ ^ (i * 3) / CuspForm.discriminant τ ^ i *
      (CuspForm.discriminant τ ^ i * CuspForm.discriminant τ ^ (m - i)) =
      E₄ τ ^ (i * 3) * CuspForm.discriminant τ ^ (m - i) := by
    rw [div_mul_eq_mul_div, mul_comm (CuspForm.discriminant τ ^ i) _, ← mul_assoc,
      mul_div_assoc, div_self (pow_ne_zero i hΔ0), mul_one]
  rw [mul_assoc, hcancel]

lemma qExpansion_finset_sum {ι : Type*} (s : Finset ι) {w : ℤ}
    (f : ι → ModularForm 𝒮ℒ w) :
    qExpansion 1 ((∑ i ∈ s, f i : ModularForm 𝒮ℒ w)) = ∑ i ∈ s, qExpansion 1 (f i) := by
  induction s using Finset.cons_induction with
  | empty => simpa using qExpansion_zero 1
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ← ih]
    exact ModularForm.qExpansion_add one_pos one_mem_strictPeriods_SL (f a) (∑ i ∈ s, f i)

theorem qExpansion_polyDiscForm (m : ℕ) (P : Polynomial ℂ) :
    qExpansion 1 (polyDiscForm m P) = polyDiscSeries m P := by
  rw [polyDiscForm, qExpansion_finset_sum, polyDiscSeries,
    ← Finset.sum_attach (Finset.range (m + 1))
      (fun i => PowerSeries.C (P.coeff i) * (qExpansion 1 E₄) ^ (3 * i) *
        (qExpansion 1 ModularForm.discriminant) ^ (m - i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_mcast,
    ModularForm.qExpansion_mul one_pos one_mem_strictPeriods_SL,
    ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
  have hdisc : qExpansion 1 (discPowForm (m - i.1)) =
      (qExpansion 1 ModularForm.discriminant) ^ (m - i.1) := by
    rw [discPowForm, ModularForm.qExpansion_mcast,
      ModularForm.qExpansion_pow one_pos one_mem_strictPeriods_SL]
    have hco : (⇑(CuspForm.toModularFormₗ CuspForm.discriminant) : ℍ → ℂ) =
        ModularForm.discriminant := by
      funext z
      rw [CuspForm.toModularFormₗ_apply]
      exact congrFun CuspForm.coe_discriminant z
    rw [hco]
  rw [hdisc]
  ext n
  rw [PowerSeries.coeff_smul, smul_eq_mul, mul_assoc, PowerSeries.coeff_C_mul]

end KBridge


variable {N : ℕ}

theorem kPole_invariant_eq_polynomial_j_mem {K : IntermediateField ℚ ℂ} [NeZero N]
    {a : ℍ → ℂ} (hk : ModularPoleCoefficientRing.KPole K N a) (hinv : ∀ γ : SL(2, ℤ), a ∣[(0 : ℤ)] γ = a) :
    ∃ P : Polynomial ℂ, (∀ i, P.coeff i ∈ K) ∧ a = fun τ => Polynomial.eval (j τ) P := by
  obtain ⟨hhol, m, hper, hbd, hmem⟩ := hk
  obtain ⟨P, hdeg, hP⟩ := LevelOneJHauptmodul.levelOne_holFn_eq_polynomial_j m a hhol hinv hbd
  have hfn : (a * ⇑CuspForm.discriminant ^ m : ℍ → ℂ) = ⇑(polyDiscForm m P) := by
    rw [hP]
    exact (polyDiscForm_coe hdeg).symm
  have h1 : ∀ n, (qExpansion 1 (polyDiscForm m P)).coeff n ∈ K := by
    intro n
    have hw := qExpansion_coeff_width (⇑(polyDiscForm m P) : ℍ → ℂ) (NeZero.ne N)
      (SlashInvariantFormClass.periodic_comp_ofComplex _ one_mem_strictPeriods_SL)
      (polyDiscForm m P).holo' (ModularFormClass.bdd_at_infty _) (N * n)
    rw [ite_eq_left ⟨n, rfl⟩, Nat.mul_div_cancel_left n (Nat.pos_of_ne_zero (NeZero.ne N))] at hw
    rw [← hw]
    have hm := hmem (N * n)
    rwa [hfn] at hm
  refine ⟨P, fun i => ?_, hP⟩
  have hmem1 := levelOne_qexp_principle_mem K m P hdeg (fun n => by
    rw [← qExpansion_polyDiscForm]
    exact h1 n) i
  exact hmem1


end IntervalsTuran.OriginalProof.Section2.LevelOneJCoefficientPrinciple
