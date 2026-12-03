/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

Selected from TianyiPeng/fermats-last-theorem at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, originally copyright Anthropic, PBC.
The complete source and adaptation records are retained under
external-audit/adapter-v0.15/weierstrass-torsion-coefficients/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.WeierstrassTorsionHolomorphy
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases

/-!
# Separation of torsion indices by normalized Weierstrass coefficients

The coefficients are finite exponent-fiber sums of the actual torsion-series
monomials. Their constant and low positive coefficients determine each nonzero
index in `(Z / N Z)^2` up to simultaneous sign. This file proves the coefficient
statement for natural representatives; the analytic identification of these
coefficients with the actual Weierstrass function is supplied separately.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.WeierstrassTorsionCoefficients

open Complex Real
open WeierstrassTorsionHolomorphy

abbrev WpIdx : Type := Unit ⊕ ℕ+ ⊕ ((ℕ+ × ℕ+) × Fin 3)

def wpMonCoeff (N a₁ a₂ : ℕ) : WpIdx → ℂ
  | Sum.inl _ => 1 / 12 + if a₁ = 0 then zetaN N ^ a₂ / (1 - zetaN N ^ a₂) ^ 2 else 0
  | Sum.inr (Sum.inl m) => if a₁ = 0 then 0 else ((m : ℕ) : ℂ) * zetaN N ^ (a₂ * (m : ℕ))
  | Sum.inr (Sum.inr (p, i)) =>
      ![((p.2 : ℕ) : ℂ) * zetaN N ^ (a₂ * (p.2 : ℕ)),
        ((p.2 : ℕ) : ℂ) * (zetaN N)⁻¹ ^ (a₂ * (p.2 : ℕ)),
        -2 * ((p.2 : ℕ) : ℂ)] i

def wpMonExp (N a₁ : ℕ) : WpIdx → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl m) => if a₁ = 0 then (m : ℕ) else a₁ * (m : ℕ)
  | Sum.inr (Sum.inr (p, i)) =>
      ![((p.1 : ℕ) * N + a₁) * (p.2 : ℕ), ((p.1 : ℕ) * N - a₁) * (p.2 : ℕ),
        (p.1 : ℕ) * N * (p.2 : ℕ)] i

def wpQCoeff (N a₁ a₂ : ℕ) (n : ℕ) : ℂ :=
  ∑' i : (wpMonExp N a₁ ⁻¹' {n}), wpMonCoeff N a₁ a₂ i


lemma le_mul_sub_of_lt {N a₁ : ℕ} (ha₁ : a₁ < N) (c : ℕ+) : (c : ℕ) ≤ (c : ℕ) * N - a₁ := by
  have h1 : (c : ℕ) * (a₁ + 1) ≤ (c : ℕ) * N := Nat.mul_le_mul_left _ ha₁
  have h2 : a₁ ≤ (c : ℕ) * a₁ := Nat.le_mul_of_pos_left _ c.pos
  rw [mul_add, mul_one] at h1
  omega

lemma le_wpMonExp_tail {N a₁ : ℕ} (ha₁ : a₁ < N) (p : ℕ+ × ℕ+) (i : Fin 3) :
    (p.1 : ℕ) ≤ wpMonExp N a₁ (Sum.inr (Sum.inr (p, i))) ∧
      (p.2 : ℕ) ≤ wpMonExp N a₁ (Sum.inr (Sum.inr (p, i))) := by
  have hc := le_mul_sub_of_lt ha₁ p.1
  have hm : 1 ≤ (p.2 : ℕ) := p.2.pos
  have hc1 : 1 ≤ (p.1 : ℕ) := p.1.pos
  have key : ∀ A : ℕ, (p.1 : ℕ) ≤ A → (p.1 : ℕ) ≤ A * (p.2 : ℕ) ∧ (p.2 : ℕ) ≤ A * (p.2 : ℕ) :=
    fun A hA ↦ ⟨hA.trans (Nat.le_mul_of_pos_right _ p.2.pos),
      Nat.le_mul_of_pos_left _ (lt_of_lt_of_le p.1.pos hA)⟩
  have hN : 0 < N := by omega
  fin_cases i
  · exact key _ (le_add_right (Nat.le_mul_of_pos_right _ hN))
  · exact key _ hc
  · exact key _ (Nat.le_mul_of_pos_right _ hN)

lemma finite_wpMonExp_fiber {N a₁ : ℕ} (ha₁ : a₁ < N) (n : ℕ) :
    (wpMonExp N a₁ ⁻¹' {n}).Finite := by
  classical
  let φ : Unit ⊕ Fin (n + 1) ⊕ ((Fin (n + 1) × Fin (n + 1)) × Fin 3) → WpIdx :=
    Sum.map id (Sum.map (fun k ↦ Nat.toPNat' k)
      (Prod.map (Prod.map (fun k ↦ Nat.toPNat' k) (fun k ↦ Nat.toPNat' k)) id))
  refine (Set.finite_range φ).subset ?_
  rintro (u | m | ⟨⟨c, m⟩, i⟩) hi <;>
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hi
  · exact ⟨Sum.inl u, rfl⟩
  · have hm : (m : ℕ) ≤ n := by
      simp only [wpMonExp] at hi
      split_ifs at hi with h
      · omega
      · have : 1 ≤ a₁ := Nat.pos_of_ne_zero h
        nlinarith
    refine ⟨Sum.inr (Sum.inl ⟨m, by omega⟩), ?_⟩
    simp [φ, PNat.coe_toPNat']
  · obtain ⟨hc, hm⟩ := le_wpMonExp_tail ha₁ (c, m) i
    dsimp only at hc hm
    rw [hi] at hc hm
    refine ⟨Sum.inr (Sum.inr ((⟨c, Nat.lt_succ_of_le hc⟩, ⟨m, Nat.lt_succ_of_le hm⟩), i)), ?_⟩
    simp [φ, PNat.coe_toPNat']


def wpFib (N a₁ a₂ n : ℕ) (i : WpIdx) : ℂ :=
  if wpMonExp N a₁ i = n then wpMonCoeff N a₁ a₂ i else 0

lemma wpQCoeff_eq_tsum_wpFib (N a₁ a₂ n : ℕ) :
    wpQCoeff N a₁ a₂ n = ∑' i, wpFib N a₁ a₂ n i := by
  rw [wpQCoeff, tsum_subtype]
  refine tsum_congr fun i ↦ ?_
  unfold wpFib
  split_ifs with h
  · exact Set.indicator_of_mem (by simpa using h) _
  · exact Set.indicator_of_notMem (by simpa using h) _

lemma summable_wpFib_all {N a₁ : ℕ} (ha₁ : a₁ < N) (a₂ n : ℕ) :
    Summable (wpFib N a₁ a₂ n) := by
  apply summable_of_hasFiniteSupport
  show (Function.support (wpFib N a₁ a₂ n)).Finite
  apply (finite_wpMonExp_fiber ha₁ n).subset
  intro i hi
  rw [Set.mem_preimage, Set.mem_singleton_iff]
  by_contra h'
  apply hi
  show (if wpMonExp N a₁ i = n then wpMonCoeff N a₁ a₂ i else 0) = 0
  rw [ite_eq_right h']

lemma summable_wpFib {N a₁ : ℕ} (ha₁ : a₁ < N) (a₂ n : ℕ) {ι : Type} (e : ι → WpIdx)
    (he : Function.Injective e) : Summable (wpFib N a₁ a₂ n ∘ e) :=
  (summable_wpFib_all ha₁ a₂ n).comp_injective he

lemma tsum_wpFib_split {N a₁ : ℕ} (ha₁ : a₁ < N) (a₂ n : ℕ) :
    ∑' i, wpFib N a₁ a₂ n i = wpFib N a₁ a₂ n (Sum.inl ()) +
      ((∑' m : ℕ+, wpFib N a₁ a₂ n (Sum.inr (Sum.inl m))) +
        ∑' x : (ℕ+ × ℕ+) × Fin 3, wpFib N a₁ a₂ n (Sum.inr (Sum.inr x))) := by
  set F : WpIdx → ℂ := wpFib N a₁ a₂ n with hF
  have h1 : Summable (F ∘ Sum.inl) := summable_wpFib ha₁ a₂ n Sum.inl Sum.inl_injective
  have h2 : Summable ((F ∘ Sum.inr) ∘ Sum.inl) :=
    summable_wpFib ha₁ a₂ n (fun m ↦ Sum.inr (Sum.inl m))
      (Sum.inr_injective.comp Sum.inl_injective)
  have h3 : Summable ((F ∘ Sum.inr) ∘ Sum.inr) :=
    summable_wpFib ha₁ a₂ n (fun x ↦ Sum.inr (Sum.inr x))
      (Sum.inr_injective.comp Sum.inr_injective)
  have h23 : Summable (F ∘ Sum.inr) := Summable.sum (F ∘ Sum.inr) h2 h3
  have e1 : ∑' i, F i = (∑' u, F (Sum.inl u)) + ∑' j, F (Sum.inr j) := Summable.tsum_sum h1 h23
  have e2 : ∑' j, (F ∘ Sum.inr) j = (∑' m, (F ∘ Sum.inr) (Sum.inl m)) +
      ∑' x, (F ∘ Sum.inr) (Sum.inr x) := Summable.tsum_sum h2 h3
  have e3 : ∑' u : Unit, F (Sum.inl u) = F (Sum.inl ()) := by
    rw [tsum_fintype, Fintype.sum_unique]
  rw [e1, e3]
  exact congrArg _ e2

theorem wpQCoeff_zero {N a₁ : ℕ} (ha₁ : a₁ < N) (a₂ : ℕ) :
    wpQCoeff N a₁ a₂ 0 =
      1 / 12 + if a₁ = 0 then zetaN N ^ a₂ / (1 - zetaN N ^ a₂) ^ 2 else 0 := by
  rw [wpQCoeff_eq_tsum_wpFib, tsum_wpFib_split ha₁]
  have e1 : wpFib N a₁ a₂ 0 (Sum.inl ()) =
      1 / 12 + if a₁ = 0 then zetaN N ^ a₂ / (1 - zetaN N ^ a₂) ^ 2 else 0 := by
    simp [wpFib, wpMonExp, wpMonCoeff]
  have e2 : ∀ m : ℕ+, wpFib N a₁ a₂ 0 (Sum.inr (Sum.inl m)) = 0 := by
    intro m
    have : wpMonExp N a₁ (Sum.inr (Sum.inl m)) ≠ 0 := by
      simp only [wpMonExp]
      split_ifs with h
      · exact m.ne_zero
      · exact Nat.mul_ne_zero h m.ne_zero
    simp [wpFib, this]
  have e3 : ∀ x : (ℕ+ × ℕ+) × Fin 3, wpFib N a₁ a₂ 0 (Sum.inr (Sum.inr x)) = 0 := by
    rintro ⟨p, i⟩
    have := (le_wpMonExp_tail ha₁ p i).2
    have hne : wpMonExp N a₁ (Sum.inr (Sum.inr (p, i))) ≠ 0 := by
      have := p.2.pos; omega
    simp [wpFib, hne]
  simp [e1, e2, e3]

theorem wpQCoeff_of_lt {N a₁ : ℕ} (ha₁ : a₁ < N) (a₂ : ℕ) {n : ℕ} (hn0 : 0 < n) (hn : n < N) :
    wpQCoeff N a₁ a₂ n =
      (if a₁ ≠ 0 ∧ a₁ ∣ n then ((n / a₁ : ℕ) : ℂ) * zetaN N ^ (a₂ * (n / a₁)) else 0) +
        (if (N - a₁) ∣ n then
          ((n / (N - a₁) : ℕ) : ℂ) * (zetaN N)⁻¹ ^ (a₂ * (n / (N - a₁))) else 0) := by
  rw [wpQCoeff_eq_tsum_wpFib, tsum_wpFib_split ha₁]
  have hNa : 0 < N - a₁ := Nat.sub_pos_of_lt ha₁

  have e1 : wpFib N a₁ a₂ n (Sum.inl ()) = 0 := by
    simp [wpFib, wpMonExp, hn0.ne]

  have e2 : ∑' m : ℕ+, wpFib N a₁ a₂ n (Sum.inr (Sum.inl m)) =
      if a₁ ≠ 0 ∧ a₁ ∣ n then ((n / a₁ : ℕ) : ℂ) * zetaN N ^ (a₂ * (n / a₁)) else 0 := by
    by_cases ha : a₁ = 0
    · simp [wpFib, wpMonCoeff, ha]
    · set m₁ : ℕ+ := (n / a₁).toPNat' with hm₁
      rw [tsum_eq_single m₁]
      · by_cases hd : a₁ ∣ n
        · have hq : 0 < n / a₁ := Nat.div_pos (Nat.le_of_dvd hn0 hd) (Nat.pos_of_ne_zero ha)
          have hm₁v : (m₁ : ℕ) = n / a₁ := by rw [hm₁, Nat.toPNat'_coe, ite_eq_left hq]
          have hE : wpMonExp N a₁ (Sum.inr (Sum.inl m₁)) = n := by
            simp only [wpMonExp, ha, ite_false, hm₁v, Nat.mul_div_cancel' hd]
          simp [wpFib, hE, wpMonCoeff, ha, hd, hm₁v]
        · have hE : wpMonExp N a₁ (Sum.inr (Sum.inl m₁)) ≠ n := by
            simp only [wpMonExp, ha, ite_false]
            exact fun h ↦ hd ⟨m₁, h.symm⟩
          simp [wpFib, hE, ha, hd]
      · intro m hm
        have hE : wpMonExp N a₁ (Sum.inr (Sum.inl m)) ≠ n := by
          simp only [wpMonExp, ha, ite_false]
          intro h
          apply hm
          apply PNat.coe_injective
          have : (m : ℕ) = n / a₁ := by
            rw [← h, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero ha)]
          rw [this, hm₁, Nat.toPNat'_coe, ite_eq_left]
          rw [← this]; exact m.pos
        simp [wpFib, hE]

  have e3 : ∑' x : (ℕ+ × ℕ+) × Fin 3, wpFib N a₁ a₂ n (Sum.inr (Sum.inr x)) =
      if (N - a₁) ∣ n then
        ((n / (N - a₁) : ℕ) : ℂ) * (zetaN N)⁻¹ ^ (a₂ * (n / (N - a₁))) else 0 := by
    set m₀ : ℕ+ := (n / (N - a₁)).toPNat' with hm₀
    set x₀ : (ℕ+ × ℕ+) × Fin 3 := ((1, m₀), 1) with hx₀

    have key : ∀ x : (ℕ+ × ℕ+) × Fin 3, wpMonExp N a₁ (Sum.inr (Sum.inr x)) = n →
        x = x₀ ∧ (N - a₁) ∣ n := by
      rintro ⟨⟨c, m⟩, i⟩ hE
      have hc := c.pos
      have hm := m.pos
      have hcN : N ≤ (c : ℕ) * N := Nat.le_mul_of_pos_left _ hc
      fin_cases i
      · exfalso
        simp only [wpMonExp, Fin.zero_eta, Matrix.cons_val_zero] at hE
        nlinarith
      · simp only [wpMonExp, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero] at hE
        have hc1 : (c : ℕ) = 1 := by
          by_contra hc1
          have hc2 : 2 ≤ (c : ℕ) := by omega
          have : 2 * N ≤ (c : ℕ) * N := Nat.mul_le_mul_right _ hc2
          have h3 : N + 1 ≤ (c : ℕ) * N - a₁ := by omega
          nlinarith
        rw [hc1, one_mul] at hE
        have hd : (N - a₁) ∣ n := ⟨m, hE.symm⟩
        have hmv : (m : ℕ) = n / (N - a₁) := by
          rw [← hE, Nat.mul_div_cancel_left _ hNa]
        refine ⟨?_, hd⟩
        rw [hx₀]
        congr
        · exact PNat.coe_injective hc1
        · apply PNat.coe_injective
          rw [hmv, hm₀, Nat.toPNat'_coe, ite_eq_left (hmv ▸ hm)]
      · exfalso
        simp only [wpMonExp, Fin.reduceFinMk, Matrix.cons_val] at hE
        nlinarith
    rw [tsum_eq_single x₀]
    · by_cases hd : (N - a₁) ∣ n
      · have hq : 0 < n / (N - a₁) := Nat.div_pos (Nat.le_of_dvd hn0 hd) hNa
        have hm₀v : (m₀ : ℕ) = n / (N - a₁) := by rw [hm₀, Nat.toPNat'_coe, ite_eq_left hq]
        have hE : wpMonExp N a₁ (Sum.inr (Sum.inr x₀)) = n := by
          simp only [wpMonExp, hx₀, PNat.one_coe, one_mul, Matrix.cons_val_one,
            Matrix.cons_val_zero, hm₀v, Nat.mul_div_cancel' hd]
        rw [wpFib, ite_eq_left hE, ite_eq_left hd, hx₀]
        simp only [wpMonCoeff, Matrix.cons_val_one, Matrix.cons_val_zero, hm₀v]
      · have hE : wpMonExp N a₁ (Sum.inr (Sum.inr x₀)) ≠ n := fun h ↦ hd (key x₀ h).2
        simp [wpFib, hE, hd]
    · intro x hx
      have hE : wpMonExp N a₁ (Sum.inr (Sum.inr x)) ≠ n := fun h ↦ hx (key x h).1
      simp [wpFib, hE]
  rw [e1, e2, e3, zero_add]

lemma isPrimitiveRoot_zetaN {N : ℕ} (hN : N ≠ 0) : IsPrimitiveRoot (zetaN N) N := by
  simpa [zetaN] using Complex.isPrimitiveRoot_exp N hN

theorem wpQCoeff_eq_iff_neg {N a₁ a₂ b₁ b₂ : ℕ} (ha₁ : a₁ < N) (ha₂ : a₂ < N)
    (ha0 : a₁ ≠ 0 ∨ a₂ ≠ 0) (hb₁ : b₁ < N) (hb₂ : b₂ < N) (hb0 : b₁ ≠ 0 ∨ b₂ ≠ 0)
    (h : ∀ n, wpQCoeff N a₁ a₂ n = wpQCoeff N b₁ b₂ n) :
    (b₁ = a₁ ∧ b₂ = a₂) ∨ (b₁ = (N - a₁) % N ∧ b₂ = (N - a₂) % N) := by
  have hN : N ≠ 0 := by omega
  have hζ := isPrimitiveRoot_zetaN hN
  set ζ := zetaN N with hζdef
  have hζ0 : ζ ≠ 0 := zetaN_ne_zero N

  have powinj : ∀ {x y : ℕ}, x < N → y < N → ζ ^ x = ζ ^ y → x = y :=
    fun hx hy e ↦ hζ.pow_inj hx hy e
  have powmul : ∀ {x y : ℕ}, x < N → y < N → ζ ^ x * ζ ^ y = 1 → y = (N - x) % N := by
    intro x y hx hy e
    rw [← pow_add, hζ.pow_eq_one_iff_dvd] at e
    obtain ⟨c, hc⟩ := e
    have hc2 : c < 2 := by nlinarith
    interval_cases c
    · rw [mul_zero, Nat.add_eq_zero_iff] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp
    · rw [mul_one] at hc
      have hx0 : 0 < x := by omega
      have : (N - x) % N = N - x := Nat.mod_eq_of_lt (by omega)
      rw [this]; omega
  have invpow : ∀ y : ℕ, ζ⁻¹ ^ y * ζ ^ y = 1 := fun y ↦ by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hζ0)]
  have powne1 : ∀ {x : ℕ}, 0 < x → x < N → ζ ^ x ≠ 1 := by
    intro x hx0 hx e
    rw [← pow_zero ζ] at e
    have := powinj hx (by omega) e
    omega

  have match_uu : ζ ^ a₂ = ζ ^ b₂ → b₂ = a₂ := fun e ↦ (powinj ha₂ hb₂ e).symm
  have match_uv : ζ ^ a₂ = ζ⁻¹ ^ b₂ → b₂ = (N - a₂) % N := fun e ↦
    powmul ha₂ hb₂ (by rw [e]; exact invpow b₂)
  have match_vu : ζ⁻¹ ^ a₂ = ζ ^ b₂ → b₂ = (N - a₂) % N := fun e ↦
    powmul ha₂ hb₂ (by rw [mul_comm, ← e]; exact invpow a₂)
  have match_vv : ζ⁻¹ ^ a₂ = ζ⁻¹ ^ b₂ → b₂ = a₂ := fun e ↦ by
    have : ζ ^ a₂ = ζ ^ b₂ := by
      rw [inv_pow, inv_pow, inv_inj] at e; exact e
    exact (powinj ha₂ hb₂ this).symm

  have h0 := h 0
  rw [wpQCoeff_zero ha₁, wpQCoeff_zero hb₁, add_right_inj, ← hζdef] at h0
  have Kne : ∀ {x : ℕ}, 0 < x → x < N → ζ ^ x / (1 - ζ ^ x) ^ 2 ≠ 0 := fun hx0 hx ↦
    div_ne_zero (pow_ne_zero _ hζ0) (pow_ne_zero _ (sub_ne_zero.mpr (powne1 hx0 hx).symm))
  by_cases hA : a₁ = 0
  ·
    have ha₂0 : 0 < a₂ := Nat.pos_of_ne_zero (ha0.resolve_left (not_not.mpr hA))
    have hB : b₁ = 0 := by
      by_contra hB
      rw [ite_eq_left hA, ite_eq_right hB] at h0
      exact Kne ha₂0 ha₂ h0
    have hb₂0 : 0 < b₂ := Nat.pos_of_ne_zero (hb0.resolve_left (not_not.mpr hB))
    rw [ite_eq_left hA, ite_eq_left hB] at h0
    subst hA; subst hB
    set t := ζ ^ a₂ with ht
    set u := ζ ^ b₂ with hu
    have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (powne1 ha₂0 ha₂).symm
    have hu1 : 1 - u ≠ 0 := sub_ne_zero.mpr (powne1 hb₂0 hb₂).symm
    rw [div_eq_div_iff (pow_ne_zero 2 ht1) (pow_ne_zero 2 hu1)] at h0
    have key : (t - u) * (1 - t * u) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp key with e | e
    · left; exact ⟨rfl, match_uu (sub_eq_zero.mp e)⟩
    · right
      refine ⟨by simp, powmul ha₂ hb₂ ?_⟩
      rw [← ht, ← hu]; linear_combination -e
  · have hB : b₁ ≠ 0 := by
      intro hB
      have hb₂0 : 0 < b₂ := Nat.pos_of_ne_zero (hb0.resolve_left (not_not.mpr hB))
      rw [ite_eq_right hA, ite_eq_left hB] at h0
      exact Kne hb₂0 hb₂ h0.symm
    have hmodA : (N - a₁) % N = N - a₁ := Nat.mod_eq_of_lt (by omega)
    rw [hmodA]

    set ka := min a₁ (N - a₁) with hka
    set kb := min b₁ (N - b₁) with hkb
    have hka0 : 0 < ka := lt_min (Nat.pos_of_ne_zero hA) (Nat.sub_pos_of_lt ha₁)
    have hkb0 : 0 < kb := lt_min (Nat.pos_of_ne_zero hB) (Nat.sub_pos_of_lt hb₁)
    have hkaN : ka < N := lt_of_le_of_lt (min_le_left _ _) ha₁
    have hkbN : kb < N := lt_of_le_of_lt (min_le_left _ _) hb₁

    have eval : ∀ {x₁ : ℕ} (x₂ : ℕ), x₁ < N → x₁ ≠ 0 → ∀ {n : ℕ}, 0 < n → n ≤ min x₁ (N - x₁) →
        wpQCoeff N x₁ x₂ n =
          (if x₁ = n then ζ ^ x₂ else 0) + (if N - x₁ = n then ζ⁻¹ ^ x₂ else 0) := by
      intro x₁ x₂ hx₁ hx0 n hn0 hn
      have hnN : n < N := lt_of_le_of_lt (le_trans hn (min_le_left _ _)) hx₁
      rw [wpQCoeff_of_lt hx₁ x₂ hn0 hnN, ← hζdef]
      have hn1 : n ≤ x₁ := le_trans hn (min_le_left _ _)
      have hn2 : n ≤ N - x₁ := le_trans hn (min_le_right _ _)
      congr 1
      · by_cases e : x₁ = n
        · subst e
          simp [hx0, Nat.div_self hn0]
        · have : ¬ (x₁ ∣ n) := fun hd ↦ e (le_antisymm (Nat.le_of_dvd hn0 hd) hn1)
          simp [e, this]
      · by_cases e : N - x₁ = n
        · rw [ite_eq_left e, ite_eq_left (e ▸ dvd_refl _), e, Nat.div_self hn0]
          simp
        · have : ¬ (N - x₁ ∣ n) := fun hd ↦ e (le_antisymm (Nat.le_of_dvd hn0 hd) hn2)
          rw [ite_eq_right e, ite_eq_right this]

    have hkk : ka = kb := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      ·
        have hb := eval b₂ hb₁ hB hka0 hlt.le
        rw [ite_eq_right (by omega : ¬ b₁ = ka), ite_eq_right (by omega : ¬ N - b₁ = ka), add_zero] at hb
        have ha := eval a₂ ha₁ hA hka0 le_rfl
        rw [h ka, hb] at ha

        have : a₁ = ka ∨ N - a₁ = ka := by omega
        rcases this with e | e
        · by_cases e' : N - a₁ = ka
          · omega
          · rw [ite_eq_left e, ite_eq_right e', add_zero] at ha
            exact pow_ne_zero _ hζ0 ha.symm
        · by_cases e' : a₁ = ka
          · omega
          · rw [ite_eq_right e', ite_eq_left e, zero_add] at ha
            exact pow_ne_zero _ (inv_ne_zero hζ0) ha.symm
      · have ha := eval a₂ ha₁ hA hkb0 hlt.le
        rw [ite_eq_right (by omega : ¬ a₁ = kb), ite_eq_right (by omega : ¬ N - a₁ = kb), add_zero] at ha
        have hb := eval b₂ hb₁ hB hkb0 le_rfl
        rw [← h kb, ha] at hb
        have : b₁ = kb ∨ N - b₁ = kb := by omega
        rcases this with e | e
        · by_cases e' : N - b₁ = kb
          · omega
          · rw [ite_eq_left e, ite_eq_right e', add_zero] at hb
            exact pow_ne_zero _ hζ0 hb.symm
        · by_cases e' : b₁ = kb
          · omega
          · rw [ite_eq_right e', ite_eq_left e, zero_add] at hb
            exact pow_ne_zero _ (inv_ne_zero hζ0) hb.symm

    have ha := eval a₂ ha₁ hA hka0 le_rfl
    have hb := eval b₂ hb₁ hB hkb0 le_rfl
    rw [← hkk, ← h ka, ha] at hb

    have haon : a₁ = ka ∨ N - a₁ = ka := by omega
    have hbon : b₁ = ka ∨ N - b₁ = ka := by omega
    by_cases hmid : a₁ = ka ∧ N - a₁ = ka
    ·
      obtain ⟨e1, e2⟩ := hmid
      have hb12 : b₁ = ka ∧ N - b₁ = ka := by omega
      rw [ite_eq_left e1, ite_eq_left e2, ite_eq_left hb12.1, ite_eq_left hb12.2] at hb

      set u := ζ ^ a₂ with hu
      set u' := ζ ^ b₂ with hu'
      have hu0 : u ≠ 0 := pow_ne_zero _ hζ0
      have hu'0 : u' ≠ 0 := pow_ne_zero _ hζ0
      rw [inv_pow, inv_pow] at hb
      have e3 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
      have e4 : u' * u'⁻¹ = 1 := mul_inv_cancel₀ hu'0
      have key : (u - u') * (u * u' - 1) = 0 := by
        linear_combination (u * u') * hb + u * e4 - u' * e3
      rcases mul_eq_zero.mp key with e | e
      · left; exact ⟨by omega, match_uu (sub_eq_zero.mp e)⟩
      · right; exact ⟨by omega, powmul ha₂ hb₂ (by rw [← hu, ← hu']; linear_combination e)⟩
    · rcases haon with e1 | e2
      · have e2 : ¬ N - a₁ = ka := fun e2 ↦ hmid ⟨e1, e2⟩
        rw [ite_eq_left e1, ite_eq_right e2, add_zero] at hb
        rcases hbon with f1 | f2
        · have f2 : ¬ N - b₁ = ka := by omega
          rw [ite_eq_left f1, ite_eq_right f2, add_zero] at hb
          left; exact ⟨by omega, match_uu hb⟩
        · have f1 : ¬ b₁ = ka := by omega
          rw [ite_eq_right f1, ite_eq_left f2, zero_add] at hb
          right; exact ⟨by omega, match_uv hb⟩
      · have e1 : ¬ a₁ = ka := fun e1 ↦ hmid ⟨e1, e2⟩
        rw [ite_eq_right e1, ite_eq_left e2, zero_add] at hb
        rcases hbon with f1 | f2
        · have f2 : ¬ N - b₁ = ka := by omega
          rw [ite_eq_left f1, ite_eq_right f2, add_zero] at hb
          right; exact ⟨by omega, match_vu hb⟩
        · have f1 : ¬ b₁ = ka := by omega
          rw [ite_eq_right f1, ite_eq_left f2, zero_add] at hb
          left; exact ⟨by omega, match_vv hb⟩


end IntervalsTuran.OriginalProof.Section2.WeierstrassTorsionCoefficients
