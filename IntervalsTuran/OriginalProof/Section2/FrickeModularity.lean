/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu

The transformation proofs are selected from TianyiPeng/fermats-last-theorem,
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a, originally copyright
Anthropic, PBC. The complete source, selected declarations, exact adaptation
and local kernel evidence are retained in external-audit/adapter-v0.14/fricke-modularity/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LevelNFunctionRing
public import IntervalsTuran.OriginalProof.Section2.FrickeIndexAction
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Actual Fricke modular transformation and sign invariance

The function is the literal LevelNFunctionRing.fricke built from the same
ofTau period pair and normalized Weierstrass function. Lattice homogeneity,
SL₂ basis change and independence of integer torsion lifts prove its actual
transformation, principal-congruence invariance and sign invariance.
This module does not assume these transformations or prove holomorphy,
Fricke separation, a fixed-field identification or the geometric dimension bound.
-/

@[expose] public section
set_option autoImplicit false

noncomputable section
open Complex Real PeriodPair Matrix
open UpperHalfPlane hiding I
open Matrix.SpecialLinearGroup
open scoped UpperHalfPlane MatrixGroups

namespace IntervalsTuran.OriginalProof.Section2.FrickeModularity
open LevelNFunctionRing FrickeIndexAction

def smulPeriodPair (a : ℂ) (ha : a ≠ 0) (L : PeriodPair) : PeriodPair where
  ω₁ := a * L.ω₁
  ω₂ := a * L.ω₂
  indep := LinearIndependent.pair_iff.mpr fun s t hst => by
    refine LinearIndependent.pair_iff.mp L.indep s t ?_
    have h0 : a * (s • L.ω₁ + t • L.ω₂) = 0 := by
      rw [mul_add, mul_smul_comm, mul_smul_comm]; exact hst
    exact (mul_eq_zero.mp h0).resolve_left ha

@[scoped simp] lemma smulPeriodPair_ω₁ (a : ℂ) (ha : a ≠ 0) (L : PeriodPair) :
    (smulPeriodPair a ha L).ω₁ = a * L.ω₁ := rfl

@[scoped simp] lemma smulPeriodPair_ω₂ (a : ℂ) (ha : a ≠ 0) (L : PeriodPair) :
    (smulPeriodPair a ha L).ω₂ = a * L.ω₂ := rfl

lemma mem_smulPeriodPair_lattice {a : ℂ} (ha : a ≠ 0) (L : PeriodPair) {x : ℂ} :
    x ∈ (smulPeriodPair a ha L).lattice ↔ ∃ y ∈ L.lattice, x = a * y := by
  simp only [mem_lattice, smulPeriodPair_ω₁, smulPeriodPair_ω₂]
  constructor
  · rintro ⟨m, n, h⟩
    exact ⟨(m : ℂ) * L.ω₁ + (n : ℂ) * L.ω₂, ⟨m, n, rfl⟩, by rw [← h]; ring⟩
  · rintro ⟨y, ⟨m, n, h⟩, rfl⟩
    exact ⟨m, n, by rw [← h]; ring⟩

def smulLatticeEquiv (a : ℂ) (ha : a ≠ 0) (L : PeriodPair) :
    L.lattice ≃ (smulPeriodPair a ha L).lattice where
  toFun l := ⟨a * l, (mem_smulPeriodPair_lattice ha L).mpr ⟨l, l.2, rfl⟩⟩
  invFun l := ⟨a⁻¹ * l, by
    obtain ⟨y, hy, hxy⟩ := (mem_smulPeriodPair_lattice ha L).mp l.2
    rw [hxy, inv_mul_cancel_left₀ ha]; exact hy⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ ha _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ ha _)

@[scoped simp] lemma smulLatticeEquiv_coe (a : ℂ) (ha : a ≠ 0) (L : PeriodPair) (l : L.lattice) :
    ((smulLatticeEquiv a ha L) l : ℂ) = a * l := rfl

theorem weierstrassP_smulPeriodPair (a : ℂ) (ha : a ≠ 0) (L : PeriodPair) (z : ℂ) :
    weierstrassP (smulPeriodPair a ha L) (a * z) = a⁻¹ ^ 2 * weierstrassP L z := by
  have key : ∀ u : ℂ, 1 / (a * u) ^ 2 = a⁻¹ ^ 2 * (1 / u ^ 2) := fun u => by
    simp [one_div, mul_pow, inv_pow, mul_comm]
  simp only [weierstrassP]
  rw [← (smulLatticeEquiv a ha L).tsum_eq, ← tsum_mul_left]
  congr with l
  simp only [smulLatticeEquiv_coe]
  rw [show a * z - a * (l : ℂ) = a * (z - l) by ring, key, key, mul_sub]

def latticeEquivOfEq {L L' : PeriodPair} (h : L.lattice = L'.lattice) :
    L.lattice ≃ L'.lattice where
  toFun l := ⟨l.1, h.le l.2⟩
  invFun l := ⟨l.1, h.ge l.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[scoped simp] lemma latticeEquivOfEq_coe {L L' : PeriodPair} (h : L.lattice = L'.lattice)
    (l : L.lattice) : ((latticeEquivOfEq h l : L'.lattice) : ℂ) = (l : ℂ) := rfl

theorem weierstrassP_of_lattice_eq {L L' : PeriodPair} (h : L.lattice = L'.lattice) (z : ℂ) :
    weierstrassP L z = weierstrassP L' z := by
  simp only [weierstrassP]
  rw [← (latticeEquivOfEq h).tsum_eq]
  rfl

theorem span_SL2_basis_change {a b c d : ℤ} (hdet : a * d - b * c = 1) (ω₁ ω₂ : ℂ) :
    (Submodule.span ℤ {(a : ℂ) * ω₁ + (b : ℂ) * ω₂, (c : ℂ) * ω₁ + (d : ℂ) * ω₂} : Submodule ℤ ℂ)
      = Submodule.span ℤ {ω₁, ω₂} := by
  have hdetC : (a : ℂ) * d - b * c = 1 := by exact_mod_cast hdet
  refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
  · rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨Submodule.mem_span_pair.mpr ⟨a, b, by simp [zsmul_eq_mul]⟩,
           Submodule.mem_span_pair.mpr ⟨c, d, by simp [zsmul_eq_mul]⟩⟩
  · rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    refine ⟨Submodule.mem_span_pair.mpr ⟨d, -b, ?_⟩,
            Submodule.mem_span_pair.mpr ⟨-c, a, ?_⟩⟩
    · simp only [zsmul_eq_mul, Int.cast_neg]; linear_combination ω₁ * hdetC
    · simp only [zsmul_eq_mul, Int.cast_neg]; linear_combination ω₂ * hdetC

def denomZ (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := (γ 1 0 : ℤ) * τ + (γ 1 1 : ℤ)

def numZ (γ : SL(2, ℤ)) (τ : ℂ) : ℂ := (γ 0 0 : ℤ) * τ + (γ 0 1 : ℤ)

lemma denomZ_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) : denomZ γ (τ : ℂ) ≠ 0 := by
  intro h
  have him : ((γ 1 0 : ℤ) : ℝ) * (τ : ℂ).im = 0 := by
    have := congrArg Complex.im h
    simp only [denomZ, Complex.add_im, Complex.mul_im, Complex.intCast_im, zero_mul,
      Complex.intCast_re, add_zero, Complex.zero_im] at this
    linarith
  have hc0 : (γ 1 0 : ℤ) = 0 := by
    rcases mul_eq_zero.mp him with h | h
    · exact_mod_cast h
    · exact absurd h (UpperHalfPlane.coe_im τ ▸ τ.im_ne_zero)
  have hd0 : (γ 1 1 : ℤ) = 0 := by
    have := h
    rw [denomZ, hc0] at this
    simpa using this
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  rw [hc0, hd0] at hdet
  simp at hdet

lemma coe_SL2Z_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = numZ γ (τ : ℂ) / denomZ γ (τ : ℂ) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, numZ, denomZ]
  have hcast : ∀ i j : Fin 2, ((algebraMap ℤ ℝ (γ i j) : ℝ) : ℂ) = ((γ i j : ℤ) : ℂ) := by
    intro i j; simp [eq_intCast]
  rw [hcast, hcast, hcast, hcast]

theorem mem_lattice_smul_SL2 (γ : SL(2, ℤ)) (τ : ℍ) (x : ℂ) :
    x ∈ (ofTau (γ • τ)).lattice
      ↔ denomZ γ τ * x ∈ (ofTau τ).lattice := by
  have hd : denomZ γ (τ : ℂ) ≠ 0 := denomZ_ne_zero γ τ
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.2; rwa [Matrix.det_fin_two] at this
  have hspan := span_SL2_basis_change hdet (τ : ℂ) (1 : ℂ)
  simp only [mul_one] at hspan
  have hlatτ : (ofTau τ).lattice = Submodule.span ℤ {(τ : ℂ), 1} := rfl
  constructor
  · intro hx
    obtain ⟨m, n, hmn⟩ := PeriodPair.mem_lattice.mp hx
    simp only [ofTau_ω₁, ofTau_ω₂, mul_one, coe_SL2Z_smul] at hmn
    rw [hlatτ, ← hspan]
    refine Submodule.mem_span_pair.mpr ⟨m, n, ?_⟩
    have hdx : denomZ γ τ * x = (m : ℂ) * numZ γ τ + (n : ℂ) * denomZ γ τ := by
      rw [← hmn]; field_simp
    simp only [zsmul_eq_mul]
    rw [hdx, numZ, denomZ]
  · intro hx
    rw [hlatτ, ← hspan] at hx
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp hx
    simp only [zsmul_eq_mul] at hpq
    refine PeriodPair.mem_lattice.mpr ⟨p, q, ?_⟩
    simp only [ofTau_ω₁, ofTau_ω₂, mul_one, coe_SL2Z_smul]
    have key : (p : ℂ) * numZ γ τ + (q : ℂ) * denomZ γ τ = denomZ γ τ * x := by
      rw [← hpq, numZ, denomZ]
    field_simp
    linear_combination key

theorem ofTau_smul_lattice_eq (γ : SL(2, ℤ)) (τ : ℍ) :
    (ofTau (γ • τ)).lattice
      = (smulPeriodPair (denomZ γ τ)⁻¹ (inv_ne_zero (denomZ_ne_zero γ τ))
          (ofTau τ)).lattice := by
  have hd : denomZ γ (τ : ℂ) ≠ 0 := denomZ_ne_zero γ τ
  ext x
  rw [mem_lattice_smul_SL2, mem_smulPeriodPair_lattice]
  constructor
  · intro hx
    exact ⟨denomZ γ τ * x, hx, by field_simp⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [mul_inv_cancel_left₀ hd]

def frickeTorsionPt (N : ℕ) (a : Fin 2 → ZMod N) (τ : ℍ) : ℂ :=
  (((a 0).val : ℂ) * (τ : ℂ) + ((a 1).val : ℂ)) / (N : ℂ)

lemma weierstrassP_torsionPt_lift_irrel {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) (τ : ℍ)
    (b₁ b₂ : ℤ) (h₁ : (b₁ : ZMod N) = a 0) (h₂ : (b₂ : ZMod N) = a 1) :
    weierstrassP (ofTau τ) (((b₁ : ℂ) * τ + (b₂ : ℂ)) / (N : ℂ))
      = weierstrassP (ofTau τ) (frickeTorsionPt N a τ) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have cast_val : ∀ i : Fin 2, ((a i).val : ZMod N) = a i := fun i ↦ by
    rw [ZMod.natCast_val, ZMod.cast_id]
  have hdvd₁ : (N : ℤ) ∣ b₁ - ((a 0).val : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [h₁, cast_val, sub_self])
  have hdvd₂ : (N : ℤ) ∣ b₂ - ((a 1).val : ℤ) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by push_cast; rw [h₂, cast_val, sub_self])
  obtain ⟨k₁, hk₁⟩ := hdvd₁
  obtain ⟨k₂, hk₂⟩ := hdvd₂
  have hmem : ((k₁ : ℂ) * (τ : ℂ) + (k₂ : ℂ)) ∈ (ofTau τ).lattice :=
    PeriodPair.mem_lattice.mpr ⟨k₁, k₂, by
      simp only [ofTau_ω₁, ofTau_ω₂, mul_one]⟩
  have e₁ : (b₁ : ℂ) = ((a 0).val : ℂ) + (N : ℂ) * (k₁ : ℂ) := by
    have hc : (b₁ : ℂ) - ((a 0).val : ℂ) = (N : ℂ) * (k₁ : ℂ) := by exact_mod_cast hk₁
    linear_combination hc
  have e₂ : (b₂ : ℂ) = ((a 1).val : ℂ) + (N : ℂ) * (k₂ : ℂ) := by
    have hc : (b₂ : ℂ) - ((a 1).val : ℂ) = (N : ℂ) * (k₂ : ℂ) := by exact_mod_cast hk₂
    linear_combination hc
  have step : ((b₁ : ℂ) * τ + (b₂ : ℂ)) / (N : ℂ)
      = frickeTorsionPt N a τ + ((k₁ : ℂ) * τ + (k₂ : ℂ)) := by
    unfold frickeTorsionPt; rw [e₁, e₂]; field_simp; ring
  rw [step, (ofTau τ).weierstrassP_add_coe _ ⟨_, hmem⟩]

theorem weierstrassP_frickeTorsionPt_slash {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N)
    (γ : SL(2, ℤ)) (τ : ℍ) :
    weierstrassP (ofTau (γ • τ)) (frickeTorsionPt N a (γ • τ))
      = (denomZ γ τ) ^ 2 *
          weierstrassP (ofTau τ) (frickeTorsionPt N (vecMulSL N a γ) τ) := by
  have hd := denomZ_ne_zero γ τ
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hlat := ofTau_smul_lattice_eq γ τ
  rw [weierstrassP_of_lattice_eq hlat,
      show frickeTorsionPt N a (γ • τ)
        = (denomZ γ τ)⁻¹ * (denomZ γ τ * frickeTorsionPt N a (γ • τ)) by
          rw [inv_mul_cancel_left₀ hd],
      weierstrassP_smulPeriodPair, inv_inv]
  congr 1
  have hpt : denomZ γ τ * frickeTorsionPt N a (γ • τ)
      = ((((a 0).val : ℤ) * γ 0 0 + ((a 1).val : ℤ) * γ 1 0 : ℤ) * (τ : ℂ)
          + (((a 0).val : ℤ) * γ 0 1 + ((a 1).val : ℤ) * γ 1 1 : ℤ)) / (N : ℂ) := by
    have e : denomZ γ τ * frickeTorsionPt N a (γ • τ)
        = (((a 0).val : ℂ) * numZ γ τ + ((a 1).val : ℂ) * denomZ γ τ) / (N : ℂ) := by
      unfold frickeTorsionPt; rw [coe_SL2Z_smul]; field_simp
    rw [e, numZ, denomZ]; push_cast; ring
  rw [hpt]
  refine weierstrassP_torsionPt_lift_irrel (vecMulSL N a γ) τ _ _ ?_ ?_
  · rw [vecMulSL_apply]; push_cast; simp only [ZMod.natCast_val, ZMod.cast_id]
  · rw [vecMulSL_apply]; push_cast; simp only [ZMod.natCast_val, ZMod.cast_id]

lemma weierstrassP_frickeTorsionPt_neg {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) (τ : ℍ) :
    weierstrassP (ofTau τ) (frickeTorsionPt N (-a) τ)
      = weierstrassP (ofTau τ) (frickeTorsionPt N a τ) := by
  have h := weierstrassP_torsionPt_lift_irrel (N := N) (-a) τ
      (-((a 0).val : ℤ)) (-((a 1).val : ℤ))
      (by push_cast; simp [ZMod.natCast_val, ZMod.cast_id])
      (by push_cast; simp [ZMod.natCast_val, ZMod.cast_id])
  rw [← h, ← (ofTau τ).weierstrassP_neg]
  congr 1
  unfold frickeTorsionPt
  push_cast
  ring

lemma denom_mapGL_eq_denomZ (γ : SL(2, ℤ)) (τ : ℍ) :
    denom (mapGL ℝ γ) τ = denomZ γ τ := by
  simp [denom, denomZ]

lemma wp_eq (N : ℕ) (a : Fin 2 → ZMod N) (τ : ℍ) :
    wp N a τ = ((2 * π * I) ^ 2)⁻¹ *
      PeriodPair.weierstrassP (ofTau τ) (frickeTorsionPt N a τ) := by
  rfl

theorem wp_slash {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    wp N a (γ • τ) = denomZ γ τ ^ 2 * wp N (vecMulSL N a γ) τ := by
  rw [wp_eq, wp_eq, weierstrassP_frickeTorsionPt_slash]
  ring

theorem fricke_slash {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) (γ : SL(2, ℤ)) (τ : ℍ) :
    fricke N a (γ • τ) = fricke N (vecMulSL N a γ) τ := by
  have hγ : (mapGL ℝ γ : GL (Fin 2) ℝ) ∈ 𝒮ℒ := ⟨γ, rfl⟩
  have h4 := SlashInvariantForm.slash_action_eqn'' ModularForm.E₄ hγ τ
  have h6 := SlashInvariantForm.slash_action_eqn'' ModularForm.E₆ hγ τ
  have hΔ := SlashInvariantForm.slash_action_eqn'' CuspForm.discriminant hγ τ
  rw [CuspForm.coe_discriminant] at hΔ
  rw [show (mapGL ℝ γ) • τ = γ • τ from rfl, denom_mapGL_eq_denomZ] at h4 h6 hΔ
  have hd : denomZ γ τ ≠ 0 := denomZ_ne_zero γ τ
  have hΔ0 : ModularForm.discriminant τ ≠ 0 := ModularForm.discriminant_ne_zero τ
  unfold fricke
  rw [h4, h6, hΔ, wp_slash, zpow_ofNat, zpow_ofNat, zpow_ofNat]
  field_simp

theorem fricke_invariant_Gamma {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N) (τ : ℍ) : fricke N a (γ • τ) = fricke N a τ := by
  rw [fricke_slash, vecMulSL_of_mem_Gamma a hγ]

theorem wp_neg {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) (τ : ℍ) :
    wp N (-a) τ = wp N a τ := by
  rw [wp_eq, wp_eq, weierstrassP_frickeTorsionPt_neg]

theorem fricke_neg {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) (τ : ℍ) :
    fricke N (-a) τ = fricke N a τ := by
  unfold fricke
  rw [wp_neg]

theorem fricke_neg_fun {N : ℕ} [NeZero N] (a : Fin 2 → ZMod N) :
    fricke N (-a) = fricke N a :=
  funext (fricke_neg a)

end IntervalsTuran.OriginalProof.Section2.FrickeModularity
