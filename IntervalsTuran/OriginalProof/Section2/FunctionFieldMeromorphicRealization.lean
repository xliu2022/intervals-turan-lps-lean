/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete sources, statements and exact adaptations are retained in
external-audit/adapter-v0.16/function-field-meromorphic-realization/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LevelNFunctionField
public import Mathlib.Analysis.Meromorphic.Order

/-!
# Meromorphic realization and finite-point orders on the actual Fricke field

Every element of the canonical fraction field has a numerator and nonzero
holomorphic denominator. Its meromorphic realization is independent of these
representatives on the codiscrete filter of the upper half plane. At every
upper-half-plane point, meromorphic order gives an additive order map that is
trivial on nonzero complex constants and is infinite exactly at zero.

The same actual `jField` minus its value at the point has positive finite
order. No differential, place, stabilizer, or ramification theorem is assumed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldMeromorphicRealization

open UpperHalfPlane Filter Topology Function
open LevelNFunctionRing LevelNFunctionField
open scoped Manifold LevelNFunctionField

variable (N : ℕ) [NeZero N]

theorem mul_ne_zero_of_mem {a b : ℍ → ℂ} (ha : a ∈ ring N) (hb : b ∈ ring N)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) : a * b ≠ 0 := fun h =>
  (HolomorphicModularFunctions.HolFn.eq_zero_or_eq_zero_of_mul_eq_zero
    (ring_le_HolFn N ha) (ring_le_HolFn N hb) h).elim ha0 hb0

def 𝕌 : Set ℂ := {z : ℂ | 0 < z.im}

theorem isOpen_𝕌 : IsOpen 𝕌 := isOpen_upperHalfPlaneSet

theorem isPreconnected_𝕌 : IsPreconnected 𝕌 := (convex_halfSpace_im_gt 0).isPreconnected

theorem I_mem_𝕌 : ((UpperHalfPlane.I : ℍ) : ℂ) ∈ 𝕌 := UpperHalfPlane.I.im_pos

theorem coe_mem_𝕌 (τ : ℍ) : (τ : ℂ) ∈ 𝕌 := τ.im_pos

def up (F : ℍ → ℂ) : ℂ → ℂ := F ∘ ofComplex

theorem up_apply_coe (F : ℍ → ℂ) (τ : ℍ) : up F τ = F τ := by
  simp [up, ofComplex_apply]

theorem up_apply_of_mem (F : ℍ → ℂ) {z : ℂ} (hz : z ∈ 𝕌) : up F z = F ⟨z, hz⟩ := by
  simp [up, ofComplex_apply_of_im_pos hz]

@[scoped simp] theorem up_mul (F G : ℍ → ℂ) : up (F * G) = up F * up G := rfl
@[scoped simp] theorem up_add (F G : ℍ → ℂ) : up (F + G) = up F + up G := rfl
@[scoped simp] theorem up_zero : up (0 : ℍ → ℂ) = 0 := rfl
@[scoped simp] theorem up_one : up (1 : ℍ → ℂ) = 1 := rfl

theorem up_eq_zero_iff (F : ℍ → ℂ) : (∀ z ∈ 𝕌, up F z = 0) ↔ F = 0 := by
  constructor
  · intro h
    funext τ
    simpa [up_apply_coe] using h τ (coe_mem_𝕌 τ)
  · rintro rfl z _
    rfl

theorem analyticOnNhd_up {F : ℍ → ℂ} (hF : F ∈ ring N) : AnalyticOnNhd ℂ (up F) 𝕌 := by
  intro z hz
  have hd : DifferentiableOn ℂ (up F) 𝕌 :=
    UpperHalfPlane.mdifferentiable_iff.mp (ring_mdifferentiable N ⟨F, hF⟩)
  exact hd.analyticAt (isOpen_𝕌.mem_nhds hz)

theorem analyticAt_up {F : ℍ → ℂ} (hF : F ∈ ring N) {z : ℂ} (hz : z ∈ 𝕌) :
    AnalyticAt ℂ (up F) z :=
  analyticOnNhd_up N hF z hz

theorem differentiableAt_up {F : ℍ → ℂ} (hF : F ∈ ring N) {z : ℂ} (hz : z ∈ 𝕌) :
    DifferentiableAt ℂ (up F) z :=
  (analyticAt_up N hF hz).differentiableAt

def 𝓕 : Filter ℂ := Filter.codiscreteWithin 𝕌

theorem mem_𝓕_iff {s : Set ℂ} : s ∈ 𝓕 ↔ ∀ x ∈ 𝕌, s ∈ 𝓝[≠] x := by
  rw [𝓕, mem_codiscreteWithin_iff_forall_mem_nhdsNE]
  refine forall₂_congr fun x hx => ⟨fun h => ?_, fun h => mem_of_superset h Set.subset_union_left⟩
  have hU : 𝕌 ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (isOpen_𝕌.mem_nhds hx)
  filter_upwards [h, hU] with y hy hyU
  exact hy.resolve_right (fun h' => h' hyU)

theorem 𝕌_mem_𝓕 : 𝕌 ∈ 𝓕 := Filter.self_mem_codiscreteWithin 𝕌

theorem eventuallyEq_𝓕_iff {f g : ℂ → ℂ} : f =ᶠ[𝓕] g ↔ ∀ x ∈ 𝕌, f =ᶠ[𝓝[≠] x] g :=
  mem_𝓕_iff

theorem eventually_nhdsNE_of_𝓕 {p : ℂ → Prop} (h : ∀ᶠ z in 𝓕, p z) {x : ℂ} (hx : x ∈ 𝕌) :
    ∀ᶠ z in 𝓝[≠] x, p z :=
  mem_𝓕_iff.mp h x hx

scoped instance 𝓕_neBot : NeBot 𝓕 := by
  refine ⟨fun h => ?_⟩
  have hmem : (∅ : Set ℂ) ∈ 𝓕 := by rw [h]; exact Filter.mem_bot
  have := mem_𝓕_iff.mp hmem _ I_mem_𝕌
  exact (NormedField.nhdsNE_neBot ((UpperHalfPlane.I : ℍ) : ℂ)).ne (empty_mem_iff_bot.mp this)

theorem eventually_ne_zero {F : ℍ → ℂ} (hF : F ∈ ring N) (hF0 : F ≠ 0) :
    ∀ᶠ z in 𝓕, up F z ≠ 0 := by
  rcases (analyticOnNhd_up N hF).eqOn_zero_or_eventually_ne_zero_of_preconnected
    isPreconnected_𝕌 with h | h
  · exact absurd ((up_eq_zero_iff F).mp fun z hz => h hz) hF0
  · exact h

theorem eqOn_of_eventuallyEq_𝓕 {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f 𝕌) (hg : AnalyticOnNhd ℂ g 𝕌)
    (h : f =ᶠ[𝓕] g) : Set.EqOn f g 𝕌 :=
  hf.eqOn_of_preconnected_of_frequently_eq hg isPreconnected_𝕌 I_mem_𝕌
    ((eventuallyEq_𝓕_iff.mp h _ I_mem_𝕌).frequently)

theorem algebraMap_ne_zero {b : ring N} (hb : (b : ℍ → ℂ) ≠ 0) : algebraMap (ring N) (FunctionField N) b ≠ 0 :=
  fun h => hb (by
    have : b = 0 := ring_algebraMap_injective N (by rw [h, map_zero])
    simp [this])

theorem exists_rep (k : (FunctionField N)) :
    ∃ ab : ring N × ring N, (ab.2 : ℍ → ℂ) ≠ 0 ∧
      algebraMap (ring N) (FunctionField N) ab.1 / algebraMap (ring N) (FunctionField N) ab.2 = k := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (A := ring N) k
  refine ⟨(a, b), ?_, h⟩
  intro hb0
  have : b = 0 := Subtype.ext hb0
  rw [this] at hb
  exact zero_notMem_nonZeroDivisors hb

def num (k : (FunctionField N)) : ring N := (exists_rep N k).choose.1

def den (k : (FunctionField N)) : ring N := (exists_rep N k).choose.2

theorem den_ne_zero (k : (FunctionField N)) : ((den N k : ring N) : ℍ → ℂ) ≠ 0 :=
  (exists_rep N k).choose_spec.1

theorem num_div_den (k : (FunctionField N)) :
    algebraMap (ring N) (FunctionField N) (num N k) / algebraMap (ring N) (FunctionField N) (den N k) = k :=
  (exists_rep N k).choose_spec.2

def real (k : (FunctionField N)) : ℂ → ℂ := fun z => up (num N k : ℍ → ℂ) z / up (den N k : ℍ → ℂ) z

theorem cross_mul_eq {a b a' b' : ring N} (hb : (b : ℍ → ℂ) ≠ 0) (hb' : (b' : ℍ → ℂ) ≠ 0)
    (h : algebraMap (ring N) (FunctionField N) a / algebraMap (ring N) (FunctionField N) b =
      algebraMap (ring N) (FunctionField N) a' / algebraMap (ring N) (FunctionField N) b') :
    (a : ℍ → ℂ) * (b' : ℍ → ℂ) = (a' : ℍ → ℂ) * (b : ℍ → ℂ) := by
  rw [div_eq_div_iff (algebraMap_ne_zero N hb) (algebraMap_ne_zero N hb'), ← map_mul,
    ← map_mul] at h
  have := ring_algebraMap_injective N h
  simpa using congrArg Subtype.val this

theorem real_eventuallyEq {k : (FunctionField N)} {a b : ring N} (hb : (b : ℍ → ℂ) ≠ 0)
    (h : algebraMap (ring N) (FunctionField N) a / algebraMap (ring N) (FunctionField N) b = k) :
    real N k =ᶠ[𝓕] fun z => up (a : ℍ → ℂ) z / up (b : ℍ → ℂ) z := by
  have hx := cross_mul_eq N (den_ne_zero N k) hb ((num_div_den N k).trans h.symm)
  filter_upwards [eventually_ne_zero N (den N k).2 (den_ne_zero N k),
    eventually_ne_zero N b.2 hb] with z h1 h2
  have := congrFun (congrArg up hx) z
  simp only [up_mul, Pi.mul_apply] at this
  simp only [real]
  field_simp
  linear_combination this

theorem real_algebraMap (a : ring N) : real N (algebraMap (ring N) (FunctionField N) a) =ᶠ[𝓕] up (a : ℍ → ℂ) := by
  have h : algebraMap (ring N) (FunctionField N) a / algebraMap (ring N) (FunctionField N) 1 = algebraMap (ring N) (FunctionField N) a := by simp
  filter_upwards [real_eventuallyEq N (a := a) (b := 1) (by simp) h] with z hz
  simpa using hz

theorem real_const (c : ℂ) : real N (algebraMap ℂ (FunctionField N) c) =ᶠ[𝓕] fun _ => c := by
  rw [IsScalarTower.algebraMap_apply ℂ (ring N) (FunctionField N)]
  filter_upwards [real_algebraMap N (algebraMap ℂ (ring N) c)] with z hz
  rw [hz]
  simp [up, Algebra.algebraMap_eq_smul_one]

theorem real_mul (k l : (FunctionField N)) : real N (k * l) =ᶠ[𝓕] fun z => real N k z * real N l z := by
  have hb := mul_ne_zero_of_mem N (den N k).2 (den N l).2 (den_ne_zero N k)
    (den_ne_zero N l)
  have h : algebraMap (ring N) (FunctionField N) (num N k * num N l) /
      algebraMap (ring N) (FunctionField N) (den N k * den N l) = k * l := by
    rw [map_mul, map_mul, mul_div_mul_comm, num_div_den, num_div_den]
  filter_upwards [real_eventuallyEq N (a := num N k * num N l)
    (b := den N k * den N l) hb h] with z hz
  rw [hz]
  simp only [real, Subalgebra.coe_mul, up_mul, Pi.mul_apply]
  rw [mul_div_mul_comm]

theorem real_add (k l : (FunctionField N)) : real N (k + l) =ᶠ[𝓕] fun z => real N k z + real N l z := by
  have hb := mul_ne_zero_of_mem N (den N k).2 (den N l).2 (den_ne_zero N k)
    (den_ne_zero N l)
  have hk := algebraMap_ne_zero N (den_ne_zero N k)
  have hl := algebraMap_ne_zero N (den_ne_zero N l)
  have h : algebraMap (ring N) (FunctionField N) (num N k * den N l + num N l * den N k) /
      algebraMap (ring N) (FunctionField N) (den N k * den N l) = k + l := by
    conv_rhs => rw [← num_div_den N k, ← num_div_den N l]
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  filter_upwards [real_eventuallyEq N (a := num N k * den N l + num N l * den N k)
    (b := den N k * den N l) hb h, eventually_ne_zero N (den N k).2 (den_ne_zero N k),
    eventually_ne_zero N (den N l).2 (den_ne_zero N l)] with z hz h1 h2
  rw [hz]
  simp only [real, Subalgebra.coe_mul, Subalgebra.coe_add, up_mul, up_add, Pi.mul_apply,
    Pi.add_apply]
  field_simp

theorem eventually_differentiableAt_real (k : (FunctionField N)) :
    ∀ᶠ z in 𝓕, DifferentiableAt ℂ (real N k) z := by
  filter_upwards [eventually_ne_zero N (den N k).2 (den_ne_zero N k), 𝕌_mem_𝓕] with z hz hzU
  exact (differentiableAt_up N (num N k).2 hzU).div (differentiableAt_up N (den N k).2 hzU) hz

theorem meromorphicAt_real (k : (FunctionField N)) {z : ℂ} (hz : z ∈ 𝕌) : MeromorphicAt (real N k) z :=
  ((analyticAt_up N (num N k).2 hz).meromorphicAt).div
    ((analyticAt_up N (den N k).2 hz).meromorphicAt)

def ν (τ₀ : ℍ) (k : (FunctionField N)) : WithTop ℤ := meromorphicOrderAt (real N k) τ₀

variable (τ₀ : ℍ)

theorem ν_congr {k : (FunctionField N)} {g : ℂ → ℂ} (h : real N k =ᶠ[𝓕] g) : ν N τ₀ k = meromorphicOrderAt g τ₀ :=
  meromorphicOrderAt_congr (eventually_nhdsNE_of_𝓕 h (coe_mem_𝕌 τ₀))

theorem ν_mul (x y : (FunctionField N)) : ν N τ₀ (x * y) = ν N τ₀ x + ν N τ₀ y := by
  rw [ν_congr N τ₀ (real_mul N x y)]
  exact meromorphicOrderAt_mul (meromorphicAt_real N x (coe_mem_𝕌 τ₀))
    (meromorphicAt_real N y (coe_mem_𝕌 τ₀))

theorem ν_add (x y : (FunctionField N)) : min (ν N τ₀ x) (ν N τ₀ y) ≤ ν N τ₀ (x + y) := by
  rw [ν_congr N τ₀ (real_add N x y)]
  exact meromorphicOrderAt_add (meromorphicAt_real N x (coe_mem_𝕌 τ₀))
    (meromorphicAt_real N y (coe_mem_𝕌 τ₀))

theorem ν_const (c : ℂ) (hc : c ≠ 0) : ν N τ₀ (algebraMap ℂ (FunctionField N) c) = 0 := by
  rw [ν_congr N τ₀ (real_const N c)]
  classical
  rw [meromorphicOrderAt_const]
  simp [hc]

theorem ν_eq_top_iff (x : (FunctionField N)) : ν N τ₀ x = ⊤ ↔ x = 0 := by
  constructor
  · intro h
    rw [ν, meromorphicOrderAt_eq_top_iff] at h

    have hden := eventually_nhdsNE_of_𝓕 (eventually_ne_zero N (den N x).2 (den_ne_zero N x))
      (coe_mem_𝕌 τ₀)
    have hnum : ∀ᶠ z in 𝓝[≠] ((τ₀ : ℍ) : ℂ), up (num N x : ℍ → ℂ) z = 0 := by
      filter_upwards [h, hden] with z hz hd
      simp only [real, div_eq_zero_iff] at hz
      exact hz.resolve_right hd
    have hz := (analyticOnNhd_up N (num N x).2).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_𝕌 (coe_mem_𝕌 τ₀) hnum.frequently
    have hnum0 : ((num N x : ring N) : ℍ → ℂ) = 0 :=
      (up_eq_zero_iff _).mp fun z hzU => hz hzU
    rw [← num_div_den N x]
    have : num N x = 0 := Subtype.ext hnum0
    rw [this, map_zero, zero_div]
  · rintro rfl
    have h := real_const N 0
    rw [map_zero] at h
    rw [ν_congr N τ₀ h, meromorphicOrderAt_eq_top_iff]
    exact Filter.Eventually.of_forall fun _ => rfl

theorem ν_ne_top {x : (FunctionField N)} (hx : x ≠ 0) : ν N τ₀ x ≠ ⊤ := fun h => hx ((ν_eq_top_iff N τ₀ x).mp h)

def jSub : ring N := jGen N - algebraMap ℂ (ring N) (AnalyticJBasic.j τ₀)

omit [NeZero N] in
theorem coe_jSub : ((jSub N τ₀ : ring N) : ℍ → ℂ) = fun τ => AnalyticJBasic.j τ - AnalyticJBasic.j τ₀ := by
  funext τ
  simp [jSub, jGen, Algebra.algebraMap_eq_smul_one]

theorem jSub_ne_zero : ((jSub N τ₀ : ring N) : ℍ → ℂ) ≠ 0 := by
  intro h
  obtain ⟨τ, hτ⟩ := LevelOneJHauptmodul.j_surjective (AnalyticJBasic.j τ₀ + 1)
  rw [coe_jSub] at h
  have hval := congrFun h τ
  simp [hτ] at hval

theorem ν_jSub_pos : 0 < ν N τ₀ (algebraMap (ring N) (FunctionField N) (jSub N τ₀)) := by
  rw [ν_congr N τ₀ (real_algebraMap N (jSub N τ₀))]
  have han := analyticAt_up N (jSub N τ₀).2 (coe_mem_𝕌 τ₀)
  apply (tendsto_zero_iff_meromorphicOrderAt_pos han.meromorphicAt).mp
  have h0 : up ((jSub N τ₀ : ring N) : ℍ → ℂ) τ₀ = 0 := by
    rw [up_apply_coe, coe_jSub]; simp
  have := han.continuousAt.tendsto
  rw [h0] at this
  exact this.mono_left nhdsWithin_le_nhds


theorem algebraMap_jSub :
    algebraMap (ring N) (FunctionField N) (jSub N τ₀) =
      jField N - algebraMap ℂ (FunctionField N) (AnalyticJBasic.j τ₀) := by
  rw [jSub, map_sub, ← IsScalarTower.algebraMap_apply ℂ (ring N) (FunctionField N)]
  rfl

theorem jField_sub_ne_zero :
    jField N - algebraMap ℂ (FunctionField N) (AnalyticJBasic.j τ₀) ≠ 0 := by
  rw [← algebraMap_jSub N τ₀]
  exact algebraMap_ne_zero N (jSub_ne_zero N τ₀)

theorem ν_jField_sub_pos :
    0 < ν N τ₀ (jField N - algebraMap ℂ (FunctionField N) (AnalyticJBasic.j τ₀)) := by
  rw [← algebraMap_jSub N τ₀]
  exact ν_jSub_pos N τ₀

theorem ν_jField_sub_ne_top :
    ν N τ₀ (jField N - algebraMap ℂ (FunctionField N) (AnalyticJBasic.j τ₀)) ≠ ⊤ :=
  ν_ne_top N τ₀ (jField_sub_ne_zero N τ₀)

end IntervalsTuran.OriginalProof.Section2.FunctionFieldMeromorphicRealization
