/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The function-field and Fourier constant-relation arguments are adapted from
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_WLight_frickeFunction_intBaseChange (originally Anthropic, PBC).
Exact source and checks are retained in verification/resume-work/abel.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularPoleCoefficientRing
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Constants in a field of actual holomorphic functions

An auxiliary fraction field of the actual holomorphic function ring records
Fricke quotients. Fourier coefficients prove that transcendental constants
remain transcendental over the original coefficient field's function field.
The resulting closure comparison is used for integral constant descent.
-/

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000
noncomputable section
open Complex Real UpperHalfPlane ModularForm Polynomial Real.Polynomial
open scoped Topology Manifold MatrixGroups ModularForm

namespace IntervalsTuran.OriginalProof.Section2.FrickeIntegralBaseChangeCore

open ModularPoleCoefficientRing

section Furniture

theorem mdifferentiable_eq_zero_or_eq_zero_of_mul_eq_zero {f g : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g)
    (hfg : f * g = 0) : f = 0 ∨ g = 0 := by
  rw [UpperHalfPlane.mdifferentiable_iff] at hf hg
  have hU : IsOpen {z : ℂ | 0 < z.im} := isOpen_upperHalfPlaneSet
  have key := AnalyticOnNhd.eq_zero_or_eq_zero_of_mul_eq_zero (hf.analyticOnNhd hU)
    (hg.analyticOnNhd hU) (fun z hz ↦ by
      have := congrFun hfg (ofComplex z)
      simpa using this) (convex_halfSpace_im_gt 0).isPreconnected
  rcases key with k | k
  · left; funext τ; simpa [ofComplex_apply] using k (τ : ℂ) τ.im_pos
  · right; funext τ; simpa [ofComplex_apply] using k (τ : ℂ) τ.im_pos

lemma mdiff_jf {jf : ℍ → ℂ}
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf := by
  have : jf = fun τ => ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ := funext hjf
  rw [this]
  exact (ModularForm.E₄.holo'.pow 3).div CuspForm.discriminant.holo'
    ModularForm.discriminant_ne_zero

def holSub : Subalgebra ℂ (ℍ → ℂ) where
  carrier := {f | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f}
  mul_mem' ha hb := ha.mul hb
  add_mem' ha hb := ha.add hb
  algebraMap_mem' _ := mdifferentiable_const

scoped instance : Nontrivial ↥holSub := ⟨⟨0, 1, fun h => by
  have := congrArg (fun f : ↥holSub => (f : ℍ → ℂ) UpperHalfPlane.I) h
  simp at this⟩⟩

scoped instance : NoZeroDivisors ↥holSub := ⟨fun {a b} h => by
  rcases mdifferentiable_eq_zero_or_eq_zero_of_mul_eq_zero a.2 b.2 (congrArg Subtype.val h)
    with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)⟩

scoped instance : IsDomain ↥holSub := NoZeroDivisors.to_isDomain _

abbrev KK : Type := FractionRing ↥holSub

abbrev ι : ↥holSub →+* KK := algebraMap ↥holSub KK

lemma ι_injective : Function.Injective ι := IsFractionRing.injective _ _

lemma ι_algebraMap (c : ℂ) : ι (algebraMap ℂ ↥holSub c) = algebraMap ℂ KK c :=
  (IsScalarTower.algebraMap_apply ℂ ↥holSub KK c).symm

lemma adjoin_le_holSub {R : Type*} [CommSemiring R] [Algebra R ℂ] {T : Set (ℍ → ℂ)}
    (hT : T ⊆ holSub) {x : ℍ → ℂ} (hx : x ∈ Algebra.adjoin R T) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) x := by
  induction hx using Algebra.adjoin_induction with
  | mem g hg' => exact hT hg'
  | algebraMap r => exact mdifferentiable_const
  | add x y _ _ hx hy => exact hx.add hy
  | mul x y _ _ hx hy => exact hx.mul hy

end Furniture

section Generators

variable {N : ℕ} (jf : ℍ → ℂ) (fricke : (Fin 2 → ZMod N) → ℍ → ℂ)

def gen : Option {v : Fin 2 → ZMod N // v ≠ 0} → ℍ → ℂ :=
  fun o => o.elim jf fun v => fricke v.1

lemma range_gen : Set.range (gen jf fricke) =
    insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v} := by
  ext g
  constructor
  · rintro ⟨o, rfl⟩
    cases o with
    | none => exact Set.mem_insert _ _
    | some v => exact Set.mem_insert_of_mem _ ⟨v.1, v.2, rfl⟩
  · rintro (rfl | ⟨v, hv, rfl⟩)
    · exact ⟨none, rfl⟩
    · exact ⟨some ⟨v, hv⟩, rfl⟩

variable {jf fricke}

structure GenMD (jf : ℍ → ℂ) (fricke : (Fin 2 → ZMod N) → ℍ → ℂ) : Prop where
  jmd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) jf
  fmd : ∀ v : Fin 2 → ZMod N, v ≠ 0 → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fricke v)

lemma GenMD.mdiff (hg : GenMD jf fricke) (o : Option {v : Fin 2 → ZMod N // v ≠ 0}) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (gen jf fricke o) := by
  cases o with
  | none => exact hg.jmd
  | some v => exact hg.fmd v.1 v.2

lemma range_gen_subset_holSub (hg : GenMD jf fricke) :
    Set.range (gen jf fricke) ⊆ (holSub : Set (ℍ → ℂ)) := by
  rintro _ ⟨o, rfl⟩; exact hg.mdiff o

def genH (hg : GenMD jf fricke) (o : Option {v : Fin 2 → ZMod N // v ≠ 0}) : ↥holSub :=
  ⟨gen jf fricke o, hg.mdiff o⟩

def SK (hg : GenMD jf fricke) : Set KK := Set.range fun o => ι (genH hg o)

def tK (hg : GenMD jf fricke) : KK := ι (genH hg none)

lemma tK_mem_SK (hg : GenMD jf fricke) : tK hg ∈ SK hg := ⟨none, rfl⟩

lemma SK_finite (hg : GenMD jf fricke) [NeZero N] : (SK hg).Finite := Set.finite_range _

end Generators

section Correspondence

variable (F : IntermediateField ℚ ℂ)

theorem isIntegral_subring_iff (T : Subring KK) (y : KK) :
    IsIntegral ↥T y ↔ ∃ p : KK[X], p.Monic ∧ (∀ n, p.coeff n ∈ T) ∧ p.eval y = 0 := by
  constructor
  · rintro ⟨p, hm, hp⟩
    refine ⟨p.map (algebraMap ↥T KK), hm.map _, fun n ↦ ?_, ?_⟩
    · rw [Polynomial.coeff_map]; exact (p.coeff n).2
    · rwa [Polynomial.eval_map]
  · rintro ⟨p, hm, hc, hp⟩
    have hl : p ∈ Polynomial.lifts (algebraMap ↥T KK) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨p.coeff n, hc n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, hq, hp]

theorem mem_closure_iff_exists_adjoin {T : Set (ℍ → ℂ)} (hT : T ⊆ holSub) (z : KK) :
    z ∈ Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪
        (fun f : ↥holSub => ι f) '' {f | (f : ℍ → ℂ) ∈ T}) ↔
      ∃ a : ↥holSub, (a : ℍ → ℂ) ∈ Algebra.adjoin ↥F T ∧ ι a = z := by
  constructor
  · intro hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, hc, rfl⟩ | ⟨f, hf, rfl⟩
      · refine ⟨algebraMap ℂ ↥holSub c, ?_, ι_algebraMap c⟩
        exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥F T) (⟨c, hc⟩ : ↥F)
      · exact ⟨f, Algebra.subset_adjoin hf, rfl⟩
    | zero => exact ⟨0, Subalgebra.zero_mem _, map_zero ι⟩
    | one => exact ⟨1, Subalgebra.one_mem _, map_one ι⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a + b, Subalgebra.add_mem _ ha hb, map_add ι a b⟩
    | neg x _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      exact ⟨-a, Subalgebra.neg_mem _ ha, map_neg ι a⟩
    | mul x y _ _ hx hy =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      exact ⟨a * b, Subalgebra.mul_mem _ ha hb, map_mul ι a b⟩
  · rintro ⟨a, ha, rfl⟩
    suffices h : ∀ (x : ℍ → ℂ), x ∈ Algebra.adjoin ↥F T → ∀ hx : x ∈ holSub,
        ι ⟨x, hx⟩ ∈ Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪
          (fun f : ↥holSub => ι f) '' {f | (f : ℍ → ℂ) ∈ T}) from h a ha a.2
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem g hg' => exact fun hx => Subring.subset_closure (Or.inr ⟨⟨g, hx⟩, hg', rfl⟩)
    | algebraMap r =>
      intro hx
      have : (⟨algebraMap ↥F (ℍ → ℂ) r, hx⟩ : ↥holSub) = algebraMap ℂ ↥holSub (r : ℂ) := rfl
      rw [this, ι_algebraMap]
      exact Subring.subset_closure (Or.inl ⟨r, r.2, rfl⟩)
    | add x y hx' hy' ihx ihy =>
      intro hxy
      have hx := adjoin_le_holSub (R := ↥F) hT hx'
      have hy := adjoin_le_holSub (R := ↥F) hT hy'
      have : (⟨x + y, hxy⟩ : ↥holSub) = ⟨x, hx⟩ + ⟨y, hy⟩ := rfl
      rw [this, map_add]
      exact Subring.add_mem _ (ihx hx) (ihy hy)
    | mul x y hx' hy' ihx ihy =>
      intro hxy
      have hx := adjoin_le_holSub (R := ↥F) hT hx'
      have hy := adjoin_le_holSub (R := ↥F) hT hy'
      have : (⟨x * y, hxy⟩ : ↥holSub) = ⟨x, hx⟩ * ⟨y, hy⟩ := rfl
      rw [this, map_mul]
      exact Subring.mul_mem _ (ihx hx) (ihy hy)

variable {N : ℕ} {jf : ℍ → ℂ} {fricke : (Fin 2 → ZMod N) → ℍ → ℂ} (hg : GenMD jf fricke)

lemma SK_eq :
    SK hg = (fun f : ↥holSub => ι f) '' {f | (f : ℍ → ℂ) ∈ Set.range (gen jf fricke)} := by
  ext z
  constructor
  · rintro ⟨o, rfl⟩; exact ⟨genH hg o, ⟨o, rfl⟩, rfl⟩
  · rintro ⟨f, ⟨o, ho⟩, rfl⟩
    refine ⟨o, ?_⟩
    change ι (genH hg o) = ι f
    congr 1
    exact Subtype.ext ho

lemma singleton_tK_eq : ({tK hg} : Set KK) =
    (fun f : ↥holSub => ι f) '' {f | (f : ℍ → ℂ) ∈ ({jf} : Set (ℍ → ℂ))} := by
  ext z
  constructor
  · rintro rfl; exact ⟨genH hg none, rfl, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    rw [Set.mem_singleton_iff]
    change ι f = ι (genH hg none)
    congr 1
    exact Subtype.ext hf

theorem mem_closureS_iff (z : KK) :
    z ∈ Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ SK hg) ↔
      ∃ a : ↥holSub, (a : ℍ → ℂ) ∈ Algebra.adjoin ↥F (Set.range (gen jf fricke)) ∧ ι a = z := by
  rw [SK_eq, mem_closure_iff_exists_adjoin F (range_gen_subset_holSub hg)]

theorem mem_closureT_iff (z : KK) :
    z ∈ Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ {tK hg}) ↔
      ∃ a : ↥holSub, (a : ℍ → ℂ) ∈ Algebra.adjoin ↥F ({jf} : Set (ℍ → ℂ)) ∧ ι a = z := by
  rw [singleton_tK_eq, mem_closure_iff_exists_adjoin F (by rintro _ rfl; exact hg.jmd)]

end Correspondence

section Engine

open Filter Function

variable {N : ℕ} [NeZero N] {K : IntermediateField ℚ ℂ} {jf : ℍ → ℂ}
  {fricke : (Fin 2 → ZMod N) → ℍ → ℂ}

lemma kPole_of_mem_adjoinF (hg : GenMD jf fricke)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (hkp : ∀ v : Fin 2 → ZMod N, v ≠ 0 → KPoleAt K N 1 (fricke v))
    {F : IntermediateField ℚ ℂ} (hKF : K ≤ F) {x : ℍ → ℂ}
    (hx : x ∈ Algebra.adjoin ↥F (Set.range (gen jf fricke))) : KPole F N x := by
  refine kPole_of_mem_adjoin (fun g hg' => ?_) hx
  obtain ⟨o, rfl⟩ := hg'
  cases o with
  | none => exact kPole_jf F hjf
  | some v => exact ⟨hg.fmd v.1 v.2, 1, (hkp v.1 v.2).mono hKF⟩

omit [NeZero N] in
lemma qExpansion_sum_smul {h : ℝ} {ι : Type} [Fintype ι] (c : ι → ℂ) (g : ι → ℍ → ℂ)
    (hg' : ∀ i, AnalyticAt ℂ (cuspFunction h (g i)) 0) (n : ℕ) :
    (qExpansion h (∑ i, c i • g i)).coeff n = ∑ i, c i * (qExpansion h (g i)).coeff n := by
  classical
  have key : ∀ s : Finset ι, AnalyticAt ℂ (cuspFunction h (∑ i ∈ s, c i • g i)) 0 ∧
      (qExpansion h (∑ i ∈ s, c i • g i)).coeff n = ∑ i ∈ s, c i * (qExpansion h (g i)).coeff n := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      refine ⟨?_, ?_⟩
      · simp only [Finset.sum_empty]
        rw [show cuspFunction h (0 : ℍ → ℂ) = 0 from by
          simp [cuspFunction, Periodic.cuspFunction]
          exact (tendsto_const_nhds.mono_left nhdsWithin_le_nhds).limUnder_eq]
        exact analyticAt_const
      · simp [qExpansion_zero]
    | insert a s ha ih =>
      obtain ⟨ih1, ih2⟩ := ih
      have hsm : AnalyticAt ℂ (cuspFunction h (c a • g a)) 0 := by
        rw [cuspFunction_smul (hg' a).continuousAt]
        exact (hg' a).const_smul
      rw [Finset.sum_insert ha]
      refine ⟨?_, ?_⟩
      · rw [cuspFunction_add hsm.continuousAt ih1.continuousAt]
        exact hsm.add ih1
      · rw [qExpansion_add hsm ih1, map_add, ih2, qExpansion_smul (hg' a), Finset.sum_insert ha]
        simp
  exact (key Finset.univ).2

omit [NeZero N] in
lemma periodic_of_kPoleAt {e : ℍ → ℂ} {m : ℕ} (h : KPoleAt K N m e) :
    Function.Periodic (e ∘ UpperHalfPlane.ofComplex) N := by
  intro w
  have h1 := h.1 w
  have h2 := periodic_discPow_comp_ofComplex m N w
  simp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply] at h1 h2 ⊢
  rw [h2] at h1
  exact mul_right_cancel₀ (pow_ne_zero m (by
    rw [CuspForm.coe_discriminant]; exact ModularForm.discriminant_ne_zero _)) h1

omit [NeZero N] in
lemma combo_props {ι : Type} [Fintype ι] (c : ι → ℂ) (e : ι → ℍ → ℂ)
    {m : ℕ} (hm : ∀ i, KPoleAt K N m (e i)) :
    Function.Periodic ((∑ i, c i • e i) ∘ UpperHalfPlane.ofComplex) N ∧
      IsBoundedAtImInfty ((∑ i, c i • e i) * ⇑CuspForm.discriminant ^ m) ∧
      ((∑ i, c i • e i) * ⇑CuspForm.discriminant ^ m : ℍ → ℂ) =
        ∑ i, c i • (e i * ⇑CuspForm.discriminant ^ m) := by
  classical
  have hshape : ((∑ i, c i • e i) * ⇑CuspForm.discriminant ^ m : ℍ → ℂ) =
      ∑ i, c i • (e i * ⇑CuspForm.discriminant ^ m) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc]
  refine ⟨?_, ?_, hshape⟩
  · intro w
    simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show e i (UpperHalfPlane.ofComplex (w + N)) = e i (UpperHalfPlane.ofComplex w) from
      periodic_of_kPoleAt (hm i) w]
  · rw [hshape]
    have : ∀ s : Finset ι, IsBoundedAtImInfty (∑ i ∈ s, c i • (e i * ⇑CuspForm.discriminant ^ m)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => (have h__af := (Filter.const_boundedAtFilter atImInfty (0 : ℂ)); simp at h__af; exact h__af)
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact ((hm a).2.1.const_smul_left (c a)).add ih
    exact this Finset.univ

theorem eq_zero_of_const_relation (hg : GenMD jf fricke)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (hkp : ∀ v : Fin 2 → ZMod N, v ≠ 0 → KPoleAt K N 1 (fricke v))
    {F : IntermediateField ℚ ℂ} (hKF : K ≤ F) {c : ℂ} (hc : Transcendental ↥F c) {d : ℕ}
    (a : Fin d → ℍ → ℂ) (ha : ∀ i, a i ∈ Algebra.adjoin ↥F (Set.range (gen jf fricke)))
    (hrel : ∑ i : Fin d, c ^ (i : ℕ) • a i = 0) : ∀ i, a i = 0 := by
  classical
  have hdata := fun i => kPole_of_mem_adjoinF hg hjf hkp hKF (ha i)
  choose hhol m hm using hdata
  obtain ⟨M, hpad⟩ : ∃ M, ∀ i, KPoleAt F N M (a i) :=
    ⟨Finset.univ.sup m, fun i => (hm i).pad (hhol i) (Finset.le_sup (Finset.mem_univ i))⟩
  obtain ⟨hper, hbd, hshape⟩ := combo_props (fun i : Fin d => c ^ (i : ℕ)) a hpad
  have han : ∀ i, AnalyticAt ℂ (cuspFunction N (a i * ⇑CuspForm.discriminant ^ M)) 0 := fun i =>
    analyticAt_cuspFunction_zero_of (mdiff_mul_discPow (hhol i) M) (hpad i).1 (hpad i).2.1

  have hrow : ∀ n : ℕ, ∑ i : Fin d, c ^ (i : ℕ) *
      (qExpansion N (a i * ⇑CuspForm.discriminant ^ M)).coeff n = 0 := by
    intro n
    rw [← qExpansion_sum_smul _ _ han, ← hshape, hrel, zero_mul, qExpansion_zero, map_zero]

  have hcoeff0 : ∀ (i : Fin d) (n : ℕ), (qExpansion N (a i * ⇑CuspForm.discriminant ^ M)).coeff n = 0 := by
    intro i n
    set z : Fin d → ↥F := fun i' => ⟨(qExpansion N (a i' * ⇑CuspForm.discriminant ^ M)).coeff n,
      (hpad i').2.2 n⟩ with hz
    set P : Polynomial ↥F := ∑ i', C (z i') * X ^ (i' : ℕ) with hP
    have haeval : aeval c P = 0 := by
      rw [hP, map_sum, ← hrow n]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [map_mul, aeval_C, map_pow, aeval_X, mul_comm]
      rfl
    have hP0 : P = 0 := (transcendental_iff.mp hc) P haeval
    have hcoeffP : P.coeff (i : ℕ) = z i := by
      rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single i]
      · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_left rfl, mul_one]
      · intro i' _ hne
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ite_eq_right (fun h => hne (Fin.ext h).symm),
          mul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hzi : z i = 0 := by rw [← hcoeffP, hP0, Polynomial.coeff_zero]
    exact congrArg Subtype.val hzi
  intro i
  have hgz : a i * ⇑CuspForm.discriminant ^ M = 0 := by
    rw [← qExpansion_eq_zero_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N)))
      (hpad i).1 (mdiff_mul_discPow (hhol i) M) (hpad i).2.1]
    ext n
    rw [hcoeff0 i n, map_zero]
  funext τ
  have hτ := congrFun hgz τ
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, mul_eq_zero] at hτ
  exact hτ.resolve_right (pow_ne_zero _ (by
    rw [CuspForm.coe_discriminant]; exact ModularForm.discriminant_ne_zero τ))

theorem transcendental_closureS (hg : GenMD jf fricke)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (hkp : ∀ v : Fin 2 → ZMod N, v ≠ 0 → KPoleAt K N 1 (fricke v))
    {F : IntermediateField ℚ ℂ} (hKF : K ≤ F) {c : ℂ} (hc : Transcendental ↥F c) :
    Transcendental ↥(Subfield.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ SK hg))
      (algebraMap ℂ KK c) := by
  classical
  set gS : Set KK := ⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ SK hg with hgS
  rw [transcendental_iff]
  intro p hpe
  by_contra hp0
  set d : ℕ := p.natDegree + 1 with hd

  have hy : ∀ i : Fin d, ∃ u ∈ Subring.closure gS, ∃ w ∈ Subring.closure gS,
      w ≠ 0 ∧ u / w = ((p.coeff i : ↥(Subfield.closure gS)) : KK) := by
    intro i
    obtain ⟨u, hu, w, hw, huw⟩ := Subfield.mem_closure_iff.mp (p.coeff (i : ℕ)).2
    by_cases hw0 : w = 0
    · refine ⟨0, Subring.zero_mem _, 1, Subring.one_mem _, one_ne_zero, ?_⟩
      rw [← huw, hw0, div_zero, zero_div]
    · exact ⟨u, hu, w, hw, hw0, huw⟩
  choose u hu w hw hw0 huw using hy
  set W : KK := ∏ i, w i with hW
  have hW0 : W ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hw0 i
  set A : Fin d → KK := fun i => u i * ∏ j ∈ Finset.univ.erase i, w j with hA
  have hAmem : ∀ i, A i ∈ Subring.closure gS := fun i =>
    Subring.mul_mem _ (hu i) (Subring.prod_mem _ fun j _ => hw j)
  have hAW : ∀ i, A i = ((p.coeff i : ↥(Subfield.closure gS)) : KK) * W := by
    intro i
    have hwi := hw0 i
    rw [← huw i, hW, ← Finset.mul_prod_erase Finset.univ w (Finset.mem_univ i)]
    simp only [hA]
    field_simp

  have hrel : ∑ i : Fin d, A i * algebraMap ℂ KK c ^ (i : ℕ) = 0 := by
    have h1 : (aeval (algebraMap ℂ KK c) p : KK) = 0 := hpe
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range] at h1
    have h2 : ∑ i : Fin d, A i * algebraMap ℂ KK c ^ (i : ℕ) =
        W * ∑ i : Fin d, p.coeff (i : ℕ) • algebraMap ℂ KK c ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hAW, Algebra.smul_def,
        show algebraMap (↥(Subfield.closure gS)) KK (p.coeff i) = (p.coeff i : KK) from rfl]
      ring
    rw [h2, h1, mul_zero]

  choose aH haH hιa using fun i => (mem_closureS_iff F hg (A i)).mp (hAmem i)
  have hrelH : ∑ i : Fin d, (algebraMap ℂ ↥holSub c) ^ (i : ℕ) * aH i = 0 := by
    apply ι_injective
    rw [map_sum, map_zero, ← hrel]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, map_pow, ι_algebraMap, hιa, mul_comm]
  have hrelF : ∑ i : Fin d, c ^ (i : ℕ) • (aH i : ℍ → ℂ) = 0 := by
    have h := congrArg (fun f : ↥holSub => (f : ℍ → ℂ)) hrelH
    simp only [ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul,
      SubmonoidClass.coe_pow] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    funext τ
    simp only [Pi.smul_apply, Pi.mul_apply, Pi.pow_apply, smul_eq_mul]
    rfl
  have hall := eq_zero_of_const_relation hg hjf hkp hKF hc (fun i => (aH i : ℍ → ℂ)) haH hrelF

  have hcoef : ∀ i : Fin d, p.coeff (i : ℕ) = 0 := by
    intro i
    have hA0 : A i = 0 := by
      rw [← hιa i, show aH i = 0 from Subtype.ext (hall i), map_zero]
    have hc0 : ((p.coeff i : ↥(Subfield.closure gS)) : KK) = 0 := by
      have := hAW i
      rw [hA0] at this
      exact (mul_eq_zero.mp this.symm).resolve_right hW0
    exact_mod_cast hc0
  apply hp0
  refine Polynomial.ext fun i => ?_
  rw [Polynomial.coeff_zero]
  by_cases hi : i < d
  · exact hcoef ⟨i, hi⟩
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

lemma tendsto_atImInfty_of_levelOne {k : ℤ} (f : ModularForm 𝒮ℒ k) :
    Tendsto (⇑f) atImInfty (𝓝 ((UpperHalfPlane.qExpansion 1 f).coeff 0)) := by
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
  have hO := UpperHalfPlane.exp_decay_sub_atImInfty (f := ⇑f) one_pos hper f.holo'
    (ModularFormClass.bdd_at_infty f)
  have hv : valueAtInfty ⇑f = (UpperHalfPlane.qExpansion 1 f).coeff 0 :=
    (UpperHalfPlane.qExpansion_coeff_zero one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos one_mem_strictPeriods_SL)
      hper).symm
  have hexp : Tendsto (fun τ : ℍ ↦ Real.exp (-2 * π * τ.im / 1)) atImInfty (𝓝 0) := by
    have h2 := (UpperHalfPlane.qParam_tendsto_atImInfty one_pos).norm
    rw [norm_zero] at h2
    refine h2.congr fun τ ↦ ?_
    rw [Function.Periodic.norm_qParam, UpperHalfPlane.coe_im]
  have := hO.trans_tendsto hexp
  rw [tendsto_sub_nhds_zero_iff] at this
  rwa [← hv]

lemma tendsto_E_atImInfty {k : ℕ} (hk : 3 ≤ k) (hk2 : Even k) :
    Tendsto (⇑(ModularForm.E hk)) atImInfty (𝓝 1) := by
  have h := tendsto_atImInfty_of_levelOne (ModularForm.E hk)
  rwa [EisensteinSeries.E_qExpansion_coeff_zero hk hk2] at h

lemma aeval_pi_apply_C (p : Polynomial ℂ) (τ : ℍ) :
    (Polynomial.aeval jf p : ℍ → ℂ) τ = p.eval (jf τ) := by
  rw [Polynomial.aeval_def,
    show (Polynomial.eval₂ (algebraMap ℂ (ℍ → ℂ)) jf p) τ =
      (Pi.evalRingHom (fun _ : ℍ => ℂ) τ) (Polynomial.eval₂ (algebraMap ℂ (ℍ → ℂ)) jf p) from rfl,
    Polynomial.hom_eval₂]
  rfl

theorem aeval_jf_eq_zero_imp (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (p : Polynomial ℂ) (hp : (Polynomial.aeval jf p : ℍ → ℂ) = 0) : p = 0 := by
  by_contra hp0
  set m := p.natDegree with hm
  have hE : Tendsto (fun τ : ℍ => ModularForm.E₄ τ) atImInfty (𝓝 1) :=
    tendsto_E_atImInfty (by norm_num) (by decide)
  have hΔ : Tendsto (ModularForm.discriminant : ℍ → ℂ) atImInfty (𝓝 0) := by
    have := CuspFormClass.zero_at_infty CuspForm.discriminant
    rw [CuspForm.coe_discriminant] at this
    exact this

  have hexp : ∀ τ : ℍ, p.eval (jf τ) * ModularForm.discriminant τ ^ m =
      ∑ k ∈ Finset.range (m + 1), p.coeff k * (ModularForm.E₄ τ ^ 3) ^ k *
        ModularForm.discriminant τ ^ (m - k) := by
    intro τ
    rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hjf τ, div_pow, ← pow_mul]
    have hΔ0 : ModularForm.discriminant τ ^ k ≠ 0 := pow_ne_zero _ (ModularForm.discriminant_ne_zero τ)
    rw [show ModularForm.discriminant τ ^ m = ModularForm.discriminant τ ^ k *
      ModularForm.discriminant τ ^ (m - k) by rw [← pow_add, Nat.add_sub_cancel' hkm]]
    field_simp
  have hlim : Tendsto (fun τ : ℍ => p.eval (jf τ) * ModularForm.discriminant τ ^ m) atImInfty
      (𝓝 (∑ k ∈ Finset.range (m + 1), p.coeff k * (1 ^ 3) ^ k * (0 : ℂ) ^ (m - k))) := by
    simp_rw [hexp]
    exact tendsto_finsetSum _ fun k _ =>
      ((tendsto_const_nhds.mul ((hE.pow 3).pow k)).mul (hΔ.pow (m - k)))
  have hsum : ∑ k ∈ Finset.range (m + 1), p.coeff k * (1 ^ 3) ^ k * (0 : ℂ) ^ (m - k) =
      p.leadingCoeff := by
    rw [Finset.sum_eq_single m]
    · simp only [Nat.sub_self, pow_zero, mul_one, one_pow]
      rfl
    · intro k hk hkm
      have : m - k ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkm)
      simp [zero_pow this]
    · intro h; exact absurd (Finset.self_mem_range_succ m) h
  rw [hsum] at hlim
  have hzero : (fun τ : ℍ => p.eval (jf τ) * ModularForm.discriminant τ ^ m) = fun _ => 0 := by
    funext τ
    have := congrFun hp τ
    rw [aeval_pi_apply_C, Pi.zero_apply] at this
    rw [this, zero_mul]
  rw [hzero] at hlim
  have := tendsto_nhds_unique hlim tendsto_const_nhds
  exact hp0 (Polynomial.leadingCoeff_eq_zero.mp this)

omit [NeZero N] in
theorem transcendental_tK (hg : GenMD jf fricke)
    (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ) :
    Transcendental ℂ (tK hg) := by
  rw [transcendental_iff]
  intro p hp
  apply aeval_jf_eq_zero_imp hjf p
  have h1 : (Polynomial.aeval (tK hg) p : KK) = ι (Polynomial.aeval (genH hg none) p) := by
    rw [tK, show (ι : ↥holSub →+* KK) = (IsScalarTower.toAlgHom ℂ ↥holSub KK : ↥holSub →+* KK)
      from rfl]
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom ℂ ↥holSub KK) _ _
  rw [h1, map_eq_zero_iff _ ι_injective] at hp
  have h2 := congrArg (fun f : ↥holSub => (f : ℍ → ℂ)) hp
  simp only [Subalgebra.coe_zero] at h2
  rw [← h2]
  exact (Polynomial.aeval_algHom_apply holSub.val (genH hg none) p)

end Engine


end IntervalsTuran.OriginalProof.Section2.FrickeIntegralBaseChangeCore
