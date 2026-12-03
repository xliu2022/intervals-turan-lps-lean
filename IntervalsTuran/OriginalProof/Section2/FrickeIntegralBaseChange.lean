/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The finite constant-tower argument is adapted from
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_WLight_frickeFunction_intBaseChange (originally Anthropic, PBC).
Exact source and actual checks are retained in verification/resume-work/abel.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeIntegralBaseChangeCore
public import IntervalsTuran.OriginalProof.Section2.FrickeCyclotomicIntegrality
public import IntervalsTuran.OriginalProof.Section2.MonicAnalyticDivision
public import IntervalsTuran.OriginalProof.Section2.LevelNAnalyticIntegrality
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldIntegralSpanAlgebraic
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldIntegralSpanTranscendental

/-! # Integral constant descent for the actual Fricke field

A finite tower of algebraic or transcendental constant extensions reduces
holomorphic integral functions to cyclotomic Fricke quotients. Both descent
branches and the removable-singularity step are supplied by proved theorems.
The final theorem starts with the actual analytic level-N invariance and cusp
pole bounds; no reverse q-expansion dictionary is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 1600000
set_option maxHeartbeats 3200000
noncomputable section
open Complex Real UpperHalfPlane ModularForm Polynomial Real.Polynomial
open scoped Topology Manifold MatrixGroups ModularForm

namespace IntervalsTuran.OriginalProof.Section2.FrickeIntegralBaseChange

open FrickeIntegralBaseChangeCore ModularPoleCoefficientRing
open scoped FrickeIntegralBaseChangeCore

section Chain

variable {N : ℕ} [NeZero N] (K : IntermediateField ℚ ℂ) {jf : ℍ → ℂ}
  {fricke : (Fin 2 → ZMod N) → ℍ → ℂ}

def Gch : List ℂ → IntermediateField ℚ ℂ
  | [] => K
  | c :: l => (IntermediateField.adjoin ↥(Gch l) {c}).restrictScalars ℚ

omit [NeZero N] in
lemma Gch_cons (c : ℂ) (l : List ℂ) :
    Gch K (c :: l) = (IntermediateField.adjoin ↥(Gch K l) {c}).restrictScalars ℚ := rfl

omit [NeZero N] in
lemma le_adjoin_restrictScalars (F : IntermediateField ℚ ℂ) (c : ℂ) :
    F ≤ (IntermediateField.adjoin ↥F {c}).restrictScalars ℚ := fun x hx ↦
  IntermediateField.algebraMap_mem (IntermediateField.adjoin ↥F {c}) (⟨x, hx⟩ : ↥F)

lemma Gch_le_cons (c : ℂ) (l : List ℂ) : Gch K l ≤ Gch K (c :: l) :=
  le_adjoin_restrictScalars _ c

lemma K_le_Gch : ∀ l : List ℂ, K ≤ Gch K l
  | [] => le_rfl
  | c :: l => (K_le_Gch l).trans (Gch_le_cons K c l)

lemma mem_Gch_of_mem : ∀ {l : List ℂ} {c : ℂ}, c ∈ l → c ∈ Gch K l
  | d :: l, c, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact IntermediateField.mem_adjoin_simple_self ↥(Gch K l) c
    · exact Gch_le_cons K d l (mem_Gch_of_mem h)

lemma Gch_le {M : IntermediateField ℚ ℂ} (hk : K ≤ M) :
    ∀ {l : List ℂ}, (∀ c ∈ l, c ∈ M) → Gch K l ≤ M
  | [], _ => hk
  | c :: l, h => by
    intro x hx
    have ih : Gch K l ≤ M := Gch_le hk fun d hd ↦ h d (List.mem_cons_of_mem c hd)
    change x ∈ IntermediateField.adjoin ↥(Gch K l) {c} at hx
    rw [← IntermediateField.mem_toSubfield, IntermediateField.adjoin_toSubfield] at hx
    refine (Subfield.closure_le (t := M.toSubfield)).mpr ?_ hx
    rintro y (⟨z, rfl⟩ | hy)
    · exact ih z.2
    · rw [Set.mem_singleton_iff] at hy; subst hy; exact h _ List.mem_cons_self

lemma Gch_le_append_left (l₁ l₂ : List ℂ) : Gch K l₁ ≤ Gch K (l₁ ++ l₂) :=
  Gch_le K (K_le_Gch K _) fun _ hc ↦ mem_Gch_of_mem K (List.mem_append_left l₂ hc)

lemma Gch_le_append_right (l₁ l₂ : List ℂ) : Gch K l₂ ≤ Gch K (l₁ ++ l₂) :=
  Gch_le K (K_le_Gch K _) fun _ hc ↦ mem_Gch_of_mem K (List.mem_append_right l₁ hc)

omit [NeZero N] in

lemma adjoin_subfield_mono {F F' : IntermediateField ℚ ℂ} (h : F ≤ F') (T : Set (ℍ → ℂ))
    {y : ℍ → ℂ} (hy : y ∈ Algebra.adjoin ↥F T) : y ∈ Algebra.adjoin ↥F' T := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin hx
  | algebraMap z => exact Subalgebra.algebraMap_mem (Algebra.adjoin ↥F' T) (⟨z, h z.2⟩ : ↥F')
  | add x y _ _ hx hy => exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => exact Subalgebra.mul_mem _ hx hy

lemma exists_list_of_mem_adjoin {T : Set (ℍ → ℂ)} {y : ℍ → ℂ} (hy : y ∈ Algebra.adjoin ℂ T) :
    ∃ l : List ℂ, y ∈ Algebra.adjoin ↥(Gch K l) T := by
  induction hy using Algebra.adjoin_induction with
  | mem x hx => exact ⟨[], Algebra.subset_adjoin hx⟩
  | algebraMap z =>
    refine ⟨[z], ?_⟩
    have : algebraMap ℂ (ℍ → ℂ) z =
        algebraMap ↥(Gch K [z]) (ℍ → ℂ) ⟨z, mem_Gch_of_mem K List.mem_cons_self⟩ := rfl
    rw [this]
    exact Subalgebra.algebraMap_mem _ _
  | add x y _ _ ihx ihy =>
    obtain ⟨l₁, h₁⟩ := ihx
    obtain ⟨l₂, h₂⟩ := ihy
    exact ⟨l₁ ++ l₂, Subalgebra.add_mem _ (adjoin_subfield_mono (Gch_le_append_left K l₁ l₂) T h₁)
      (adjoin_subfield_mono (Gch_le_append_right K l₁ l₂) T h₂)⟩
  | mul x y _ _ ihx ihy =>
    obtain ⟨l₁, h₁⟩ := ihx
    obtain ⟨l₂, h₂⟩ := ihy
    exact ⟨l₁ ++ l₂, Subalgebra.mul_mem _ (adjoin_subfield_mono (Gch_le_append_left K l₁ l₂) T h₁)
      (adjoin_subfield_mono (Gch_le_append_right K l₁ l₂) T h₂)⟩

variable (hg : GenMD jf fricke)

def RS (F : IntermediateField ℚ ℂ) : Set KK :=
  {z : KK | z ∈ Subfield.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ SK hg) ∧
    IsIntegral ↥(Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ {tK hg})) z}

variable {K hg}

omit [NeZero N] in

lemma isIntegral_closureT_of_monicRel (F : IntermediateField ℚ ℂ) {f : ℍ → ℂ}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) {d : ℕ} (p : Fin d → Polynomial ℂ)
    (hpF : ∀ (i : Fin d) (n : ℕ), (p i).coeff n ∈ F)
    (hrel : ∀ τ : ℍ, f τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * f τ ^ (i : ℕ) = 0) :
    IsIntegral ↥(Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ {tK hg})) (ι ⟨f, hf⟩) := by
  set T := Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ {tK hg}) with hT

  have hlift : ∀ i : Fin d, ∃ q : Polynomial ↥F, q.map (algebraMap ↥F ℂ) = p i := fun i => by
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    exact fun n => ⟨⟨(p i).coeff n, hpF i n⟩, rfl⟩
  choose q hq using hlift
  have hcmem : ∀ i : Fin d, (Polynomial.aeval jf (q i) : ℍ → ℂ) ∈ holSub := fun i =>
    adjoin_le_holSub (R := ↥F) (T := {jf}) (by rintro _ rfl; exact hg.jmd)
      (Polynomial.aeval_mem_adjoin_singleton ↥F jf)
  have hcT : ∀ i : Fin d, ι ⟨_, hcmem i⟩ ∈ T := fun i =>
    (mem_closureT_iff F hg _).mpr ⟨⟨_, hcmem i⟩, Polynomial.aeval_mem_adjoin_singleton ↥F jf, rfl⟩
  have hcval : ∀ (i : Fin d) (τ : ℍ), (Polynomial.aeval jf (q i) : ℍ → ℂ) τ = (p i).eval (jf τ) := by
    intro i τ
    rw [Polynomial.aeval_def,
      show (Polynomial.eval₂ (algebraMap ↥F (ℍ → ℂ)) jf (q i)) τ =
        (Pi.evalRingHom (fun _ : ℍ => ℂ) τ) (Polynomial.eval₂ (algebraMap ↥F (ℍ → ℂ)) jf (q i))
        from rfl,
      Polynomial.hom_eval₂, ← hq i, Polynomial.eval_map]
    rfl
  let cT : Fin d → ↥T := fun i => ⟨ι ⟨_, hcmem i⟩, hcT i⟩
  refine ⟨X ^ d + ∑ i : Fin d, C (cT i) * X ^ (i : ℕ),
    Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _), ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_finsetSum]
  simp only [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow]
  have hrelH : (⟨f, hf⟩ : ↥holSub) ^ d + ∑ i : Fin d, ⟨_, hcmem i⟩ * (⟨f, hf⟩ : ↥holSub) ^ (i : ℕ) = 0 := by
    apply Subtype.ext
    simp only [AddMemClass.coe_add, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul, ZeroMemClass.coe_zero]
    funext τ
    simp only [Pi.add_apply, Pi.pow_apply, Finset.sum_apply, Pi.mul_apply, Pi.zero_apply, hcval]
    exact hrel τ
  set a : ↥holSub := ⟨f, hf⟩ with ha
  have e1 : ι a ^ d = ι (a ^ d) := (map_pow ι a d).symm
  have e2 : ∀ x : Fin d, algebraMap (↥T) KK (cT x) * ι a ^ (x : ℕ) =
      ι (⟨_, hcmem x⟩ * a ^ (x : ℕ)) := fun x => by
    rw [map_mul ι, map_pow ι]
    rfl
  rw [e1, Finset.sum_congr rfl fun x _ => e2 x, ← map_sum ι,
    ← map_add ι (a ^ d) (∑ x : Fin d, ⟨_, hcmem x⟩ * a ^ (x : ℕ)), hrelH, map_zero ι]

omit [NeZero N] in

lemma isIntegral_SK {F : IntermediateField ℚ ℂ} (hKF : K ≤ F)
    (hint : ∀ v : Fin 2 → ZMod N, v ≠ 0 → ∃ (d : ℕ) (p : Fin d → Polynomial ℂ),
      (∀ (i : Fin d) (n : ℕ), (p i).coeff n ∈ K) ∧
      ∀ τ : ℍ, fricke v τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * fricke v τ ^ (i : ℕ) = 0)
    {s : KK} (hs : s ∈ SK hg) :
    IsIntegral ↥(Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ {tK hg})) s := by
  obtain ⟨o, rfl⟩ := hs
  cases o with
  | none =>
    exact isIntegral_algebraMap (R := ↥(Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪
      {tK hg}))) (A := KK) (x := ⟨tK hg, Subring.subset_closure (Or.inr rfl)⟩)
  | some v =>
    obtain ⟨d, p, hpK, hrel⟩ := hint v.1 v.2
    exact isIntegral_closureT_of_monicRel F (hg.fmd v.1 v.2) p (fun i n => hKF (hpK i n)) hrel

def R7bShape : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (B S : Set KK), B ⊆ S → ∀ (c : ℂ), IsAlgebraic ↥F c → ∀ (y : KK),
    y ∈ Subfield.closure
      (⇑(algebraMap ℂ KK) '' (IntermediateField.adjoin ↥F {c} : Set ℂ) ∪ S) →
    IsIntegral ↥(Subring.closure
      (⇑(algebraMap ℂ KK) '' (IntermediateField.adjoin ↥F {c} : Set ℂ) ∪ B)) y →
    y ∈ Submodule.span ℂ {z : KK | z ∈ Subfield.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ S) ∧
      IsIntegral ↥(Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ B)) z}

def R8aShape : Prop :=
  ∀ (F : IntermediateField ℚ ℂ) (t : KK), Transcendental ℂ t → ∀ (S : Set KK), t ∈ S → S.Finite →
    (∀ s ∈ S, IsIntegral ↥(Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ {t})) s) →
    ∀ (c : ℂ), Transcendental ↥F c →
    Transcendental ↥(Subfield.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ S)) (algebraMap ℂ KK c) →
    ∀ (y : KK),
    y ∈ Subfield.closure (⇑(algebraMap ℂ KK) '' (IntermediateField.adjoin ↥F {c} : Set ℂ) ∪ S) →
    IsIntegral ↥(Subring.closure
      (⇑(algebraMap ℂ KK) '' (IntermediateField.adjoin ↥F {c} : Set ℂ) ∪ {t})) y →
    y ∈ Submodule.span ℂ {z : KK | z ∈ Subfield.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ S) ∧
      IsIntegral ↥(Subring.closure (⇑(algebraMap ℂ KK) '' (F : Set ℂ) ∪ {t})) z}

variable (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
  (hkp : ∀ v : Fin 2 → ZMod N, v ≠ 0 → KPoleAt K N 1 (fricke v))
  (hint : ∀ v : Fin 2 → ZMod N, v ≠ 0 → ∃ (d : ℕ) (p : Fin d → Polynomial ℂ),
    (∀ (i : Fin d) (n : ℕ), (p i).coeff n ∈ K) ∧
    ∀ τ : ℍ, fricke v τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * fricke v τ ^ (i : ℕ) = 0)
  (h7 : R7bShape) (h8 : R8aShape)
include hjf hkp hint h7 h8

theorem RS_cons_subset_span (c : ℂ) (l : List ℂ) :
    RS hg (Gch K (c :: l)) ⊆ (Submodule.span ℂ (RS hg (Gch K l)) : Set KK) := by
  rintro y ⟨hyS, hyB⟩
  rw [Gch_cons, IntermediateField.coe_restrictScalars] at hyS hyB
  by_cases hc : IsAlgebraic ↥(Gch K l) c
  · exact h7 (Gch K l) {tK hg} (SK hg) (Set.singleton_subset_iff.mpr (tK_mem_SK hg)) c hc y hyS hyB
  · exact h8 (Gch K l) (tK hg) (transcendental_tK hg hjf) (SK hg) (tK_mem_SK hg) (SK_finite hg)
      (fun s hs => isIntegral_SK (K_le_Gch K l) hint hs) c hc
      (transcendental_closureS hg hjf hkp (K_le_Gch K l) hc) y hyS hyB

theorem RS_Gch_subset_span (l : List ℂ) :
    RS hg (Gch K l) ⊆ (Submodule.span ℂ (RS hg K) : Set KK) := by
  induction l with
  | nil => exact Submodule.subset_span
  | cons c l ih =>
    exact (RS_cons_subset_span hjf hkp hint h7 h8 c l).trans (Submodule.span_le.mpr ih)

omit [NeZero N] hjf hkp hint h7 h8 in

theorem exists_list_mem_RS {G a b : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (ha : a ∈ Algebra.adjoin ℂ (Set.range (gen jf fricke)))
    (hb : b ∈ Algebra.adjoin ℂ (Set.range (gen jf fricke))) (hb0 : b ≠ 0) (hGb : G * b = a)
    {d : ℕ} (p : Fin d → Polynomial ℂ)
    (hprel : ∀ τ : ℍ, G τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * G τ ^ (i : ℕ) = 0) :
    ∃ l : List ℂ, ι ⟨G, hG⟩ ∈ RS hg (Gch K l) := by
  classical
  obtain ⟨la, hla⟩ := exists_list_of_mem_adjoin K ha
  obtain ⟨lb, hlb⟩ := exists_list_of_mem_adjoin K hb
  let lc : Fin d → List ℂ := fun i => (List.range ((p i).natDegree + 1)).map (p i).coeff
  set L : List ℂ := la ++ lb ++ (List.finRange d).flatMap lc with hL
  have hLa : Gch K la ≤ Gch K L := (Gch_le_append_left K la lb).trans (Gch_le_append_left K _ _)
  have hLb : Gch K lb ≤ Gch K L := (Gch_le_append_right K la lb).trans (Gch_le_append_left K _ _)
  have hLc : ∀ (i : Fin d) (n : ℕ), (p i).coeff n ∈ Gch K L := by
    intro i n
    by_cases hn : n ≤ (p i).natDegree
    · refine Gch_le_append_right K _ _ (mem_Gch_of_mem K ?_)
      exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_map.mpr ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hn)]
      exact zero_mem _
  have hamd : a ∈ holSub := adjoin_le_holSub (range_gen_subset_holSub hg) ha
  have hbmd : b ∈ holSub := adjoin_le_holSub (range_gen_subset_holSub hg) hb
  have haS := (mem_closureS_iff (Gch K L) hg _).mpr ⟨⟨a, hamd⟩, adjoin_subfield_mono hLa _ hla, rfl⟩
  have hbS := (mem_closureS_iff (Gch K L) hg _).mpr ⟨⟨b, hbmd⟩, adjoin_subfield_mono hLb _ hlb, rfl⟩
  have hb0' : ι ⟨b, hbmd⟩ ≠ 0 := fun h => hb0 (congrArg Subtype.val ((map_eq_zero_iff ι ι_injective).mp h))
  refine ⟨L, ?_, isIntegral_closureT_of_monicRel (Gch K L) hG p hLc hprel⟩
  have hGab : ι ⟨G, hG⟩ = ι ⟨a, hamd⟩ / ι ⟨b, hbmd⟩ :=
    eq_div_of_mul_eq hb0' ((map_mul ι ⟨G, hG⟩ ⟨b, hbmd⟩).symm.trans (congrArg ι (Subtype.ext hGb)))
  have haF : ι ⟨a, hamd⟩ ∈ Subfield.closure (⇑(algebraMap ℂ KK) '' ((Gch K L : IntermediateField ℚ ℂ) : Set ℂ) ∪ SK hg) :=
    Subfield.subring_closure_le _ haS
  have hbF : ι ⟨b, hbmd⟩ ∈ Subfield.closure (⇑(algebraMap ℂ KK) '' ((Gch K L : IntermediateField ℚ ℂ) : Set ℂ) ∪ SK hg) :=
    Subfield.subring_closure_le _ hbS
  rw [hGab]
  exact Subfield.div_mem _ haF hbF

end Chain

section Assembly

variable {N : ℕ} [NeZero N] {K : IntermediateField ℚ ℂ} {jf : ℍ → ℂ}
  {fricke : (Fin 2 → ZMod N) → ℍ → ℂ} {hg : GenMD jf fricke}

def R6h2Shape : Prop :=
  ∀ {a b : ℍ → ℂ} {c : ℕ → ℍ → ℂ} {d : ℕ}, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a →
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) b → b ≠ 0 → (∀ k < d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (c k)) →
    a ^ d + ∑ k ∈ Finset.range d, c k * b ^ (d - k) * a ^ k = 0 →
    ∃ F : ℍ → ℂ, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) F ∧ F * b = a

omit [NeZero N] in
lemma aeval_pi_apply (q : Polynomial ↥K) (τ : ℍ) :
    (Polynomial.aeval jf q : ℍ → ℂ) τ = (q.map (algebraMap ↥K ℂ)).eval (jf τ) := by
  rw [Polynomial.aeval_def, Polynomial.eval_map,
    show (Polynomial.eval₂ (algebraMap ↥K (ℍ → ℂ)) jf q) τ =
      (Pi.evalRingHom (fun _ : ℍ => ℂ) τ) (Polynomial.eval₂ (algebraMap ↥K (ℍ → ℂ)) jf q) from rfl,
    Polynomial.hom_eval₂]
  rfl

omit [NeZero N] in

theorem holRep (h6 : R6h2Shape) {z : KK} (hz : z ∈ RS hg K) :
    ∃ (Gf u w : ℍ → ℂ) (hGf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) Gf),
      u ∈ Algebra.adjoin ↥K (Set.range (gen jf fricke)) ∧
      w ∈ Algebra.adjoin ↥K (Set.range (gen jf fricke)) ∧ w ≠ 0 ∧ Gf * w = u ∧ ι ⟨Gf, hGf⟩ = z ∧
      ∃ (D : ℕ) (q : Fin D → Polynomial ↥K), ∀ τ : ℍ,
        Gf τ ^ D + ∑ k : Fin D, ((q k).map (algebraMap ↥K ℂ)).eval (jf τ) * Gf τ ^ (k : ℕ) = 0 := by
  classical
  obtain ⟨hzS, hzB⟩ := hz

  obtain ⟨uH, huH, wH, hwH, hw0, hzuw⟩ : ∃ uH : ↥holSub,
      (uH : ℍ → ℂ) ∈ Algebra.adjoin ↥K (Set.range (gen jf fricke)) ∧ ∃ wH : ↥holSub,
      (wH : ℍ → ℂ) ∈ Algebra.adjoin ↥K (Set.range (gen jf fricke)) ∧ ι wH ≠ 0 ∧
      z = ι uH / ι wH := by
    obtain ⟨u, hu, w, hw, huw⟩ := Subfield.mem_closure_iff.mp hzS
    obtain ⟨uH, huH, rfl⟩ := (mem_closureS_iff K hg u).mp hu
    obtain ⟨wH, hwH, rfl⟩ := (mem_closureS_iff K hg w).mp hw
    by_cases hw0 : ι wH = 0
    · refine ⟨0, Subalgebra.zero_mem _, 1, Subalgebra.one_mem _, ?_, ?_⟩
      · rw [map_one ι]; exact one_ne_zero
      · rw [← huw, hw0, div_zero, map_zero ι, zero_div]
    · exact ⟨uH, huH, wH, hwH, hw0, huw.symm⟩
  have hwH0 : (wH : ℍ → ℂ) ≠ 0 := fun h => hw0 (by rw [show wH = 0 from Subtype.ext h, map_zero ι])
  have hzw : z * ι wH = ι uH := by rw [hzuw, div_mul_cancel₀ _ hw0]

  obtain ⟨P, hPm, hPc, hPz⟩ := (isIntegral_subring_iff _ _).mp hzB
  choose cH hcH hcHι using fun k => (mem_closureT_iff K hg (P.coeff k)).mp (hPc k)
  set D := P.natDegree with hD

  have hkey : ∀ k ≤ D, z ^ k * ι wH ^ D = ι uH ^ k * ι wH ^ (D - k) := fun k hk => by
    calc z ^ k * ι wH ^ D = z ^ k * (ι wH ^ k * ι wH ^ (D - k)) := by
          rw [← pow_add, Nat.add_sub_cancel' hk]
      _ = (z * ι wH) ^ k * ι wH ^ (D - k) := by rw [mul_pow, mul_assoc]
      _ = ι uH ^ k * ι wH ^ (D - k) := by rw [hzw]
  have hrelK : ι uH ^ D + ∑ k ∈ Finset.range D, ι (cH k) * ι wH ^ (D - k) * ι uH ^ k = 0 := by
    have h1 : (∑ k ∈ Finset.range (D + 1), P.coeff k * z ^ k) * ι wH ^ D = 0 := by
      rw [← Polynomial.eval_eq_sum_range, hPz, zero_mul]
    have h2 : ∑ k ∈ Finset.range D, P.coeff k * z ^ k * ι wH ^ D =
        ∑ k ∈ Finset.range D, ι (cH k) * ι wH ^ (D - k) * ι uH ^ k :=
      Finset.sum_congr rfl fun k hk => by
        rw [mul_assoc, hkey k (Finset.mem_range.mp hk).le, ← hcHι k]; ring
    rw [Finset.sum_mul, Finset.sum_range_succ, h2, show P.coeff D = 1 from hPm.coeff_natDegree,
      one_mul, hkey D le_rfl, Nat.sub_self, pow_zero, mul_one, add_comm] at h1
    exact h1

  have hrelH : uH ^ D + ∑ k ∈ Finset.range D, cH k * wH ^ (D - k) * uH ^ k = 0 := by
    apply ι_injective
    rw [map_zero ι, ← hrelK, map_add ι (uH ^ D) (∑ k ∈ Finset.range D, cH k * wH ^ (D - k) * uH ^ k),
      map_pow ι, map_sum ι]
    refine congrArg _ (Finset.sum_congr rfl fun k _ => ?_)
    rw [map_mul ι, map_mul ι, map_pow ι, map_pow ι]
  have hrelF : (uH : ℍ → ℂ) ^ D +
      ∑ k ∈ Finset.range D, (cH k : ℍ → ℂ) * (wH : ℍ → ℂ) ^ (D - k) * (uH : ℍ → ℂ) ^ k = 0 := by
    have := congrArg Subtype.val hrelH
    simpa only [AddMemClass.coe_add, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
      MulMemClass.coe_mul, ZeroMemClass.coe_zero] using this

  obtain ⟨Gf, hGf, hGw⟩ := h6 uH.2 wH.2 hwH0 (fun k _ => (cH k).2) hrelF
  have hιG : ι ⟨Gf, hGf⟩ = z := by
    rw [hzuw, eq_div_iff hw0, ← map_mul ι ⟨Gf, hGf⟩ wH]
    exact congrArg ι (Subtype.ext hGw)

  choose q hq using fun k : Fin D => Algebra.adjoin_mem_exists_aeval _ _ (hcH k)

  have hg0 : (⟨Gf, hGf⟩ : ↥holSub) ^ D + ∑ k ∈ Finset.range D, cH k * ⟨Gf, hGf⟩ ^ k = 0 := by
    apply ι_injective
    have h1 : ∑ k ∈ Finset.range D, P.coeff k * ι ⟨Gf, hGf⟩ ^ k + ι ⟨Gf, hGf⟩ ^ D = 0 := by
      have := hPz
      rwa [Polynomial.eval_eq_sum_range, Finset.sum_range_succ,
        show P.coeff D = 1 from hPm.coeff_natDegree, one_mul, ← hιG] at this
    rw [map_zero ι, map_add ι ((⟨Gf, hGf⟩ : ↥holSub) ^ D)
      (∑ k ∈ Finset.range D, cH k * ⟨Gf, hGf⟩ ^ k), map_pow ι, map_sum ι, add_comm, ← h1]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul ι, map_pow ι, hcHι]
  refine ⟨Gf, uH, wH, hGf, huH, hwH, hwH0, hGw, hιG, D, q, fun τ => ?_⟩
  have h := congrArg (fun f : ↥holSub => (f : ℍ → ℂ) τ) hg0
  simp only [AddMemClass.coe_add, SubmonoidClass.coe_pow, AddSubmonoidClass.coe_finsetSum,
    MulMemClass.coe_mul, ZeroMemClass.coe_zero, Pi.add_apply, Pi.pow_apply, Finset.sum_apply,
    Pi.mul_apply, Pi.zero_apply] at h
  rw [Finset.sum_range] at h
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← aeval_pi_apply, hq k]

include hg in

theorem main (hjf : ∀ τ : ℍ, jf τ = ModularForm.E₄ τ ^ 3 / ModularForm.discriminant τ)
    (hkp : ∀ v : Fin 2 → ZMod N, v ≠ 0 → KPoleAt K N 1 (fricke v))
    (hint : ∀ v : Fin 2 → ZMod N, v ≠ 0 → ∃ (d : ℕ) (p : Fin d → Polynomial ℂ),
      (∀ (i : Fin d) (n : ℕ), (p i).coeff n ∈ K) ∧
      ∀ τ : ℍ, fricke v τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * fricke v τ ^ (i : ℕ) = 0)
    (h6 : R6h2Shape) (h7 : R7bShape) (h8 : R8aShape)
    {G a b : ℍ → ℂ} (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (ha : a ∈ Algebra.adjoin ℂ
      (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}))
    (hb : b ∈ Algebra.adjoin ℂ
      (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}))
    (hb0 : b ≠ 0) (hGb : G * b = a)
    {d : ℕ} (p : Fin d → Polynomial ℂ)
    (hprel : ∀ τ : ℍ, G τ ^ d + ∑ i : Fin d, (p i).eval (jf τ) * G τ ^ (i : ℕ) = 0) :
    ∃ (n : ℕ) (lam : Fin n → ℂ) (Gi : Fin n → (ℍ → ℂ))
      (Pi Qi : Fin n → (ℍ → ℂ))
      (di : Fin n → ℕ) (pi : ∀ i, Fin (di i) → Polynomial ℂ),
      (G = ∑ i, lam i • Gi i) ∧
      (∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Gi i)) ∧
      (∀ i, Pi i ∈ Algebra.adjoin ↥K
          (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}) ∧
        Qi i ∈ Algebra.adjoin ↥K
          (insert jf {g : ℍ → ℂ | ∃ v : Fin 2 → ZMod N, v ≠ 0 ∧ g = fricke v}) ∧
        Qi i ≠ 0 ∧ Gi i * Qi i = Pi i) ∧
      (∀ i k m, (pi i k).coeff m ∈ K) ∧
      (∀ i τ, Gi i τ ^ di i +
        ∑ k : Fin (di i), (pi i k).eval (jf τ) * Gi i τ ^ (k : ℕ) = 0) := by
  rw [← range_gen jf fricke] at ha hb ⊢
  obtain ⟨Lc, hLc⟩ := exists_list_mem_RS (K := K) (hg := hg) hG ha hb hb0 hGb p hprel
  have hspan : ι ⟨G, hG⟩ ∈ Submodule.span ℂ (RS hg K) :=
    RS_Gch_subset_span hjf hkp hint h7 h8 Lc hLc
  obtain ⟨n, lam, z, hz⟩ := Submodule.mem_span_set'.mp hspan
  choose Gf u w hGf hu hw hw0 hGw hιG D q hrel using fun i => holRep h6 (z i).2
  refine ⟨n, lam, Gf, u, w, D, fun i k => (q i k).map (algebraMap ↥K ℂ), ?_, hGf,
    fun i => ⟨hu i, hw i, hw0 i, hGw i⟩, fun i k m => ?_, hrel⟩
  · have hH : (⟨G, hG⟩ : ↥holSub) = ∑ i, lam i • (⟨Gf i, hGf i⟩ : ↥holSub) := by
      apply ι_injective
      rw [map_sum ι, ← hz]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul ι, ι_algebraMap, hιG]
    have := congrArg Subtype.val hH
    simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using this
  · rw [Polynomial.coeff_map]
    exact ((q i k).coeff m).2

end Assembly

section ActualFunctions

open LevelNFunctionRing AnalyticJBasic FrickeCyclotomicQExpansion

variable (N : ℕ) [NeZero N]

/-- Holomorphic cyclotomic Fricke quotients integral over the actual `K[j]`. -/
def integralFunctions : Set (ℍ → ℂ) :=
  {G | MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G ∧
    (∃ a b : ℍ → ℂ,
      a ∈ FrickeCyclotomicIntegrality.ringK (cyclotomicField N) N ∧
      b ∈ FrickeCyclotomicIntegrality.ringK (cyclotomicField N) N ∧
      b ≠ 0 ∧ G * b = a) ∧
    ∃ (d : ℕ) (p : Fin d → Polynomial ℂ),
      (∀ i n, (p i).coeff n ∈ cyclotomicField N) ∧
      ∀ τ : ℍ, G τ ^ d + ∑ i : Fin d, (p i).eval (j τ) * G τ ^ (i : ℕ) = 0}

private theorem actualGenMD : GenMD j (fricke N) :=
  ⟨mdiff_jf (fun _ => rfl), fun _ ha => FrickeHolomorphy.mdifferentiable_fricke ha⟩

private theorem actualKPoleAt {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    KPoleAt (cyclotomicField N) N 1 (fricke N a) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [pow_one, CuspForm.coe_discriminant] using
      periodic_fricke_mul_discriminant ha
  · simpa only [pow_one] using
      FrickeHolomorphy.isBoundedAtImInfty_fricke_mul_discriminant ha
  · intro n
    simpa only [pow_one, CuspForm.coe_discriminant] using
      qExpansion_fricke_mul_discriminant_coeff_mem ha n

/-- Integral holomorphic functions in the actual complex Fricke field are
complex linear combinations of integral cyclotomic Fricke quotients. -/
theorem mem_span_of_fraction {G a b : ℍ → ℂ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (ha : a ∈ LevelNFunctionRing.ring N) (hb : b ∈ LevelNFunctionRing.ring N)
    (hb0 : b ≠ 0) (hGb : G * b = a)
    {d : ℕ} (p : Fin d → Polynomial ℂ)
    (hprel : ∀ τ : ℍ, G τ ^ d + ∑ i : Fin d, (p i).eval (j τ) * G τ ^ (i : ℕ) = 0) :
    G ∈ Submodule.span ℂ (integralFunctions N) := by
  have h6 : R6h2Shape := @MonicAnalyticDivision.exists_mdifferentiable_div_of_monicRel
  have h7 : R7bShape :=
    ModularCurve.ConstantFieldIntegralSpanAlgebraic.mem_span_of_adjoin_simple_constants
  have h8 : R8aShape :=
    ModularCurve.ConstantFieldIntegralSpanTranscendental.mem_span_of_adjoin_simple_constants_transcendental
  obtain ⟨n, lam, Gi, Pi, Qi, di, pi, hsum, hhol, hfrac, hcoeff, hrel⟩ :=
    main (hg := actualGenMD N) (fun _ => rfl) (fun _ ha => actualKPoleAt N ha)
      (FrickeCyclotomicIntegrality.exists_monicRel N) h6 h7 h8 hG ha hb hb0 hGb p hprel
  rw [hsum]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  exact ⟨hhol i, ⟨Pi i, Qi i, hfrac i⟩, ⟨di i, pi i, hcoeff i, hrel i⟩⟩

/-- An actual holomorphic level-N modular function with cusp pole bounds is a
complex linear combination of integral cyclotomic Fricke quotients. -/
theorem mem_span_of_invariant {G : ℍ → ℂ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (hpb : ∀ γ : SL(2, ℤ), ∃ m : ℕ,
      IsBoundedAtImInfty ((G ∘ (γ • ·)) * ModularForm.discriminant ^ m))
    (hinv : ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, G (γ • τ) = G τ) :
    G ∈ Submodule.span ℂ (integralFunctions N) := by
  obtain ⟨a, b, hb, hab⟩ :=
    LevelNAnalyticIntegrality.exists_levelRing_frac_of_invariant hG hpb hinv
  obtain ⟨d, p, hp⟩ :=
    LevelNAnalyticIntegrality.exists_monicRel_of_invariant hG hpb hinv
  apply mem_span_of_fraction N hG a.2 b.2 (fun h => hb (Subtype.ext h)) hab p hp

end ActualFunctions

end IntervalsTuran.OriginalProof.Section2.FrickeIntegralBaseChange
