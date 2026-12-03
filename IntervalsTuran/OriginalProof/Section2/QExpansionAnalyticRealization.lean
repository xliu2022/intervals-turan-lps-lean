/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptation and new representation proofs copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Analytic local lemmas adapt the fixed TianyiPeng/fermats-last-theorem
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionFiniteGeneration
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.NumberTheory.ModularForms.Identities

/-! # Meromorphic realization of the original q-expansion field

Each element of the complex Laurent constant extension of the original
rational q-expansion field is an actual ratio of modular forms of the same
weight. The choice-based realization agrees with every such presentation
where its denominator is nonzero, and is meromorphic everywhere.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold
namespace ModularCurve
def realizeOf (Γ : Subgroup SL(2, ℤ)) (x : LaurentSeries ℂ) (τ : ℍ) : ℂ := by
  classical
  exact
    if H : ∃ p : (k : ℤ) × (ModularForm Γ k × ModularForm Γ k),
        (p.2.2 : ℍ → ℂ) τ ≠ 0 ∧
          x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
            ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)
    then (H.choose.2.1 : ℍ → ℂ) τ / (H.choose.2.2 : ℍ → ℂ) τ
    else 0

theorem realizeOf_def (Γ : Subgroup SL(2, ℤ)) (x : LaurentSeries ℂ) (τ : ℍ) :
    realizeOf Γ x τ = by
      classical
      exact
        if H : ∃ p : (k : ℤ) × (ModularForm Γ k × ModularForm Γ k),
            (p.2.2 : ℍ → ℂ) τ ≠ 0 ∧
              x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
                ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)
        then (H.choose.2.1 : ℍ → ℂ) τ / (H.choose.2.2 : ℍ → ℂ) τ
        else 0 :=
  rfl

theorem realizeOf_of_not (Γ : Subgroup SL(2, ℤ)) (x : LaurentSeries ℂ) (τ : ℍ)
    (h : ¬ ∃ p : (k : ℤ) × (ModularForm Γ k × ModularForm Γ k),
        (p.2.2 : ℍ → ℂ) τ ≠ 0 ∧
          x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
            ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)) :
    realizeOf Γ x τ = 0 := by
  classical
  rw [realizeOf_def]
  exact dite_eq_right h


theorem realizeOf_eq_div (Γ : Subgroup SL(2, ℤ)) (hT : ModularGroup.T ∈ Γ)
    {k : ℤ} (f g : ModularForm Γ k) (x : LaurentSeries ℂ)
    (hx : x * ((qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((qExpansion 1 (f : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ))
    (τ : ℍ) (hg : g τ ≠ 0) : realizeOf Γ x τ = f τ / g τ := by
  classical
  have hp : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
    exact AddSubgroup.mem_zmultiples _
  let E : Prop := ∃ p : (k : ℤ) × (ModularForm Γ k × ModularForm Γ k),
    (p.2.2 : ℍ → ℂ) τ ≠ 0 ∧
      x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
        ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)
  have hE : E := ⟨⟨k, f, g⟩, hg, hx⟩
  rw [realizeOf_def, dite_eq_left hE]
  let P := hE.choose
  have hP := hE.choose_spec
  have hcross : P.2.1.mul g = P.2.2.mul f := by
    apply ModularForm.qExpansion_injective one_pos hp
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ)
    simp only [ModularForm.coe_mul, ModularForm.qExpansion_mul_coe one_pos hp,
      PowerSeries.coe_mul]
    change ((qExpansion 1 (P.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) *
        ((qExpansion 1 (g : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((qExpansion 1 (P.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) *
        ((qExpansion 1 (f : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)
    rw [← hP.2, ← hx]
    ring
  have hc := congrArg (fun F : ModularForm Γ (P.1 + k) => F τ) hcross
  simp only [ModularForm.coe_mul, Pi.mul_apply] at hc
  apply (div_eq_div_iff hP.1 hg).mpr
  simpa only [P, mul_comm] using hc

namespace ComplexPlaceDictionaryOfExistence
variable {Γ : Subgroup SL(2, ℤ)}

abbrev qL {k : ℤ} (f : ModularForm Γ k) : LaurentSeries ℂ :=
  ((qExpansion 1 (f : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)

structure Pres (Γ : Subgroup SL(2, ℤ)) (x : LaurentSeries ℂ) where
  k : ℤ
  g : ModularForm Γ k
  h : ModularForm Γ k
  h_ne : h ≠ 0
  eq : x * qL h = qL g

theorem one_mem_strictPeriods (hT : ModularGroup.T ∈ Γ) :
    (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem hT]
  exact AddSubgroup.mem_zmultiples _

variable [hT : Fact (ModularGroup.T ∈ Γ)]

theorem map_coe_nhdsNE (τ : ℍ) :
    Filter.map ((↑) : ℍ → ℂ) (𝓝[≠] τ) = 𝓝[≠] (τ : ℂ) := by
  have h := isOpenEmbedding_coe.map_nhdsWithin_preimage_eq ({(τ : ℂ)}ᶜ) τ
  have hpre : ((↑) : ℍ → ℂ) ⁻¹' ({(τ : ℂ)}ᶜ : Set ℂ) = ({τ}ᶜ : Set ℍ) := by
    ext w
    simp
  rwa [hpre] at h

theorem eventually_nhdsNE_coe_iff {p : ℍ → Prop} {τ : ℍ} :
    (∀ᶠ z in 𝓝[≠] (τ : ℂ), p (ofComplex z)) ↔ ∀ᶠ w in 𝓝[≠] τ, p w := by
  rw [← map_coe_nhdsNE, Filter.eventually_map]
  simp only [ofComplex_apply]

scoped instance nhdsNE_neBot (τ : ℍ) : (𝓝[≠] τ).NeBot := by
  have h : (Filter.map ((↑) : ℍ → ℂ) (𝓝[≠] τ)).NeBot := by
    rw [map_coe_nhdsNE]; infer_instance
  exact Filter.NeBot.of_map h

theorem isBoundedUnder_nhdsNE_coe_iff {u : ℍ → ℝ} {τ : ℍ} :
    IsBoundedUnder (· ≤ ·) (𝓝[≠] (τ : ℂ)) (fun z : ℂ => u (ofComplex z)) ↔
      IsBoundedUnder (· ≤ ·) (𝓝[≠] τ) u := by
  rw [← map_coe_nhdsNE, Filter.isBoundedUnder_map_iff]
  simp only [Function.comp_def, ofComplex_apply]

theorem analyticAt_comp_ofComplex {k : ℤ} (f : ModularForm Γ k)
    (τ : ℍ) : AnalyticAt ℂ (fun z : ℂ => (f : ℍ → ℂ) (ofComplex z)) (τ : ℂ) := by
  have hf : DifferentiableOn ℂ ((f : ℍ → ℂ) ∘ ofComplex) {z : ℂ | 0 < z.im} :=
    UpperHalfPlane.mdifferentiable_iff.mp (ModularFormClass.holo f)
  exact hf.analyticAt (isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)

theorem coe_eq_zero_iff {k : ℤ} (f : ModularForm Γ k) :
    (f : ℍ → ℂ) = 0 ↔ f = 0 := by
  constructor
  · intro h
    exact DFunLike.coe_injective (h.trans (FunLike.coe_zero).symm)
  · rintro rfl; rfl

theorem eventually_ne_zero {k : ℤ} (f : ModularForm Γ k)
    (hf : f ≠ 0) (τ : ℍ) : ∀ᶠ w in 𝓝[≠] τ, (f : ℍ → ℂ) w ≠ 0 := by
  by_contra hcon
  have hfr : ∃ᶠ w in 𝓝[≠] τ, (f : ℍ → ℂ) w = 0 := by
    simpa [Filter.not_eventually] using hcon
  exact hf ((coe_eq_zero_iff f).mp (eq_zero_of_frequently (ModularFormClass.holo f) hfr))

theorem eventually_ne_zero_ofComplex {k : ℤ} (f : ModularForm Γ k)
    (hf : f ≠ 0) (τ : ℍ) : ∀ᶠ z in 𝓝[≠] (τ : ℂ), (f : ℍ → ℂ) (ofComplex z) ≠ 0 :=
  eventually_nhdsNE_coe_iff.mpr (eventually_ne_zero f hf τ)

theorem meromorphicOrderAt_comp_ofComplex_ne_top {k : ℤ}
    (f : ModularForm Γ k) (hf : f ≠ 0) (τ : ℍ) :
    meromorphicOrderAt (fun z : ℂ => (f : ℍ → ℂ) (ofComplex z)) (τ : ℂ) ≠ ⊤ :=
  (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
    (analyticAt_comp_ofComplex f τ).meromorphicAt).mpr (eventually_ne_zero_ofComplex f hf τ)

theorem qL_ne_zero {k : ℤ} (f : ModularForm Γ k) (hf : f ≠ 0) :
    qL f ≠ 0 := by
  intro h
  apply hf
  rw [← ModularForm.qExpansion_eq_zero_iff one_pos (one_mem_strictPeriods hT.out)]
  apply (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := ℂ))
  simpa [qL] using h

theorem realize_eventuallyEq {x : LaurentSeries ℂ} (P : Pres Γ x) (τ : ℍ) :
    (fun z : ℂ => realizeOf Γ x (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ => (P.g : ℍ → ℂ) (ofComplex z) / (P.h : ℍ → ℂ) (ofComplex z) := by
  filter_upwards [eventually_ne_zero_ofComplex P.h P.h_ne τ] with z hz
  exact ModularCurve.realizeOf_eq_div Γ hT.out P.g P.h x P.eq (ofComplex z) hz

theorem meromorphicAt_div (x : LaurentSeries ℂ) (P : Pres Γ x) (τ : ℍ) :
    MeromorphicAt (fun z : ℂ => (P.g : ℍ → ℂ) (ofComplex z) / (P.h : ℍ → ℂ) (ofComplex z))
      (τ : ℂ) :=
  (analyticAt_comp_ofComplex P.g τ).meromorphicAt.div (analyticAt_comp_ofComplex P.h τ).meromorphicAt

theorem meromorphicAt_realize {x : LaurentSeries ℂ} (P : Pres Γ x) (τ : ℍ) :
    MeromorphicAt (fun z : ℂ => realizeOf Γ x (ofComplex z)) (τ : ℂ) :=
  (meromorphicAt_div x P τ).congr (realize_eventuallyEq P τ).symm

theorem meromorphicOrderAt_realize_eq {x : LaurentSeries ℂ} (P : Pres Γ x) (τ : ℍ) :
    ∃ m : ℤ, 0 ≤ m ∧
      meromorphicOrderAt (fun z : ℂ => (P.h : ℍ → ℂ) (ofComplex z)) (τ : ℂ) = m ∧
      meromorphicOrderAt (fun z : ℂ => realizeOf Γ x (ofComplex z)) (τ : ℂ) =
        meromorphicOrderAt (fun z : ℂ => (P.g : ℍ → ℂ) (ofComplex z)) (τ : ℂ) + ((-m : ℤ) : WithTop ℤ) := by
  have hh := meromorphicOrderAt_comp_ofComplex_ne_top P.h P.h_ne τ
  obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hh
  have hm0 : 0 ≤ m := by
    have := (analyticAt_comp_ofComplex P.h τ).meromorphicOrderAt_nonneg
    rw [← hm] at this
    exact_mod_cast this
  refine ⟨m, hm0, hm.symm, ?_⟩
  rw [meromorphicOrderAt_congr (realize_eventuallyEq P τ)]
  have hdiv : (fun z : ℂ => (P.g : ℍ → ℂ) (ofComplex z) / (P.h : ℍ → ℂ) (ofComplex z)) =
      (fun z : ℂ => (P.g : ℍ → ℂ) (ofComplex z)) * (fun z : ℂ => (P.h : ℍ → ℂ) (ofComplex z))⁻¹ := by
    ext z; simp [div_eq_mul_inv]
  rw [hdiv, meromorphicOrderAt_mul (analyticAt_comp_ofComplex P.g τ).meromorphicAt
    (analyticAt_comp_ofComplex P.h τ).meromorphicAt.inv, meromorphicOrderAt_inv, ← hm]
  rfl

theorem qL_mul {a b : ℤ} (f : ModularForm Γ a)
    (g : ModularForm Γ b) : qL (f.mul g) = qL f * qL g := by
  simp only [qL, ModularForm.coe_mul,
    ModularForm.qExpansion_mul_coe one_pos (one_mem_strictPeriods hT.out), PowerSeries.coe_mul]

theorem qL_add {a : ℤ} (f g : ModularForm Γ a) :
    qL (f + g) = qL f + qL g := by
  simp only [qL, FunLike.coe_add,
    ModularForm.qExpansion_add one_pos (one_mem_strictPeriods hT.out), PowerSeries.coe_add]

theorem qL_one : qL (1 : ModularForm Γ 0) = 1 := by
  simp only [qL, ModularForm.qExpansion_one, PowerSeries.coe_one]

theorem qL_const (c : ℂ) :
    qL (c • (1 : ModularForm Γ 0)) = algebraMap ℂ (LaurentSeries ℂ) c := by
  rw [qL, FunLike.coe_smul,
    ModularForm.qExpansion_smul one_pos (one_mem_strictPeriods hT.out), ModularForm.qExpansion_one,
    Algebra.smul_def, mul_one, HahnSeries.algebraMap_apply']

theorem mul_ne_zero_of_ne_zero {a b : ℤ} (f : ModularForm Γ a)
    (g : ModularForm Γ b) (hf : f ≠ 0) (hg : g ≠ 0) :
    f.mul g ≠ 0 := by
  intro hfg
  obtain ⟨w, hw⟩ := ((eventually_ne_zero f hf UpperHalfPlane.I).and
    (eventually_ne_zero g hg UpperHalfPlane.I)).exists
  have := congrArg (fun F : ModularForm Γ (a + b) => (F : ℍ → ℂ) w) hfg
  simp only [ModularForm.coe_mul, Pi.mul_apply, FunLike.coe_zero, Pi.zero_apply,
    mul_eq_zero] at this
  exact this.elim hw.1 hw.2

theorem one_ne_zero' : (1 : ModularForm Γ 0) ≠ 0 := by
  intro h
  have := congrArg (fun F : ModularForm Γ 0 => (F : ℍ → ℂ) UpperHalfPlane.I) h
  simp [ModularForm.one_coe_eq_one] at this

abbrev Pres.mul {x y : LaurentSeries ℂ} (P : Pres Γ x) (Q : Pres Γ y) : Pres Γ (x * y) where
  k := P.k + Q.k
  g := P.g.mul Q.g
  h := P.h.mul Q.h
  h_ne := mul_ne_zero_of_ne_zero P.h Q.h P.h_ne Q.h_ne
  eq := by
    rw [qL_mul, qL_mul, ← P.eq, ← Q.eq]; ring

abbrev Pres.add {x y : LaurentSeries ℂ} (P : Pres Γ x) (Q : Pres Γ y) : Pres Γ (x + y) where
  k := P.k + Q.k
  g := P.g.mul Q.h + P.h.mul Q.g
  h := P.h.mul Q.h
  h_ne := mul_ne_zero_of_ne_zero P.h Q.h P.h_ne Q.h_ne
  eq := by
    rw [qL_add, qL_mul, qL_mul, qL_mul, ← P.eq, ← Q.eq]; ring

theorem algebraMap_laurentSeries_eq_C (c : ℂ) :
    algebraMap ℂ (LaurentSeries ℂ) c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_eq, HahnSeries.ofPowerSeries_C]

abbrev Pres.const (Γ : Subgroup SL(2, ℤ)) [Fact (ModularGroup.T ∈ Γ)] (c : ℂ) : Pres Γ (algebraMap ℂ (LaurentSeries ℂ) c) where
  k := 0
  g := c • (1 : ModularForm Γ 0)
  h := 1
  h_ne := one_ne_zero'
  eq := by
    rw [qL_one, mul_one, qL_const]

theorem realize_mul_eventuallyEq {x y : LaurentSeries ℂ} (P : Pres Γ x) (Q : Pres Γ y) (τ : ℍ) :
    (fun z : ℂ => realizeOf Γ (x * y) (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      (fun z : ℂ => realizeOf Γ x (ofComplex z)) * fun z : ℂ => realizeOf Γ y (ofComplex z) := by
  filter_upwards [realize_eventuallyEq (P.mul Q) τ, realize_eventuallyEq P τ,
    realize_eventuallyEq Q τ] with z h1 h2 h3
  rw [Pi.mul_apply, h2, h3, h1]
  rw [ModularForm.coe_mul, ModularForm.coe_mul, Pi.mul_apply, Pi.mul_apply, mul_div_mul_comm]

theorem realize_add_eventuallyEq {x y : LaurentSeries ℂ} (P : Pres Γ x) (Q : Pres Γ y) (τ : ℍ) :
    (fun z : ℂ => realizeOf Γ (x + y) (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      (fun z : ℂ => realizeOf Γ x (ofComplex z)) + fun z : ℂ => realizeOf Γ y (ofComplex z) := by
  filter_upwards [realize_eventuallyEq (P.add Q) τ, realize_eventuallyEq P τ,
    realize_eventuallyEq Q τ, eventually_ne_zero_ofComplex P.h P.h_ne τ,
    eventually_ne_zero_ofComplex Q.h Q.h_ne τ] with z h1 h2 h3 hP hQ
  rw [Pi.add_apply, h2, h3, h1]
  rw [FunLike.coe_add, Pi.add_apply, ModularForm.coe_mul, ModularForm.coe_mul,
    ModularForm.coe_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, div_add_div _ _ hP hQ,
    mul_comm ((P.h : ℍ → ℂ) (ofComplex z)) ((Q.g : ℍ → ℂ) (ofComplex z))]

theorem realize_const_eventuallyEq (c : ℂ) (τ : ℍ) :
    (fun z : ℂ => realizeOf Γ (algebraMap ℂ (LaurentSeries ℂ) c) (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun _ => c := by
  filter_upwards [realize_eventuallyEq (Pres.const Γ c) τ] with z h1
  rw [h1, FunLike.coe_smul, ModularForm.one_coe_eq_one]
  simp

theorem realize_smul_eventuallyEq {x : LaurentSeries ℂ} (P : Pres Γ x)
    (γ : Γ) (τ : ℍ) :
    (fun z : ℂ => realizeOf Γ x ((((γ : SL(2, ℤ)) : GL (Fin 2) ℝ)) • ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ => realizeOf Γ x (ofComplex z) := by
  filter_upwards [eventually_ne_zero_ofComplex P.h P.h_ne τ] with z hz
  have hsm : (((γ : SL(2, ℤ)) : GL (Fin 2) ℝ)) • ofComplex z = (γ : SL(2, ℤ)) • ofComplex z := by
    simp
  have hh : (P.h : ℍ → ℂ) ((γ : SL(2, ℤ)) • ofComplex z) =
      denom (γ : SL(2, ℤ)) (ofComplex z) ^ P.k * (P.h : ℍ → ℂ) (ofComplex z) :=
    SlashInvariantForm.slash_action_eqn_SL'' P.h γ.2 _
  have hg : (P.g : ℍ → ℂ) ((γ : SL(2, ℤ)) • ofComplex z) =
      denom (γ : SL(2, ℤ)) (ofComplex z) ^ P.k * (P.g : ℍ → ℂ) (ofComplex z) :=
    SlashInvariantForm.slash_action_eqn_SL'' P.g γ.2 _
  have hd : (denom (γ : SL(2, ℤ)) (ofComplex z) : ℂ) ^ P.k ≠ 0 :=
    zpow_ne_zero _ (denom_ne_zero _ _)
  have hne : (P.h : ℍ → ℂ) ((γ : SL(2, ℤ)) • ofComplex z) ≠ 0 := by
    rw [hh]; exact mul_ne_zero hd hz
  rw [hsm, ModularCurve.realizeOf_eq_div Γ hT.out P.g P.h x P.eq _ hne,
    ModularCurve.realizeOf_eq_div Γ hT.out P.g P.h x P.eq _ hz, hg, hh, mul_div_mul_left _ _ hd]


/- The representation property is closed under all field operations. -/
noncomputable def Pres.inv {x : LaurentSeries ℂ} (P : Pres Γ x) : Pres Γ x⁻¹ := by
  classical
  by_cases hx : x = 0
  · subst x
    simpa only [inv_zero, map_zero] using Pres.const Γ 0
  · refine ⟨P.k, P.h, P.g, ?_, ?_⟩
    · intro hg
      have he : x * qL P.h = 0 := by
        simpa only [hg, qL, FunLike.coe_zero, UpperHalfPlane.qExpansion_zero,
          PowerSeries.coe_zero] using P.eq
      exact hx ((mul_eq_zero.mp he).resolve_right (qL_ne_zero _ P.h_ne))
    · rw [← P.eq, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]

/-- The complex constant extension of the actual rational q-expansion field
has same-weight modular-form presentations; no analytic field identification
is assumed. -/
theorem nonempty_pres_of_mem {x : LaurentSeries ℂ}
    (hx : x ∈ laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ)) : Nonempty (Pres Γ x) := by
  classical
  rw [mem_laurentBaseChange_iff] at hx
  induction hx using Subfield.closure_induction with
  | mem y hy =>
    rcases hy with ⟨c, rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨Pres.const Γ c⟩
    · obtain ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩ :=
        (IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESRat.mem_qExpFunctionFieldC_iff
          hT.out).mp hz
      have hf' : coeffEmb ℂ (intSeriesC ℚ pf) = qL f := by
        rw [IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESRat.coeffEmb_intSeriesC, hf]
      have hg' : coeffEmb ℂ (intSeriesC ℚ pg) = qL g := by
        rw [IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESRat.coeffEmb_intSeriesC, hg]
      have hg0' : qL g ≠ 0 := by
        rw [← hg']
        exact (map_ne_zero_iff (coeffEmb ℂ) (coeffEmb ℂ).injective).mpr hg0
      refine ⟨⟨k, f, g, ?_, ?_⟩⟩
      · intro h
        apply hg0'
        simp [h, qL, UpperHalfPlane.qExpansion_zero]
      · rw [map_div₀, hf', hg', div_mul_cancel₀ _ hg0']
  | one =>
    simpa only [map_one] using (show Nonempty (Pres Γ (algebraMap ℂ (LaurentSeries ℂ) 1)) from ⟨Pres.const Γ 1⟩)
  | add x y _ _ hx hy => exact ⟨hx.some.add hy.some⟩
  | neg x _ hx =>
    have he : algebraMap ℂ (LaurentSeries ℂ) (-1) * x = -x := by
      rw [map_neg, map_one]
      exact _root_.neg_one_mul x
    rw [← he]
    exact ⟨(Pres.const Γ (-1)).mul hx.some⟩
  | inv x _ hx => exact ⟨hx.some.inv⟩
  | mul x y _ _ hx hy => exact ⟨hx.some.mul hy.some⟩

end ComplexPlaceDictionaryOfExistence
end ModularCurve
