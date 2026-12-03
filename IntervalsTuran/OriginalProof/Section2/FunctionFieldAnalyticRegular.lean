/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a, original HolDiff local gluing.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldAnalyticGerms
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldPlaces

/-! # Holomorphic realization of actual regular differentials
Every native regular differential has an analytic germ at each point of the
upper half plane, using the original valuation-ring condition. Local analytic
representatives glue uniquely. The resulting complex-linear map is injective.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldAnalyticRegular
open UpperHalfPlane Filter Topology Function KaehlerDifferential
open LevelNFunctionRing LevelNFunctionField FunctionFieldMeromorphicRealization
open FunctionFieldAnalyticGerms
open scoped Manifold LevelNFunctionField FunctionFieldMeromorphicRealization FunctionFieldAnalyticGerms
variable (N : ℕ) [NeZero N]

theorem exists_analyticAt_eventuallyEq {f : ℂ → ℂ} {x : ℂ} (hf : MeromorphicAt f x)
    (h : 0 ≤ meromorphicOrderAt f x) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G x ∧ f =ᶠ[𝓝[≠] x] G := by
  by_cases htop : meromorphicOrderAt f x = ⊤
  · exact ⟨fun _ => 0, analyticAt_const, meromorphicOrderAt_eq_top_iff.mp htop⟩
  · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp htop
    have hn0 : (0 : ℤ) ≤ n := by
      rw [← hn] at h
      exact_mod_cast h
    obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn0
    obtain ⟨g, hg, -, hfg⟩ := (meromorphicOrderAt_eq_int_iff hf).mp hn.symm
    refine ⟨fun z => (z - x) ^ m * g z, ((analyticAt_id.sub analyticAt_const).pow m).mul hg, ?_⟩
    filter_upwards [hfg] with z hz
    rw [hz, zpow_natCast, smul_eq_mul]

theorem exists_smul_D_of_mem (τ₀ : ℍ) {ω : Ω[(FunctionField N)⁄ℂ]} (hω : ω ∈ AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    ∃ f π : (FunctionField N), ω = f • KaehlerDifferential.D ℂ (FunctionField N) π ∧ π ≠ 0 ∧ 0 ≤ ν N τ₀ f ∧
      (∃ n : ℤ, 1 ≤ n ∧ ν N τ₀ π = n) := by
  obtain ⟨P, e, he, hmem, hord⟩ := FunctionFieldPlaces.exists_pointPlace N τ₀
  obtain ⟨f, hf, hωf⟩ := (AlgebraicCurve.mem_regularDifferentials_iff.mp hω) P
  obtain ⟨π, hπ1, hdC⟩ := P.exists_ord_eq_one_and_dCoord_eq
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, AlgebraicCurve.Place.ord_zero] at hπ1
    exact zero_ne_one hπ1
  refine ⟨f, π, by rw [hωf, hdC], hπ0, (hmem f).mp hf, ⟨(e : ℤ) * P.ord π, ?_, hord π hπ0⟩⟩
  rw [hπ1, mul_one]
  exact_mod_cast he


def LocAnalytic (m : Gm N) : Prop :=
  ∀ z ∈ 𝕌, ∃ g G : ℂ → ℂ, germ N g = m ∧ AnalyticAt ℂ G z ∧ g =ᶠ[𝓝[≠] z] G

theorem locAnalytic_Φ₀ {ω : Ω[(FunctionField N)⁄ℂ]} (hω : ω ∈ AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    LocAnalytic N (Φ₀ N ω) := by
  intro z hz
  set τ₀ : ℍ := ⟨z, hz⟩
  have hzτ : ((τ₀ : ℍ) : ℂ) = z := rfl
  obtain ⟨f, π, hω', hπ0, hf, n, hn1, hn⟩ := exists_smul_D_of_mem N τ₀ hω
  obtain ⟨Gf, hGf, hfG⟩ := exists_analyticAt_eventuallyEq
    (meromorphicAt_real N f (coe_mem_𝕌 τ₀)) hf
  obtain ⟨Gπ, hGπ, hπG⟩ := exists_analyticAt_eventuallyEq
    (meromorphicAt_real N π (coe_mem_𝕌 τ₀)) (by
      change 0 ≤ ν N τ₀ π
      rw [hn]; exact_mod_cast (zero_le_one.trans hn1))
  rw [hzτ] at hfG hπG hGf hGπ
  refine ⟨fun w => real N f w * deriv (real N π) w, fun w => Gf w * deriv Gπ w, ?_,
    hGf.mul hGπ.deriv, ?_⟩
  · rw [hω', Φ₀_smul_D]
  · filter_upwards [hfG, deriv_eventuallyEq_nhdsNE hπG] with w h1 h2
    rw [h1, h2]


theorem tendsto_of_germ_eq {m : Gm N} {g G : ℂ → ℂ} {z : ℂ} (hz : z ∈ 𝕌) (hg : germ N g = m)
    (hG : ContinuousAt G z) (hgG : g =ᶠ[𝓝[≠] z] G) {g' : ℂ → ℂ} (hg' : germ N g' = m) :
    Tendsto g' (𝓝[≠] z) (𝓝 (G z)) := by
  have h1 : g' =ᶠ[𝓕] g := (germ_eq_iff N).mp (hg'.trans hg.symm)
  have h1' : g' =ᶠ[𝓝[≠] z] g := eventually_nhdsNE_of_𝓕 h1 hz
  have h2 : g' =ᶠ[𝓝[≠] z] G := h1'.trans hgG
  exact (hG.tendsto.mono_left nhdsWithin_le_nhds).congr' h2.symm

theorem value_unique {m : Gm N} {z : ℂ} (hz : z ∈ 𝕌) {g₁ G₁ g₂ G₂ : ℂ → ℂ}
    (hg₁ : germ N g₁ = m) (hG₁ : ContinuousAt G₁ z) (h₁ : g₁ =ᶠ[𝓝[≠] z] G₁)
    (hg₂ : germ N g₂ = m) (hG₂ : ContinuousAt G₂ z) (h₂ : g₂ =ᶠ[𝓝[≠] z] G₂) : G₁ z = G₂ z :=
  tendsto_nhds_unique (tendsto_of_germ_eq N hz hg₁ hG₁ h₁ hg₁) (tendsto_of_germ_eq N hz hg₂ hG₂ h₂ hg₁)


open Classical in

def glue (m : Gm N) (z : ℂ) : ℂ :=
  if h : z ∈ 𝕌 ∧ ∃ g G : ℂ → ℂ, germ N g = m ∧ AnalyticAt ℂ G z ∧ g =ᶠ[𝓝[≠] z] G then
    h.2.choose_spec.choose z
  else 0

theorem glue_eq {m : Gm N} {z : ℂ} (hz : z ∈ 𝕌) {g G : ℂ → ℂ} (hg : germ N g = m)
    (hG : AnalyticAt ℂ G z) (hgG : g =ᶠ[𝓝[≠] z] G) : glue N m z = G z := by
  have h : z ∈ 𝕌 ∧ ∃ g G : ℂ → ℂ, germ N g = m ∧ AnalyticAt ℂ G z ∧ g =ᶠ[𝓝[≠] z] G :=
    ⟨hz, g, G, hg, hG, hgG⟩
  rw [glue, dif_pos h]
  obtain ⟨hg', hG', hgG'⟩ := h.2.choose_spec.choose_spec
  exact value_unique N hz hg' hG'.continuousAt hgG' hg hG.continuousAt hgG

theorem glue_eventuallyEq {m : Gm N} (hm : LocAnalytic N m) {z : ℂ} (hz : z ∈ 𝕌) {g G : ℂ → ℂ}
    (hg : germ N g = m) (hG : AnalyticAt ℂ G z) (hgG : g =ᶠ[𝓝[≠] z] G) :
    glue N m =ᶠ[𝓝 z] G := by

  have hp : ∀ᶠ w in 𝓝[≠] z, glue N m w = G w := by
    filter_upwards [eventually_eventuallyEq_nhds hgG,
      mem_nhdsWithin_of_mem_nhds hG.eventually_analyticAt,
      mem_nhdsWithin_of_mem_nhds (isOpen_𝕌.mem_nhds hz)] with w hw hGw hwU
    exact glue_eq N hwU hg hGw (hw.filter_mono nhdsWithin_le_nhds)

  have h0 : glue N m z = G z := glue_eq N hz hg hG hgG
  rw [eventually_nhdsWithin_iff] at hp
  filter_upwards [hp] with w hw
  by_cases hwz : w = z
  · rw [hwz, h0]
  · exact hw hwz

theorem analyticOnNhd_glue {m : Gm N} (hm : LocAnalytic N m) : AnalyticOnNhd ℂ (glue N m) 𝕌 := by
  intro z hz
  obtain ⟨g, G, hg, hG, hgG⟩ := hm z hz
  exact hG.congr (glue_eventuallyEq N hm hz hg hG hgG).symm

theorem germ_glue {m : Gm N} (hm : LocAnalytic N m) : germ N (glue N m) = m := by
  obtain ⟨g₀, hg₀⟩ := germ_surjective N m
  suffices h : germ N (glue N m) = germ N g₀ by rw [h, hg₀]
  rw [germ_eq_iff, eventuallyEq_𝓕_iff]
  intro z hz
  obtain ⟨g, G, hg, hG, hgG⟩ := hm z hz
  have h1 : glue N m =ᶠ[𝓝[≠] z] G :=
    (glue_eventuallyEq N hm hz hg hG hgG).filter_mono nhdsWithin_le_nhds
  have h2 : g₀ =ᶠ[𝓝[≠] z] g :=
    eventuallyEq_𝓕_iff.mp ((germ_eq_iff N).mp (hg₀.trans hg.symm)) z hz
  exact h1.trans (hgG.symm.trans h2.symm)

theorem eqOn_glue {m : Gm N} (hm : LocAnalytic N m) {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F 𝕌)
    (hFm : germ N F = m) : Set.EqOn F (glue N m) 𝕌 :=
  eqOn_of_eventuallyEq_𝓕 hF (analyticOnNhd_glue N hm)
    ((germ_eq_iff N).mp (hFm.trans (germ_glue N hm).symm))

theorem locAnalytic_add {m₁ m₂ : Gm N} (h₁ : LocAnalytic N m₁) (h₂ : LocAnalytic N m₂) :
    LocAnalytic N (m₁ + m₂) := by
  intro z hz
  obtain ⟨g₁, G₁, hg₁, hG₁, e₁⟩ := h₁ z hz
  obtain ⟨g₂, G₂, hg₂, hG₂, e₂⟩ := h₂ z hz
  refine ⟨g₁ + g₂, G₁ + G₂, by rw [germ_add', hg₁, hg₂], hG₁.add hG₂, ?_⟩
  filter_upwards [e₁, e₂] with w h1 h2
  simp [h1, h2]

theorem locAnalytic_smul (c : ℂ) {m : Gm N} (h : LocAnalytic N m) : LocAnalytic N (c • m) := by
  intro z hz
  obtain ⟨g, G, hg, hG, e⟩ := h z hz
  refine ⟨fun w => c * g w, fun w => c * G w, by rw [← hg, smul_germ_C], analyticAt_const.mul hG, ?_⟩
  filter_upwards [e] with w hw
  rw [hw]

theorem glue_add {m₁ m₂ : Gm N} (h₁ : LocAnalytic N m₁) (h₂ : LocAnalytic N m₂) :
    Set.EqOn (glue N m₁ + glue N m₂) (glue N (m₁ + m₂)) 𝕌 :=
  eqOn_glue N (locAnalytic_add N h₁ h₂) ((analyticOnNhd_glue N h₁).add (analyticOnNhd_glue N h₂))
    (by rw [germ_add', germ_glue N h₁, germ_glue N h₂])

theorem glue_smul (c : ℂ) {m : Gm N} (h : LocAnalytic N m) :
    Set.EqOn (fun z => c * glue N m z) (glue N (c • m)) 𝕌 :=
  eqOn_glue N (locAnalytic_smul N c h)
    (fun z hz => analyticAt_const.mul (analyticOnNhd_glue N h z hz))
    (by rw [← smul_germ_C, germ_glue N h])

def Ψfun (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) : ℍ → ℂ :=
  fun τ => glue N (Φ₀ N (ω : Ω[(FunctionField N)⁄ℂ])) τ

def Ψ : AlgebraicCurve.regularDifferentials ℂ (FunctionField N) →ₗ[ℂ] (ℍ → ℂ) where
  toFun := Ψfun N
  map_add' ω₁ ω₂ := by
    funext τ
    simp only [Ψfun, Submodule.coe_add, map_add, Pi.add_apply]
    exact (glue_add N (locAnalytic_Φ₀ N ω₁.2) (locAnalytic_Φ₀ N ω₂.2) (coe_mem_𝕌 τ)).symm
  map_smul' c ω := by
    funext τ
    simp only [Ψfun, Submodule.coe_smul, RingHom.id_apply, Pi.smul_apply, smul_eq_mul]
    rw [Φ₀_smul_C]
    exact (glue_smul N c (locAnalytic_Φ₀ N ω.2) (coe_mem_𝕌 τ)).symm

theorem Ψ_apply (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) (τ : ℍ) :
    Ψ N ω τ = glue N (Φ₀ N (ω : Ω[(FunctionField N)⁄ℂ])) τ := rfl

theorem up_Ψ_eqOn (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    Set.EqOn (up (Ψ N ω)) (glue N (Φ₀ N (ω : Ω[(FunctionField N)⁄ℂ]))) 𝕌 := by
  intro z hz
  rw [up_apply_of_mem _ hz]
  rfl

theorem analyticOnNhd_up_Ψ (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    AnalyticOnNhd ℂ (up (Ψ N ω)) 𝕌 :=
  (analyticOnNhd_glue N (locAnalytic_Φ₀ N ω.2)).congr isOpen_𝕌 (up_Ψ_eqOn N ω).symm

theorem mdifferentiable_Ψ (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (Ψ N ω) :=
  UpperHalfPlane.mdifferentiable_iff.mpr (analyticOnNhd_up_Ψ N ω).differentiableOn

theorem germ_up_Ψ (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    germ N (up (Ψ N ω)) = Φ₀ N (ω : Ω[(FunctionField N)⁄ℂ]) := by
  rw [← germ_glue N (locAnalytic_Φ₀ N ω.2), germ_eq_iff]
  filter_upwards [𝕌_mem_𝓕] with z hz using up_Ψ_eqOn N ω hz


theorem identity (ω : AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) (a b c e : ℍ → ℂ) (ha : a ∈ ring N)
    (hb : b ∈ ring N) (hc : c ∈ ring N) (he : e ∈ ring N) (hb0 : b ≠ 0) (he0 : e ≠ 0)
    (hω : (ω : Ω[(FunctionField N)⁄ℂ]) =
      (algebraMap (ring N) (FunctionField N) ⟨a, ha⟩ / algebraMap (ring N) (FunctionField N) ⟨b, hb⟩) •
        KaehlerDifferential.D ℂ (FunctionField N) (algebraMap (ring N) (FunctionField N) ⟨c, hc⟩ / algebraMap (ring N) (FunctionField N) ⟨e, he⟩))
    (τ : ℍ) :
    Ψ N ω τ * b τ * e τ ^ 2 =
      a τ * (e τ * deriv (c ∘ ofComplex) τ - c τ * deriv (e ∘ ofComplex) τ) := by
  set A : (FunctionField N) := algebraMap (ring N) (FunctionField N) ⟨a, ha⟩ / algebraMap (ring N) (FunctionField N) ⟨b, hb⟩ with hA
  set C : (FunctionField N) := algebraMap (ring N) (FunctionField N) ⟨c, hc⟩ / algebraMap (ring N) (FunctionField N) ⟨e, he⟩ with hC
  have hΦ : Φ₀ N (ω : Ω[(FunctionField N)⁄ℂ]) = germ N (fun z => real N A z * deriv (real N C) z) := by
    rw [hω, Φ₀_smul_D]
  have hf : real N A =ᶠ[𝓕] fun z => up a z / up b z :=
    real_eventuallyEq N (k := A) (a := ⟨a, ha⟩) (b := ⟨b, hb⟩) hb0 rfl
  have hπ : real N C =ᶠ[𝓕] fun z => up c z / up e z :=
    real_eventuallyEq N (k := C) (a := ⟨c, hc⟩) (b := ⟨e, he⟩) he0 rfl
  have hup : up (Ψ N ω) =ᶠ[𝓕] fun z => real N A z * deriv (real N C) z :=
    (germ_eq_iff N).mp (by rw [germ_up_Ψ, hΦ])
  set L : ℂ → ℂ := up (Ψ N ω) * up b * up e ^ 2 with hL
  set R : ℂ → ℂ := up a * (up e * deriv (up c) - up c * deriv (up e)) with hR
  have hLR : L =ᶠ[𝓕] R := by
    filter_upwards [hup, hf, deriv_eventuallyEq_𝓕 hπ, eventually_ne_zero N hb hb0,
      eventually_ne_zero N he he0, 𝕌_mem_𝓕] with z h1 h2 h3 hbz hez hzU
    simp only [hL, hR, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply]
    rw [h1, h2, h3, deriv_fun_div (differentiableAt_up N hc hzU) (differentiableAt_up N he hzU) hez]
    field_simp
  have hLa : AnalyticOnNhd ℂ L 𝕌 :=
    ((analyticOnNhd_up_Ψ N ω).mul (analyticOnNhd_up N hb)).mul ((analyticOnNhd_up N he).pow 2)
  have hRa : AnalyticOnNhd ℂ R 𝕌 :=
    (analyticOnNhd_up N ha).mul
      (((analyticOnNhd_up N he).mul (analyticOnNhd_up N hc).deriv).sub
        ((analyticOnNhd_up N hc).mul (analyticOnNhd_up N he).deriv))
  have h := eqOn_of_eventuallyEq_𝓕 hLa hRa hLR (coe_mem_𝕌 τ)
  simp only [hL, hR, Pi.mul_apply, Pi.pow_apply, Pi.sub_apply, up_apply_coe] at h
  exact h

theorem exists_rep_of_mem (ω : Ω[(FunctionField N)⁄ℂ]) (hω : ω ∈ AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    ∃ (a b c e : ℍ → ℂ) (ha : a ∈ ring N) (hb : b ∈ ring N) (hc : c ∈ ring N) (he : e ∈ ring N),
      b ≠ 0 ∧ e ≠ 0 ∧
      ω = (algebraMap (ring N) (FunctionField N) ⟨a, ha⟩ / algebraMap (ring N) (FunctionField N) ⟨b, hb⟩) •
        KaehlerDifferential.D ℂ (FunctionField N) (algebraMap (ring N) (FunctionField N) ⟨c, hc⟩ / algebraMap (ring N) (FunctionField N) ⟨e, he⟩) := by
  obtain ⟨f, π, hω', -, -, -⟩ := exists_smul_D_of_mem N UpperHalfPlane.I hω
  refine ⟨num N f, den N f, num N π, den N π, (num N f).2, (den N f).2, (num N π).2,
    (den N π).2, den_ne_zero N f, den_ne_zero N π, ?_⟩
  rw [hω', num_div_den, num_div_den]

theorem Ψ_injective : Function.Injective (Ψ N) := by
  rw [injective_iff_map_eq_zero]
  intro ω hΨ
  have hΦ0 : Φ₀ N (ω : Ω[(FunctionField N)⁄ℂ]) = 0 := by
    rw [← germ_up_Ψ, hΨ, up_zero, germ_zero']
  set τ₀ : ℍ := UpperHalfPlane.I
  obtain ⟨f, π, hω', hπ0, -, n, hn1, hn⟩ := exists_smul_D_of_mem N τ₀ ω.2
  by_cases hf0 : f = 0
  · apply Subtype.ext
    rw [hω', hf0, zero_smul]
    rfl
  exfalso
  rw [hω', Φ₀_smul_D, germ_mul] at hΦ0
  have hunit : IsUnit (germ N (real N f)) := (isUnit_iff_ne_zero.mpr hf0).map (φ N)
  have hδ : germ N (deriv (real N π)) = 0 := (hunit.mul_right_eq_zero).mp hΦ0
  rw [← germ_zero', germ_eq_iff] at hδ
  have hδ' : deriv (real N π) =ᶠ[𝓝[≠] ((τ₀ : ℍ) : ℂ)] (0 : ℂ → ℂ) :=
    eventually_nhdsNE_of_𝓕 hδ (coe_mem_𝕌 τ₀)

  obtain ⟨g, hg, hg0, hπg⟩ :=
    (meromorphicOrderAt_eq_int_iff (meromorphicAt_real N π (coe_mem_𝕌 τ₀))).mp hn
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (zero_le_one.trans hn1)
  have hm1 : 1 ≤ m := by rw [hm] at hn1; exact_mod_cast hn1
  set x₀ : ℂ := ((τ₀ : ℍ) : ℂ)
  set H : ℂ → ℂ := fun z => (z - x₀) ^ m * g z with hH
  have hπH : real N π =ᶠ[𝓝[≠] x₀] H := by
    filter_upwards [hπg] with z hz
    rw [hz, hm, zpow_natCast, smul_eq_mul]
  have hHa : AnalyticAt ℂ H x₀ := ((analyticAt_id.sub analyticAt_const).pow m).mul hg
  have hdH : deriv H =ᶠ[𝓝[≠] x₀] (0 : ℂ → ℂ) :=
    (deriv_eventuallyEq_nhdsNE hπH).symm.trans hδ'
  have hev : ∀ᶠ z in 𝓝 x₀, deriv H z = 0 :=
    hHa.deriv.frequently_zero_iff_eventually_zero.mp hdH.frequently
  have htop : analyticOrderAt (deriv H) x₀ = ⊤ := analyticOrderAt_eq_top.mpr hev
  have hH0 : H x₀ = 0 := by
    simp [hH, zero_pow (Nat.one_le_iff_ne_zero.mp hm1)]
  have hordH : analyticOrderAt H x₀ = m := by
    rw [hHa.analyticOrderAt_eq_natCast]
    exact ⟨g, hg, hg0, Filter.Eventually.of_forall fun z => by simp [hH, smul_eq_mul]⟩
  have h := hHa.analyticOrderAt_deriv_add_one
  simp only [hH0, sub_zero] at h
  rw [htop, hordH] at h
  simp at h


end IntervalsTuran.OriginalProof.Section2.FunctionFieldAnalyticRegular
