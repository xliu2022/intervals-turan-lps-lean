/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a, original CuspVanish local proof.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldAnalyticRegular
public import IntervalsTuran.OriginalProof.Section2.FunctionFieldAnalyticSlash

/-! # Vanishing of actual regular differential realizations at every cusp
The actual cusp place provides local regular representatives. Their derivative
in q-coordinates acquires a factor q, proving vanishing after every SL₂(Z)
transform. No exact cusp ramification or genus formula is assumed.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspVanishing
open UpperHalfPlane Filter Topology Function KaehlerDifferential
open LevelNFunctionRing LevelNFunctionField FunctionFieldMeromorphicRealization
open FunctionFieldCuspOrder FunctionFieldAnalyticSlash
open scoped Manifold MatrixGroups ModularForm LevelNFunctionField
variable (N : ℕ) [NeZero N]
local notation "𝕢" => Function.Periodic.qParam

theorem exists_smul_D_of_mem (δ : SL(2, ℤ)) {ω : Ω[(FunctionField N)⁄ℂ]} (hω : ω ∈ AlgebraicCurve.regularDifferentials ℂ (FunctionField N)) :
    ∃ (f π : (FunctionField N)) (Φ R : ℂ → ℂ), ω = f • KaehlerDifferential.D ℂ (FunctionField N) π ∧
      AnalyticAt ℂ Φ 0 ∧ realq N δ f =ᶠ[𝓝[≠] (0 : ℂ)] Φ ∧
      AnalyticAt ℂ R 0 ∧ realq N δ π =ᶠ[𝓝[≠] (0 : ℂ)] R := by
  obtain ⟨P, e, he, hmem, hord⟩ := FunctionFieldPlaces.exists_cuspPlace N δ
  obtain ⟨f, hf, hωf⟩ := (AlgebraicCurve.mem_regularDifferentials_iff.mp hω) P
  obtain ⟨π, hπ1, hdC⟩ := P.exists_ord_eq_one_and_dCoord_eq
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, AlgebraicCurve.Place.ord_zero] at hπ1
    exact zero_ne_one hπ1
  have hνf : 0 ≤ FunctionFieldCuspOrder.ν N δ f := (hmem f).mp hf
  have hνπ : 0 ≤ FunctionFieldCuspOrder.ν N δ π := by
    rw [hord π hπ0, hπ1, mul_one]
    exact_mod_cast he.le
  obtain ⟨Φ, hΦ, hfΦ⟩ := FunctionFieldAnalyticRegular.exists_analyticAt_eventuallyEq (meromorphicAt_realq N δ f) hνf
  obtain ⟨R, hR, hπR⟩ := FunctionFieldAnalyticRegular.exists_analyticAt_eventuallyEq (meromorphicAt_realq N δ π) hνπ
  exact ⟨f, π, Φ, R, by rw [hωf, hdC], hΦ, hfΦ, hR, hπR⟩


theorem hasDerivAt_qParam (h : ℝ) (z : ℂ) :
    HasDerivAt (𝕢 h) (𝕢 h z * (2 * ↑Real.pi * Complex.I / h)) z := by
  have qdiff : HasStrictDerivAt (𝕢 h) (𝕢 h z * (2 * ↑Real.pi * Complex.I / h)) z := by
    have h0 := (((hasStrictDerivAt_id z).const_mul (2 * ↑Real.pi * Complex.I)).div_const (h : ℂ)).cexp
    simp only [id_eq, mul_one] at h0
    first
      | exact h0
      | (simp only [Function.Periodic.qParam]; exact h0)
      | (refine h0.congr_deriv ?_; simp [Function.Periodic.qParam])
  exact qdiff.hasDerivAt

variable (δ : SL(2, ℤ))

theorem deriv_up_precomp {c : ℍ → ℂ} (hc : c ∈ ring N) (τ : ℍ) :
    deriv (up (precomp δ c)) τ =
      deriv (up c) ↑(δ • τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ δ) ↑τ ^ (-2 : ℤ) := by
  have hcomp : up (precomp δ c) = up c ∘ moeb δ := by
    funext z
    simp [up, moeb, ofComplex_apply]
  have h1 : HasDerivAt (up c ∘ moeb δ)
      (deriv (up c) (moeb δ τ) * denom (Matrix.SpecialLinearGroup.mapGL ℝ δ) ↑τ ^ (-2 : ℤ)) τ := by
    refine HasDerivAt.comp (τ : ℂ) ?_ (hasDerivAt_moeb δ τ)
    rw [moeb_coe]
    exact (FunctionFieldAnalyticSlash.differentiableAt_up N hc (δ • τ)).hasDerivAt
  rw [hcomp, h1.deriv, moeb_coe]

theorem quot_eq_comp_qParam {P Q : ℍ → ℂ} (hP : P ∈ ring N) (hQ : Q ∈ ring N) :
    Set.EqOn (fun z => up (precomp δ P) z / up (precomp δ Q) z)
      ((fun q => cfδ N δ P q / cfδ N δ Q q) ∘ 𝕢 N) 𝕌 := by
  intro z hz
  have hP' := cf_qParam N (precomp_mem N δ hP) ⟨z, hz⟩
  have hQ' := cf_qParam N (precomp_mem N δ hQ) ⟨z, hz⟩
  simp only [comp_apply, cfδ] at hP' hQ' ⊢
  rw [hP', hQ', up_apply_of_mem _ hz, up_apply_of_mem _ hz]

theorem slash_apply_eq {F : ℍ → ℂ} {a b c e : ℍ → ℂ} (hb : b ∈ ring N) (hc : c ∈ ring N)
    (he : e ∈ ring N)
    (hid : ∀ τ : ℍ, F τ * b τ * e τ ^ 2 =
      a τ * (e τ * deriv (c ∘ ofComplex) τ - c τ * deriv (e ∘ ofComplex) τ))
    (τ : ℍ) (hbτ : b (δ • τ) ≠ 0) (heτ : e (δ • τ) ≠ 0) :
    (F ∣[(2 : ℤ)] δ) τ =
      a (δ • τ) / b (δ • τ) * deriv (fun z => up (precomp δ c) z / up (precomp δ e) z) τ := by
  set D : ℂ := denom (Matrix.SpecialLinearGroup.mapGL ℝ δ) ↑τ ^ (-2 : ℤ) with hD
  have hD0 : D ≠ 0 := zpow_ne_zero _ (denom_ne_zero _ _)
  have hdc := deriv_up_precomp N δ hc τ
  have hde := deriv_up_precomp N δ he τ
  rw [← hD] at hdc hde
  have hdiffC := FunctionFieldAnalyticSlash.differentiableAt_up N (precomp_mem N δ hc) τ
  have hdiffE := FunctionFieldAnalyticSlash.differentiableAt_up N (precomp_mem N δ he) τ
  have hEτ : up (precomp δ e) τ = e (δ • τ) := by rw [up_apply_coe, precomp_apply]
  have hCτ : up (precomp δ c) τ = c (δ • τ) := by rw [up_apply_coe, precomp_apply]
  have hEτ0 : up (precomp δ e) τ ≠ 0 := by rwa [hEτ]
  rw [deriv_fun_div hdiffC hdiffE hEτ0, hdc, hde, hEτ, hCτ, slash_two_apply, ← hD]
  have h1 := hid (δ • τ)
  change F (δ • τ) * b (δ • τ) * e (δ • τ) ^ 2 =
    a (δ • τ) * (e (δ • τ) * deriv (up c) ↑(δ • τ) - c (δ • τ) * deriv (up e) ↑(δ • τ)) at h1
  field_simp
  linear_combination h1



theorem eventuallyEq_nhds_of_nhdsNE {f g : ℂ → ℂ} {x : ℂ} (h : f =ᶠ[𝓝[≠] x] g) :
    ∀ᶠ z in 𝓝[≠] x, f =ᶠ[𝓝 z] g := by
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at h
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h.eventually_nhds] with z hz hzτ
  filter_upwards [hz, eventually_ne_nhds (Set.mem_compl_singleton_iff.mp hzτ)] with w hw hwτ
  exact hw (Set.mem_compl_singleton_iff.mpr hwτ)

theorem isZeroAtImInfty_slash {ω : Ω[(FunctionField N)⁄ℂ]} (hω : ω ∈ AlgebraicCurve.regularDifferentials ℂ (FunctionField N))
    (F : ℍ → ℂ)
    (hF : ∀ (a b c e : ℍ → ℂ) (ha : a ∈ ring N) (hb : b ∈ ring N) (hc : c ∈ ring N)
      (he : e ∈ ring N), b ≠ 0 → e ≠ 0 →
      ω = (algebraMap (ring N) (FunctionField N) ⟨a, ha⟩ / algebraMap (ring N) (FunctionField N) ⟨b, hb⟩) •
        KaehlerDifferential.D ℂ (FunctionField N) (algebraMap (ring N) (FunctionField N) ⟨c, hc⟩ / algebraMap (ring N) (FunctionField N) ⟨e, he⟩) →
      ∀ τ : ℍ, F τ * b τ * e τ ^ 2 =
        a τ * (e τ * deriv (c ∘ ofComplex) τ - c τ * deriv (e ∘ ofComplex) τ)) :
    IsZeroAtImInfty (F ∣[(2 : ℤ)] δ) := by
  obtain ⟨f, π, Φ, R, hω', hΦ, hfΦ, hR, hπR⟩ := exists_smul_D_of_mem N δ hω
  set a : ring N := num N f
  set b : ring N := den N f
  set c : ring N := num N π
  set e : ring N := den N π
  have hb0 : (b : ℍ → ℂ) ≠ 0 := den_ne_zero N f
  have he0 : (e : ℍ → ℂ) ≠ 0 := den_ne_zero N π
  have hid := hF a b c e a.2 b.2 c.2 e.2 hb0 he0 (by rw [hω', num_div_den, num_div_den])

  have hrf : realq N δ f = fun q => cfδ N δ (a : ℍ → ℂ) q / cfδ N δ (b : ℍ → ℂ) q := rfl
  have hrπ : realq N δ π = fun q => cfδ N δ (c : ℍ → ℂ) q / cfδ N δ (e : ℍ → ℂ) q := rfl
  set κ : ℂ := 2 * ↑Real.pi * Complex.I / (N : ℝ) with hκ
  set H : ℂ → ℂ := fun q => Φ q * (deriv R q * (q * κ)) with hH

  have hev : ∀ᶠ τ : ℍ in atImInfty, (F ∣[(2 : ℤ)] δ) τ = H (𝕢 N τ) := by
    have h1 := eventually_cfδ_ne_zero N δ b.2 hb0
    have h2 := eventually_cfδ_ne_zero N δ e.2 he0
    have h3 := hfΦ
    have h4 := eventuallyEq_nhds_of_nhdsNE hπR
    have h5 : ∀ᶠ q in 𝓝[≠] (0 : ℂ), AnalyticAt ℂ R q :=
      mem_nhdsWithin_of_mem_nhds hR.eventually_analyticAt
    filter_upwards [(tendsto_qParam N).eventually (h1.and (h2.and (h3.and (h4.and h5))))]
      with τ hτ
    obtain ⟨hbq, heq, hfq, hπq, hRq⟩ := hτ
    have hbτ : (b : ℍ → ℂ) (δ • τ) ≠ 0 := by
      have := cf_qParam N (precomp_mem N δ b.2) τ
      rw [precomp_apply] at this
      rwa [← this]
    have heτ : (e : ℍ → ℂ) (δ • τ) ≠ 0 := by
      have := cf_qParam N (precomp_mem N δ e.2) τ
      rw [precomp_apply] at this
      rwa [← this]
    rw [slash_apply_eq N δ b.2 c.2 e.2 hid τ hbτ heτ]

    have hΦq : (a : ℍ → ℂ) (δ • τ) / (b : ℍ → ℂ) (δ • τ) = Φ (𝕢 N τ) := by
      rw [← hfq]
      have ha' := cf_qParam N (precomp_mem N δ a.2) τ
      have hb' := cf_qParam N (precomp_mem N δ b.2) τ
      rw [precomp_apply] at ha' hb'
      simp only [hrf, cfδ]
      rw [ha', hb']

    have hRq' : deriv (fun z => up (precomp δ (c : ℍ → ℂ)) z / up (precomp δ (e : ℍ → ℂ)) z) τ =
        deriv R (𝕢 N τ) * (𝕢 N τ * κ) := by
      have hE1 : (fun z => up (precomp δ (c : ℍ → ℂ)) z / up (precomp δ (e : ℍ → ℂ)) z)
          =ᶠ[𝓝 (τ : ℂ)] ((fun q => cfδ N δ (c : ℍ → ℂ) q / cfδ N δ (e : ℍ → ℂ) q) ∘ 𝕢 N) :=
        Filter.eventuallyEq_of_mem (isOpen_𝕌.mem_nhds (coe_mem_𝕌 τ))
          (quot_eq_comp_qParam N δ c.2 e.2)
      have hE2 : ((fun q => cfδ N δ (c : ℍ → ℂ) q / cfδ N δ (e : ℍ → ℂ) q) ∘ 𝕢 N)
          =ᶠ[𝓝 (τ : ℂ)] (R ∘ 𝕢 N) :=
        (Periodic.continuous_qParam.continuousAt.tendsto.eventually hπq).mono
          fun z hz => by
            simp only [comp_apply]
            rw [← hz, hrπ]
      rw [(hE1.trans hE2).deriv_eq]
      exact (hRq.differentiableAt.hasDerivAt.comp (τ : ℂ) (hasDerivAt_qParam N τ)).deriv
    rw [hΦq, hRq']

  have hH0 : Tendsto H (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    have hcont : ContinuousAt H 0 :=
      hΦ.continuousAt.mul (hR.deriv.continuousAt.mul (continuousAt_id.mul continuousAt_const))
    have := hcont.tendsto
    simp only [hH, mul_zero, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds

  exact ((hH0.comp (tendsto_qParam N)).congr' (hev.mono fun τ hτ => hτ.symm) :)


end IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspVanishing
