/-
Weierstrass values separate points up to lattice translation and sign.
The analytic ODE preliminary lemmas are adapted from the actual uniformization
proof of TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a;
its exact source is retained in verification/resume-work/abel/upstream.
The separation proof below uses local analytic ODE uniqueness and comparison
of poles, without assuming elliptic curve uniformization.
-/
module

public import IntervalsTuran.OriginalProof.Section2.WeierstrassLatticeInvariants
public import Mathlib.Analysis.Calculus.Deriv.Shift

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Complex Filter Topology Set
open scoped PeriodPair

namespace PeriodPair.ValueSeparation

variable (L : PeriodPair)

lemma kw_countable_lattice : (L.lattice : Set ℂ).Countable := by
  refine (Set.countable_range fun p : ℤ × ℤ => (p.1 : ℂ) * L.ω₁ + (p.2 : ℂ) * L.ω₂).mono ?_
  intro z hz
  obtain ⟨m, n, h⟩ := mem_lattice.mp hz
  exact ⟨(m, n), h⟩


lemma kw_isPreconnected_compl_lattice : IsPreconnected (L.lattice : Set ℂ)ᶜ := by
  have hrank : 1 < Module.rank ℝ ℂ := by simp [Complex.rank_real_complex]
  have hpath : IsPathConnected (L.lattice : Set ℂ)ᶜ :=
    (kw_countable_lattice L).isPathConnected_compl_of_one_lt_rank hrank
  exact IsConnected.isPreconnected (IsPathConnected.isConnected hpath)


lemma kw_compl_lattice_mem_nhdsNE_zero : (L.lattice : Set ℂ)ᶜ ∈ 𝓝[≠] (0 : ℂ) := by
  have hcl : IsClosed ((L.lattice : Set ℂ) \ {0}) :=
    L.isClosed_of_subset_lattice diff_subset
  have hopen : ((L.lattice : Set ℂ) \ {0})ᶜ ∈ 𝓝 (0 : ℂ) :=
    hcl.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds hopen, self_mem_nhdsWithin] with z hz hzne hzL
  exact hz ⟨hzL, hzne⟩


lemma kw_weierstrassP_not_eventually_const {c : ℂ} (hc : c ∉ L.lattice) (e : ℂ) :
    ¬ ℘[L] =ᶠ[𝓝 c] fun _ => e := by
  intro hconst

  have hEq : Set.EqOn ℘[L] (fun _ => e) (L.lattice : Set ℂ)ᶜ :=
    L.analyticOnNhd_weierstrassP.eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_const (kw_isPreconnected_compl_lattice L) hc hconst

  have htend_e : Tendsto ℘[L] (𝓝[≠] 0) (𝓝 e) :=
    Tendsto.congr' (eventually_of_mem (kw_compl_lattice_mem_nhdsNE_zero L)
      fun z hz => (hEq hz).symm) tendsto_const_nhds

  have htend_top : Tendsto ℘[L] (𝓝[≠] 0) (Bornology.cobounded ℂ) := by
    refine tendsto_cobounded_of_meromorphicOrderAt_neg ?_
    simp only [L.order_weierstrassP 0 (zero_mem _)]
    decide

  have habs : Tendsto (‖℘[L] ·‖) (𝓝[≠] 0) atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr htend_top
  have hbdd : Tendsto (‖℘[L] ·‖) (𝓝[≠] 0) (𝓝 ‖e‖) :=
    (continuous_norm.tendsto e).comp htend_e
  exact not_tendsto_nhds_of_tendsto_atTop habs ‖e‖ hbdd


lemma kw_analyticOrderAt_weierstrassP_sub_self_ne_top {c : ℂ} (hc : c ∉ L.lattice) :
    analyticOrderAt (fun z => ℘[L] z - ℘[L] c) c ≠ ⊤ := by
  rw [Ne, analyticOrderAt_eq_top]
  exact fun h => (kw_weierstrassP_not_eventually_const L) hc (℘[L] c)
    (h.mono fun z hz => sub_eq_zero.mp hz)


lemma kw_analyticOrderAt_derivWeierstrassP {c : ℂ} (hc : c ∉ L.lattice) :
    analyticOrderAt ℘'[L] c + 1 = analyticOrderAt (fun z => ℘[L] z - ℘[L] c) c := by
  have hP : AnalyticAt ℂ ℘[L] c := L.analyticOnNhd_weierstrassP c hc
  simpa [L.deriv_weierstrassP] using hP.analyticOrderAt_deriv_add_one



lemma kw_exists_derivWeierstrassP_ne_zero :
    ∃ c, c ∉ L.lattice ∧ ℘'[L] c ≠ 0 := by
  by_contra! h

  have h0 : ℘'[L] =ᶠ[𝓝 (L.ω₁ / 2)] fun _ => 0 :=
    eventually_of_mem (L.isClosed_lattice.isOpen_compl.mem_nhds L.ω₁_div_two_notMem_lattice)
      fun u hu => h u hu
  have hord_top : analyticOrderAt ℘'[L] (L.ω₁ / 2) = ⊤ := analyticOrderAt_eq_top.mpr h0

  have hfin := (kw_analyticOrderAt_weierstrassP_sub_self_ne_top L) L.ω₁_div_two_notMem_lattice
  rw [← (kw_analyticOrderAt_derivWeierstrassP L) L.ω₁_div_two_notMem_lattice, hord_top,
    top_add] at hfin
  exact hfin rfl


lemma kw_two_mul_deriv_derivWeierstrassP_mul {z : ℂ} (hz : z ∉ L.lattice) :
    2 * ℘'[L] z * deriv ℘'[L] z = (12 * ℘[L] z ^ 2 - L.g₂) * ℘'[L] z := by
  have hP : DifferentiableAt ℂ ℘[L] z := (L.analyticOnNhd_weierstrassP z hz).differentiableAt
  have hP' : DifferentiableAt ℂ ℘'[L] z := (L.analyticOnNhd_derivWeierstrassP z hz).differentiableAt

  have hEq : (fun u => ℘'[L] u ^ 2) =ᶠ[𝓝 z]
      fun u => 4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃ := by
    filter_upwards [L.isClosed_lattice.isOpen_compl.mem_nhds hz] with u hu
    exact L.derivWeierstrassP_sq u hu
  have hD := hEq.deriv_eq

  have hdP : HasDerivAt ℘[L] (℘'[L] z) z := L.deriv_weierstrassP ▸ hP.hasDerivAt
  have hL : HasDerivAt (fun u => ℘'[L] u ^ 2) (2 * ℘'[L] z * deriv ℘'[L] z) z :=
    (hP'.hasDerivAt.pow 2).congr_deriv (by ring)
  have hR' : HasDerivAt (fun u => 4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃)
      (4 * (3 * ℘[L] z ^ 2 * ℘'[L] z) - L.g₂ * ℘'[L] z - 0) z :=
    (((hdP.pow 3).const_mul 4).sub (hdP.const_mul L.g₂)).sub (hasDerivAt_const z _)
  have hR : HasDerivAt (fun u => 4 * ℘[L] u ^ 3 - L.g₂ * ℘[L] u - L.g₃)
      ((12 * ℘[L] z ^ 2 - L.g₂) * ℘'[L] z) z := hR'.congr_deriv (by ring)
  rw [hL.deriv, hR.deriv] at hD
  exact hD


lemma kw_deriv_derivWeierstrassP {z : ℂ} (hz : z ∉ L.lattice) :
    deriv ℘'[L] z = 6 * ℘[L] z ^ 2 - L.g₂ / 2 := by

  have hAnL : AnalyticOnNhd ℂ (deriv ℘'[L]) (L.lattice : Set ℂ)ᶜ :=
    fun u hu => (L.analyticOnNhd_derivWeierstrassP u hu).deriv
  have hAnR : AnalyticOnNhd ℂ (fun u => 6 * ℘[L] u ^ 2 - L.g₂ / 2) (L.lattice : Set ℂ)ᶜ :=
    fun u hu => (analyticAt_const.mul ((L.analyticOnNhd_weierstrassP u hu).pow 2)).sub
      analyticAt_const

  obtain ⟨c, hc, hP'c⟩ := (kw_exists_derivWeierstrassP_ne_zero L)
  have hAgree : deriv ℘'[L] =ᶠ[𝓝 c] fun u => 6 * ℘[L] u ^ 2 - L.g₂ / 2 := by
    have hP'cont : ContinuousAt ℘'[L] c :=
      (L.analyticOnNhd_derivWeierstrassP c hc).continuousAt
    have hne_nhd : ∀ᶠ u in 𝓝 c, ℘'[L] u ≠ 0 := hP'cont.eventually_ne hP'c
    filter_upwards [hne_nhd, L.isClosed_lattice.isOpen_compl.mem_nhds hc] with u hu_ne hu_mem
    have hmul := (kw_two_mul_deriv_derivWeierstrassP_mul L) hu_mem
    refine mul_left_cancel₀ (a := 2 * ℘'[L] u) (mul_ne_zero two_ne_zero hu_ne) ?_
    calc 2 * ℘'[L] u * deriv ℘'[L] u = (12 * ℘[L] u ^ 2 - L.g₂) * ℘'[L] u := hmul
      _ = 2 * ℘'[L] u * (6 * ℘[L] u ^ 2 - L.g₂ / 2) := by ring

  exact hAnL.eqOn_of_preconnected_of_eventuallyEq hAnR (kw_isPreconnected_compl_lattice L)
    hc hAgree hz



/-- Local uniqueness for a homogeneous second-order analytic equation. -/
lemma eventually_zero_of_deriv2_eq_mul {f q : ℂ → ℂ} {c : ℂ}
    (hf : AnalyticAt ℂ f c) (hq : AnalyticAt ℂ q c)
    (h0 : f c = 0) (h1 : deriv f c = 0)
    (hode : deriv (deriv f) =ᶠ[𝓝 c] fun z => q z * f z) :
    f =ᶠ[𝓝 c] fun _ => 0 := by
  apply analyticOrderAt_eq_top.mp
  by_contra hfin
  have hd1 : analyticOrderAt (deriv f) c + 1 = analyticOrderAt f c := by
    simpa only [h0, sub_zero] using hf.analyticOrderAt_deriv_add_one
  have hd2 : analyticOrderAt (deriv (deriv f)) c + 1 = analyticOrderAt (deriv f) c := by
    simpa only [h1, sub_zero] using hf.deriv.analyticOrderAt_deriv_add_one
  have hdne : analyticOrderAt (deriv f) c ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hd1
    exact hfin hd1.symm
  have hord : analyticOrderAt (deriv (deriv f)) c =
      analyticOrderAt q c + analyticOrderAt f c :=
    (analyticOrderAt_congr hode).trans (analyticOrderAt_mul hq hf)
  have hle : analyticOrderAt f c ≤ analyticOrderAt (deriv (deriv f)) c := by
    rw [hord]
    exact le_add_of_nonneg_left (by positivity)
  have hle' : analyticOrderAt (deriv (deriv f)) c ≤ analyticOrderAt (deriv f) c := by
    rw [← hd2]
    exact le_add_of_nonneg_right (by simp)
  have hlt : analyticOrderAt (deriv f) c < analyticOrderAt f c := by
    rw [← hd1, add_comm]
    exact ENat.lt_add_left hdne zero_lt_one
  exact (not_lt_of_ge (hle.trans hle')) hlt

lemma shift_eventuallyEq_of_value_deriv_eq {a b : ℂ}
    (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hv : ℘[L] a = ℘[L] b) (hd : ℘'[L] a = ℘'[L] b) :
    (fun z => ℘[L] (z + a)) =ᶠ[𝓝 (0 : ℂ)] fun z => ℘[L] (z + b) := by
  let F : ℂ → ℂ := fun z => ℘[L] (z + a) - ℘[L] (z + b)
  let Q : ℂ → ℂ := fun z => 6 * (℘[L] (z + a) + ℘[L] (z + b))
  have ha0 : AnalyticAt ℂ (fun z => ℘[L] (z + a)) 0 := by
    exact (L.analyticOnNhd_weierstrassP a ha).comp_of_eq
      (f := fun z : ℂ => z + a) (x := 0) (by fun_prop) (by simp)
  have hb0 : AnalyticAt ℂ (fun z => ℘[L] (z + b)) 0 := by
    exact (L.analyticOnNhd_weierstrassP b hb).comp_of_eq
      (f := fun z : ℂ => z + b) (x := 0) (by fun_prop) (by simp)
  have hF : AnalyticAt ℂ F 0 := ha0.sub hb0
  have hQ : AnalyticAt ℂ Q 0 := analyticAt_const.mul (ha0.add hb0)
  have hU : ∀ᶠ z in 𝓝 (0 : ℂ), z + a ∉ L.lattice ∧ z + b ∉ L.lattice := by
    have hA : IsOpen {z : ℂ | z + a ∉ L.lattice} :=
      L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add_const a)
    have hB : IsOpen {z : ℂ | z + b ∉ L.lattice} :=
      L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add_const b)
    filter_upwards [hA.mem_nhds (show (0 : ℂ) + a ∉ L.lattice by simpa using ha),
      hB.mem_nhds (show (0 : ℂ) + b ∉ L.lattice by simpa using hb)] with z hzA hzB
    exact ⟨hzA, hzB⟩
  have hfirst : deriv F =ᶠ[𝓝 (0 : ℂ)]
      fun z => ℘'[L] (z + a) - ℘'[L] (z + b) := by
    filter_upwards [hU] with z hz
    have hA : DifferentiableAt ℂ (fun w => ℘[L] (w + a)) z :=
      (L.analyticOnNhd_weierstrassP (z + a) hz.1).differentiableAt.comp (f := fun w : ℂ => w + a) z (by fun_prop)
    have hB : DifferentiableAt ℂ (fun w => ℘[L] (w + b)) z :=
      (L.analyticOnNhd_weierstrassP (z + b) hz.2).differentiableAt.comp (f := fun w : ℂ => w + b) z (by fun_prop)
    change deriv (fun w => ℘[L] (w + a) - ℘[L] (w + b)) z = _
    rw [deriv_fun_sub hA hB, deriv_comp_add_const, deriv_comp_add_const, L.deriv_weierstrassP]
  have hsecond : deriv (deriv F) =ᶠ[𝓝 (0 : ℂ)] fun z => Q z * F z := by
    filter_upwards [hfirst.deriv, hU] with z hz hU0
    have hA : DifferentiableAt ℂ (fun w => ℘'[L] (w + a)) z :=
      (L.analyticOnNhd_derivWeierstrassP (z + a) hU0.1).differentiableAt.comp (f := fun w : ℂ => w + a) z (by fun_prop)
    have hB : DifferentiableAt ℂ (fun w => ℘'[L] (w + b)) z :=
      (L.analyticOnNhd_derivWeierstrassP (z + b) hU0.2).differentiableAt.comp (f := fun w : ℂ => w + b) z (by fun_prop)
    rw [hz, deriv_fun_sub hA hB, deriv_comp_add_const, deriv_comp_add_const,
      kw_deriv_derivWeierstrassP L hU0.1, kw_deriv_derivWeierstrassP L hU0.2]
    dsimp [Q, F]
    ring
  have hzero : F =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 :=
    eventually_zero_of_deriv2_eq_mul hF hQ (by simp [F, hv])
      (by simpa [hd] using hfirst.self_of_nhds) hsecond
  exact hzero.mono fun z hz => sub_eq_zero.mp hz

lemma sub_mem_lattice_of_value_deriv_eq {a b : ℂ}
    (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hv : ℘[L] a = ℘[L] b) (hd : ℘'[L] a = ℘'[L] b) :
    a - b ∈ L.lattice := by
  let U : Set ℂ := {z | z + a ∉ L.lattice ∧ z + b ∉ L.lattice}
  have hA : AnalyticOnNhd ℂ (fun z => ℘[L] (z + a)) U := by
    intro z hz
    exact (L.analyticOnNhd_weierstrassP (z + a) hz.1).comp
      (f := fun w : ℂ => w + a) (x := z) (by fun_prop)
  have hB : AnalyticOnNhd ℂ (fun z => ℘[L] (z + b)) U := by
    intro z hz
    exact (L.analyticOnNhd_weierstrassP (z + b) hz.2).comp
      (f := fun w : ℂ => w + b) (x := z) (by fun_prop)
  have hUpre : IsPreconnected U := by
    have hcount : ((fun z : ℂ => z + a) ⁻¹' (L.lattice : Set ℂ) ∪
        (fun z : ℂ => z + b) ⁻¹' (L.lattice : Set ℂ)).Countable :=
      (kw_countable_lattice L |>.preimage (add_left_injective a)).union
        (kw_countable_lattice L |>.preimage (add_left_injective b))
    have := hcount.isConnected_compl_of_one_lt_rank (by simp : 1 < Module.rank ℝ ℂ)
    convert this.isPreconnected using 1
    ext z
    simp [U]
  have hEq : Set.EqOn (fun z => ℘[L] (z + a)) (fun z => ℘[L] (z + b)) U :=
    hA.eqOn_of_preconnected_of_eventuallyEq hB hUpre (by simpa [U] using And.intro ha hb)
      (shift_eventuallyEq_of_value_deriv_eq L ha hb hv hd)
  by_contra hab
  have hba : -a + b ∉ L.lattice := by
    intro h
    apply hab
    simpa only [neg_add_rev, neg_neg, sub_eq_add_neg, add_comm] using neg_mem h
  have hshift : Tendsto (fun z : ℂ => z + a) (𝓝 (-a)) (𝓝 0) := by
    simpa using (continuous_id.add_const a).tendsto (-a)
  have hnearA : ∀ᶠ z in 𝓝 (-a), z + a ∉ (L.lattice : Set ℂ) \ {0} :=
    hshift.eventually (L.compl_lattice_sdiff_singleton_mem_nhds 0)
  have hnearB : ∀ᶠ z in 𝓝 (-a), z + b ∉ L.lattice :=
    (L.isClosed_lattice.isOpen_compl.preimage (continuous_id.add_const b)).mem_nhds hba
  have hnearU : ∀ᶠ z in 𝓝[≠] (-a), z ∈ U := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds hnearA,
      mem_nhdsWithin_of_mem_nhds hnearB, self_mem_nhdsWithin] with z hzA hzB hzne
    refine ⟨?_, hzB⟩
    intro hzL
    apply hzA
    refine ⟨hzL, ?_⟩
    exact fun h => hzne (add_eq_zero_iff_eq_neg.mp h)
  have hfeq : (fun z => ℘[L] (z + a)) =ᶠ[𝓝[≠] (-a)] fun z => ℘[L] (z + b) :=
    hnearU.mono fun z hz => hEq hz
  have hPole : meromorphicOrderAt (fun z => ℘[L] (z + a)) (-a) = -2 := by
    rw [meromorphicOrderAt_fun_comp_add_const_eq_meromorphicOrderAt]
    simpa using L.order_weierstrassP 0 (zero_mem _)
  have hHol : AnalyticAt ℂ (fun z => ℘[L] (z + b)) (-a) :=
    (L.analyticOnNhd_weierstrassP (-a + b) hba).comp
      (f := fun w : ℂ => w + b) (x := -a) (by fun_prop)
  have hNonneg := hHol.meromorphicOrderAt_nonneg
  rw [← meromorphicOrderAt_congr hfeq, hPole] at hNonneg
  exact absurd hNonneg (by decide)

end PeriodPair.ValueSeparation

/-- Equality of finite Weierstrass values gives equality up to lattice and sign. -/
theorem PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq
    (L : PeriodPair) {a b : ℂ} (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (h : L.weierstrassP a = L.weierstrassP b) :
    a - b ∈ L.lattice ∨ a + b ∈ L.lattice := by
  have hsq : L.derivWeierstrassP a ^ 2 = L.derivWeierstrassP b ^ 2 := by
    rw [L.derivWeierstrassP_sq a ha, L.derivWeierstrassP_sq b hb, h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hd | hd
  · exact Or.inl (PeriodPair.ValueSeparation.sub_mem_lattice_of_value_deriv_eq L ha hb h hd)
  · right
    have hnb : -b ∉ L.lattice := by simpa using hb
    have hv : L.weierstrassP a = L.weierstrassP (-b) := by rw [L.weierstrassP_neg, h]
    have hd' : L.derivWeierstrassP a = L.derivWeierstrassP (-b) := by
      rw [L.derivWeierstrassP_neg, hd]
    simpa using PeriodPair.ValueSeparation.sub_mem_lattice_of_value_deriv_eq L ha hnb hv hd'

end
