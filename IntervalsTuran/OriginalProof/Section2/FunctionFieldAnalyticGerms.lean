/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a, original HolDiff germ construction.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldMeromorphicRealization
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDifferentialCoordinates
public import Mathlib.Order.Filter.Germ.Basic

/-! # Analytic germ realization of native differentials
The actual Fricke fraction field acts on codiscrete analytic germs through its
already constructed meromorphic realization. Differentiation defines a genuine
complex derivation, hence a linear map from its native Kähler differentials.
-/
@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldAnalyticGerms
open UpperHalfPlane Filter Topology Function KaehlerDifferential
open LevelNFunctionRing LevelNFunctionField FunctionFieldMeromorphicRealization
open scoped Manifold LevelNFunctionField FunctionFieldMeromorphicRealization
variable (N : ℕ) [NeZero N]

theorem eventually_eventuallyEq_nhds {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[𝓝[≠] τ] g) :
    ∀ᶠ z in 𝓝[≠] τ, f =ᶠ[𝓝 z] g := by
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at h
  rw [eventually_nhdsWithin_iff]
  filter_upwards [h.eventually_nhds] with z hz hzτ
  filter_upwards [hz, eventually_ne_nhds (Set.mem_compl_singleton_iff.mp hzτ)] with w hw hwτ
  exact hw (Set.mem_compl_singleton_iff.mpr hwτ)

theorem deriv_eventuallyEq_nhdsNE {f g : ℂ → ℂ} {τ : ℂ} (h : f =ᶠ[𝓝[≠] τ] g) :
    deriv f =ᶠ[𝓝[≠] τ] deriv g :=
  (eventually_eventuallyEq_nhds h).mono fun _ hz => hz.deriv_eq

theorem eventually_eventuallyEq_nhds_of_𝓕 {f g : ℂ → ℂ} (h : f =ᶠ[𝓕] g) :
    ∀ᶠ z in 𝓕, f =ᶠ[𝓝 z] g := by
  have h' := h
  rw [Filter.EventuallyEq] at h'
  filter_upwards [h', 𝕌_mem_𝓕] with z hz hzU
  have hne : f =ᶠ[𝓝[≠] z] g := eventuallyEq_𝓕_iff.mp h z hzU
  rw [Filter.EventuallyEq, eventually_nhdsWithin_iff] at hne
  filter_upwards [hne] with w hw
  by_cases hwz : w = z
  · rw [hwz]; exact hz
  · exact hw hwz

theorem deriv_eventuallyEq_𝓕 {f g : ℂ → ℂ} (h : f =ᶠ[𝓕] g) : deriv f =ᶠ[𝓕] deriv g :=
  (eventually_eventuallyEq_nhds_of_𝓕 h).mono fun _ hz => hz.deriv_eq


@[nolint unusedArguments]
def Gm (_N : ℕ) : Type := Filter.Germ 𝓕 ℂ

scoped instance instCommRingGm : CommRing (Gm N) := inferInstanceAs (CommRing (Filter.Germ 𝓕 ℂ))

def germ (f : ℂ → ℂ) : Gm N := ((f : Filter.Germ 𝓕 ℂ) : Gm N)

theorem germ_eq_iff {f g : ℂ → ℂ} : germ N f = germ N g ↔ f =ᶠ[𝓕] g := Filter.Germ.coe_eq

theorem germ_mul (f g : ℂ → ℂ) : germ N (fun z => f z * g z) = germ N f * germ N g := rfl

theorem germ_mul' (f g : ℂ → ℂ) : germ N (f * g) = germ N f * germ N g := rfl

theorem germ_add (f g : ℂ → ℂ) : germ N (fun z => f z + g z) = germ N f + germ N g := rfl

theorem germ_add' (f g : ℂ → ℂ) : germ N (f + g) = germ N f + germ N g := rfl

theorem germ_zero : germ N (fun _ => (0 : ℂ)) = 0 := rfl

theorem germ_zero' : germ N (0 : ℂ → ℂ) = 0 := rfl

theorem germ_one : germ N (fun _ => (1 : ℂ)) = 1 := rfl

theorem germ_surjective (m : Gm N) : ∃ f : ℂ → ℂ, germ N f = m := by
  induction m using Filter.Germ.inductionOn with
  | h f => exact ⟨f, rfl⟩

def φ : (FunctionField N) →+* Gm N where
  toFun k := germ N (real N k)
  map_one' := by
    rw [← germ_one, germ_eq_iff]
    have h := real_const N 1
    rwa [map_one] at h
  map_mul' x y := by
    rw [← germ_mul, germ_eq_iff]
    exact real_mul N x y
  map_zero' := by
    rw [← germ_zero, germ_eq_iff]
    have h := real_const N 0
    rwa [map_zero] at h
  map_add' x y := by
    rw [← germ_add, germ_eq_iff]
    exact real_add N x y

theorem φ_apply (k : (FunctionField N)) : φ N k = germ N (real N k) := rfl

scoped instance algebraK : Algebra (FunctionField N) (Gm N) := (φ N).toAlgebra

scoped instance algebraC : Algebra ℂ (Gm N) := ((φ N).comp (algebraMap ℂ (FunctionField N))).toAlgebra

scoped instance isScalarTower : IsScalarTower ℂ (FunctionField N) (Gm N) :=
  IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem smul_def_K (y : (FunctionField N)) (m : Gm N) : y • m = germ N (real N y) * m := rfl

theorem smul_def_C (c : ℂ) (m : Gm N) : c • m = germ N (real N (algebraMap ℂ (FunctionField N) c)) * m := rfl

theorem smul_germ_C (c : ℂ) (f : ℂ → ℂ) : c • germ N f = germ N (fun z => c * f z) := by
  rw [smul_def_C, ← germ_mul, germ_eq_iff]
  filter_upwards [real_const N c] with z hz
  rw [hz]

def δ : Derivation ℂ (FunctionField N) (Gm N) where
  toFun y := germ N (deriv (real N y))
  map_add' x y := by
    rw [← germ_add, germ_eq_iff]
    filter_upwards [deriv_eventuallyEq_𝓕 (real_add N x y),
      eventually_differentiableAt_real N x, eventually_differentiableAt_real N y]
      with z hz hx hy
    rw [hz, deriv_fun_add hx hy]
  map_smul' c x := by
    simp only [RingHom.id_apply]
    rw [smul_def_C, ← germ_mul, germ_eq_iff]
    have h1 : real N (c • x) =ᶠ[𝓕] fun z => c * real N x z := by
      rw [Algebra.smul_def]
      filter_upwards [real_mul N (algebraMap ℂ (FunctionField N) c) x, real_const N c] with z hz hc
      rw [hz, hc]
    filter_upwards [deriv_eventuallyEq_𝓕 h1, real_const N c] with z h1 h2
    rw [h1, h2, deriv_const_mul_field]
  map_one_eq_zero' := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [← germ_zero, germ_eq_iff]
    have h1 := real_const N 1
    rw [map_one] at h1
    filter_upwards [deriv_eventuallyEq_𝓕 h1] with z hz
    rw [hz, deriv_const]
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [smul_def_K, smul_def_K, ← germ_mul, ← germ_mul, ← germ_add, germ_eq_iff]
    filter_upwards [deriv_eventuallyEq_𝓕 (real_mul N x y),
      eventually_differentiableAt_real N x, eventually_differentiableAt_real N y]
      with z hz hx hy
    rw [hz, deriv_fun_mul hx hy]
    ring

theorem δ_apply (y : (FunctionField N)) : δ N y = germ N (deriv (real N y)) := rfl

def Φ₀ : Ω[(FunctionField N)⁄ℂ] →ₗ[(FunctionField N)] Gm N := (δ N).liftKaehlerDifferential

theorem Φ₀_smul_D (f π : (FunctionField N)) :
    Φ₀ N (f • KaehlerDifferential.D ℂ (FunctionField N) π) =
      germ N (fun z => real N f z * deriv (real N π) z) := by
  rw [Φ₀, map_smul, Derivation.liftKaehlerDifferential_comp_D, δ_apply, smul_def_K, ← germ_mul]

theorem Φ₀_smul_C (c : ℂ) (ω : Ω[(FunctionField N)⁄ℂ]) : Φ₀ N (c • ω) = c • Φ₀ N ω := by
  rw [← IsScalarTower.algebraMap_smul (FunctionField N) c ω, map_smul, IsScalarTower.algebraMap_smul]


end IntervalsTuran.OriginalProof.Section2.FunctionFieldAnalyticGerms
