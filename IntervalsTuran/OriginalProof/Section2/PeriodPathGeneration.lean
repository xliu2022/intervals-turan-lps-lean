/-
Copyright 2026 Anthropic, PBC. See the TianyiPeriods notices.
Adaptation and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The Jacobi inversion argument adapts TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a. The original integral FTC and the
finite dimensionality deduction are reused from the checked project.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ActualPeriodSpace
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Additive generation by genuine path integrals

For every finite-index subgroup of SL₂(ℤ), the original weight-two period
integrals between points of the upper half-plane generate the entire complex
dual as an additive group. This is algebraic generation by finite integer sums.
The proof constructs a finite evaluation frame and applies the strict inverse
function theorem to a finite sum of primitive values.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.PeriodPathGeneration

open UpperHalfPlane Topology
open scoped MatrixGroups

theorem addSubgroup_eq_top_of_nonempty_interior
    {G : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [ConnectedSpace G] (H : AddSubgroup G)
    (hne : (interior (H : Set G)).Nonempty) :
    H = ⊤ := by
  obtain ⟨a, ha⟩ := hne
  have hopen : IsOpen (H : Set G) :=
    H.isOpen_of_mem_nhds (mem_interior_iff_mem_nhds.mp ha)
  have hclosed : IsClosed (H : Set G) := H.isClosed_of_isOpen hopen
  have huniv : (H : Set G) = Set.univ :=
    IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, H.zero_mem⟩
  exact SetLike.coe_injective (huniv.trans (AddSubgroup.coe_top).symm)


section Prim

variable (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]

noncomputable def prim (f : CuspForm Γ 2) : ℍ → ℂ :=
  (ModularCurve.exists_hasEquivariantPrimitiveOf Γ f).choose

theorem hasDerivAt_prim (f : CuspForm Γ 2) (τ : ℍ) :
    HasDerivAt (prim Γ f ∘ ofComplex) (f τ) (τ : ℂ) :=
  (ModularCurve.exists_hasEquivariantPrimitiveOf Γ f).choose_spec.1 τ

theorem periodAlongOf_eq_prim_sub (τ₀ τ₁ : ℍ) (f : CuspForm Γ 2) :
    ModularCurve.periodAlongOf Γ τ₀ τ₁ f = prim Γ f τ₁ - prim Γ f τ₀ :=
  P2MW.S_ModularCurve_periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf.ModularCurve.PeriodFTCOf.periodAlongOf_eq_sub
    Γ f (hasDerivAt_prim Γ f) τ₀ τ₁

theorem hasStrictDerivAt_prim (f : CuspForm Γ 2) (τ : ℍ) :
    HasStrictDerivAt (prim Γ f ∘ ofComplex) (f τ) (τ : ℂ) := by
  have hd : DifferentiableOn ℂ (prim Γ f ∘ ofComplex) {z : ℂ | 0 < z.im} := fun z hz =>
    (hasDerivAt_prim Γ f ⟨z, hz⟩).differentiableAt.differentiableWithinAt
  have han : AnalyticAt ℂ (prim Γ f ∘ ofComplex) (τ : ℂ) :=
    hd.analyticAt (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos)
  have h := han.hasStrictDerivAt
  rwa [(hasDerivAt_prim Γ f τ).deriv] at h

end Prim

section Frame

variable (Γ : Subgroup SL(2, ℤ))

noncomputable def ev (τ : ℍ) : Module.Dual ℂ (CuspForm Γ 2) where
  toFun f := f τ
  map_add' f g := by simp
  map_smul' c f := by simp

@[scoped simp] theorem ev_apply (τ : ℍ) (f : CuspForm Γ 2) :
    ev Γ τ f = f τ := rfl

variable [Γ.FiniteIndex]

theorem finiteDimensional : FiniteDimensional ℂ (CuspForm Γ 2) :=
  ActualPeriodSpace.cuspFiniteDimensional Γ

theorem span_range_ev : Submodule.span ℂ (Set.range (ev Γ)) = ⊤ := by
  have := finiteDimensional Γ
  apply Submodule.span_eq_top_of_ne_zero
  intro f hf
  by_contra! h
  apply hf
  exact CuspForm.ext fun τ => by simpa using h (ev Γ τ) ⟨τ, rfl⟩

theorem exists_frame :
    ∃ (κ : Type) (_ : Fintype κ) (pt : κ → ℍ)
      (vec : κ → CuspForm Γ 2),
      (∀ j, vec j (pt j) = 1) ∧
      (∀ j k, k ≠ j → vec j (pt k) = 0) ∧
      ∀ φ : Module.Dual ℂ (CuspForm Γ 2),
        (∀ j, φ (vec j) = 0) → φ = 0 := by
  classical
  have := finiteDimensional Γ
  obtain ⟨κ, a, -, hspan, hli⟩ := exists_linearIndependent' ℂ (ev Γ)
  rw [span_range_ev] at hspan
  have : Finite κ := hli.finite
  let : Fintype κ := Fintype.ofFinite κ
  let β : Module.Basis κ ℂ (Module.Dual ℂ (CuspForm Γ 2)) :=
    Module.Basis.mk hli (by rw [hspan])
  have hβ : ∀ k, β k = ev Γ (a k) := fun k => by simp [β]
  let e := Module.evalEquiv ℂ (CuspForm Γ 2)
  let vec : κ → CuspForm Γ 2 := fun j => e.symm (β.dualBasis j)
  have hvec : ∀ j k, (vec j) (a k) = if k = j then 1 else 0 := by
    intro j k
    have h1 : (vec j) (a k) = β k (vec j) := by rw [hβ]; rfl
    rw [h1]
    simp only [vec, e, Module.apply_evalEquiv_symm_apply, Module.Basis.dualBasis_apply_self]
  refine ⟨κ, inferInstance, a, vec, fun j => by simp [hvec], fun j k hkj => by simp [hvec, hkj], ?_⟩
  intro φ hφ
  let bV : Module.Basis κ ℂ (CuspForm Γ 2) := β.dualBasis.map e.symm
  have hbV : ∀ j, bV j = vec j := fun j => by simp [bV, vec]
  exact bV.ext fun j => by rw [hbV j, hφ j, LinearMap.zero_apply]

end Frame

theorem addSubgroupClosure_range_periodAlongOf_eq_top (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] :
    AddSubgroup.closure
        (Set.range fun p : UpperHalfPlane × UpperHalfPlane =>
          ModularCurve.periodAlongOf Γ p.1 p.2) =
      (⊤ : AddSubgroup (Module.Dual ℂ (CuspForm Γ 2))) := by
  classical
  obtain ⟨κ, _, pt, vec, hδ1, hδ0, hext⟩ := exists_frame Γ
  set H := AddSubgroup.closure
        (Set.range fun p : UpperHalfPlane × UpperHalfPlane =>
          ModularCurve.periodAlongOf Γ p.1 p.2) with hH

  let T : Module.Dual ℂ (CuspForm Γ 2) →+ (κ → ℂ) :=
    { toFun := fun φ j => φ (vec j)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hT : ∀ φ j, T φ j = φ (vec j) := fun _ _ => rfl
  have hTinj : Function.Injective T := by
    intro φ ψ h
    have h0 : ∀ j, (φ - ψ) (vec j) = 0 := fun j => by
      have := congr_fun h j
      rw [hT, hT] at this
      rw [LinearMap.sub_apply, this, sub_self]
    exact sub_eq_zero.mp (hext _ h0)

  let G : (κ → ℂ) → (κ → ℂ) := fun z => T (∑ k, ModularCurve.periodAlongOf Γ I (ofComplex (z k)))
  have hGmem : ∀ z, G z ∈ H.map T := fun z =>
    AddSubgroup.mem_map.mpr ⟨_, AddSubgroup.sum_mem _ (fun k _ =>
      AddSubgroup.subset_closure ⟨(I, ofComplex (z k)), rfl⟩), rfl⟩
  have hGj : ∀ z j, G z j = ∑ k, ((prim Γ (vec j) ∘ ofComplex) (z k) - prim Γ (vec j) I) := by
    intro z j
    change (∑ k, ModularCurve.periodAlongOf Γ I (ofComplex (z k))) (vec j) = _
    rw [LinearMap.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [periodAlongOf_eq_prim_sub]
    rfl
  set z₀ : κ → ℂ := fun k => ((pt k : ℍ) : ℂ) with hz₀

  have hG : HasStrictFDerivAt G (ContinuousLinearMap.id ℂ (κ → ℂ)) z₀ := by
    rw [hasStrictFDerivAt_pi']
    intro j
    have hfun : (fun z => G z j) =
        fun z => ∑ k, ((prim Γ (vec j) ∘ ofComplex) (z k) - prim Γ (vec j) I) :=
      funext fun z => hGj z j
    rw [hfun]
    have hk : ∀ k ∈ (Finset.univ : Finset κ), HasStrictFDerivAt
        (fun z : κ → ℂ => (prim Γ (vec j) ∘ ofComplex) (z k) - prim Γ (vec j) I)
        ((ContinuousLinearMap.proj k : (κ → ℂ) →L[ℂ] ℂ).smulRight ((vec j) (pt k))) z₀ := by
      intro k _
      have h1 : HasStrictDerivAt (prim Γ (vec j) ∘ ofComplex) ((vec j) (pt k)) (z₀ k) :=
        hasStrictDerivAt_prim Γ (vec j) (pt k)
      have h2 : HasStrictFDerivAt (fun z : κ → ℂ => z k)
          (ContinuousLinearMap.proj k : (κ → ℂ) →L[ℂ] ℂ) z₀ :=
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : κ => ℂ) k).hasStrictFDerivAt
      have h3 := (h1.hasStrictFDerivAt.comp z₀ h2).sub_const (prim Γ (vec j) I)
      convert h3 using 1; rfl
    have hsum := HasStrictFDerivAt.fun_sum hk
    convert hsum using 1
    refine ContinuousLinearMap.ext fun w => ?_
    rw [sum_apply, Finset.sum_eq_single j]
    · simp [hδ1]
    · intro k _ hkj
      simp [hδ0 j k hkj]
    · intro h
      exact absurd (Finset.mem_univ j) h
  have hnhds : Filter.map G (nhds z₀) = nhds (G z₀) :=
    hG.map_nhds_eq_of_equiv (f' := ContinuousLinearEquiv.refl ℂ (κ → ℂ))
  have hint : (interior ((H.map T : AddSubgroup (κ → ℂ)) : Set (κ → ℂ))).Nonempty := by
    refine ⟨G z₀, interior_mono (Set.range_subset_iff.mpr hGmem) ?_⟩
    rw [mem_interior_iff_mem_nhds, ← hnhds]
    exact Filter.range_mem_map
  have htop : H.map T = ⊤ := addSubgroup_eq_top_of_nonempty_interior _ hint
  rw [eq_top_iff]
  intro φ _
  have hφ : T φ ∈ H.map T := htop ▸ AddSubgroup.mem_top _
  obtain ⟨ψ, hψ, hψφ⟩ := AddSubgroup.mem_map.mp hφ
  exact hTinj hψφ ▸ hψ


end IntervalsTuran.OriginalProof.Section2.PeriodPathGeneration
