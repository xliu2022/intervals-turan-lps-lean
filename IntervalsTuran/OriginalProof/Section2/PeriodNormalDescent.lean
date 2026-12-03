/-
Copyright 2026 Anthropic, PBC. See the accompanying upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The restriction, slash-period conjugacy and normal-subgroup descent proofs
adapt the fixed TianyiPeng/fermats-last-theorem source at commit
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Source and exact adaptation records: verification/next-v0.7/period-normal-descent/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ActualPeriodSpace

/-!
# Normal-subgroup descent for the actual real-period map

A parabolic-rank upper bound at a finite-index normal subgroup makes its
actual real-period map bijective. Restriction of real parabolic characters
is injective, and the genuine slash-period conjugacy proves that the cusp
form realizing a restricted character descends to the larger subgroup.
This gives the original rank upper bound there.

Finite dimensionality and the actual period map are supplied by the already
proved ActualPeriodSpace construction. The subgroup rank upper bound remains
an explicit input; it is not inferred from the opposite, injectivity bound.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open scoped MatrixGroups ModularForm
open UpperHalfPlane Filter Topology

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.PeriodNormalDescent

open ActualPeriodSpace

local instance finiteDimensional_cuspForm
    (Δ : Subgroup SL(2, ℤ)) [Δ.FiniteIndex] : FiniteDimensional ℂ (CuspForm Δ 2) :=
  ActualPeriodSpace.cuspFiniteDimensional Δ

section RealPeriodMap

variable (Δ : Subgroup SL(2, ℤ)) [Δ.FiniteIndex]

theorem finrank_real_cuspForm :
    Module.finrank ℝ (CuspForm Δ 2) = 2 * Module.finrank ℂ (CuspForm Δ 2) :=
  finrank_real_of_complex (CuspForm Δ 2)

theorem realPeriodMap_bijective_of_le
    (h : Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Δ ℤ) ≤
      2 * Module.finrank ℂ (CuspForm Δ 2)) :
    Function.Bijective (realPeriodMap Δ) := by
  obtain ⟨hfin, heq⟩ := finite_and_finrank_parabolicHoms_real_eq Δ
  haveI := hfin
  have hinj := realPeriodMap_injective Δ
  have h1 : Module.finrank ℝ (CuspForm Δ 2) ≤
      Module.finrank ℝ (ModularCurve.Period.parabolicHoms ℝ Δ ℝ) :=
    LinearMap.finrank_le_finrank_of_injective hinj
  have h2 : Module.finrank ℝ (ModularCurve.Period.parabolicHoms ℝ Δ ℝ) ≤
      Module.finrank ℝ (CuspForm Δ 2) := by
    rw [heq, finrank_real_cuspForm]; exact h
  have hdim : Module.finrank ℝ (CuspForm Δ 2) =
      Module.finrank ℝ (ModularCurve.Period.parabolicHoms ℝ Δ ℝ) := le_antisymm h1 h2
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

end RealPeriodMap

section Lower

variable {Γ' Γ : Subgroup SL(2, ℤ)}

theorem map_mono_GL (hle : Γ' ≤ Γ) :
    (Γ' : Subgroup (GL (Fin 2) ℝ)) ≤ (Γ : Subgroup (GL (Fin 2) ℝ)) :=
  Subgroup.map_mono hle

def lower (hle : Γ' ≤ Γ) (f : CuspForm Γ 2) : CuspForm Γ' 2 where
  toFun := f
  slash_action_eq' A hA := SlashInvariantFormClass.slash_action_eq f A (map_mono_GL hle hA)
  holo' := f.holo'
  zero_at_cusps' hc := CuspFormClass.zero_at_cusps f (hc.mono (map_mono_GL hle))

@[scoped simp] theorem lower_apply (hle : Γ' ≤ Γ) (f : CuspForm Γ 2) (z : ℍ) : lower hle f z = f z := rfl

theorem coe_lower (hle : Γ' ≤ Γ) (f : CuspForm Γ 2) :
    ((lower hle f : CuspForm Γ' 2) : ℍ → ℂ) = f := rfl

theorem periodOf_lower (hle : Γ' ≤ Γ) (f : CuspForm Γ 2) (γ : Γ') :
    ModularCurve.periodOf Γ' γ (lower hle f) = ModularCurve.periodOf Γ ⟨γ, hle γ.2⟩ f := rfl

def res (hle : Γ' ≤ Γ) :
    ModularCurve.Period.parabolicHoms ℝ Γ ℝ →ₗ[ℝ] ModularCurve.Period.parabolicHoms ℝ Γ' ℝ where
  toFun x := ⟨(x : Additive Γ →+ ℝ).comp (MonoidHom.toAdditive (Subgroup.inclusion hle)),
    fun γ hγ => x.2 (Subgroup.inclusion hle γ) hγ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem res_apply (hle : Γ' ≤ Γ) (x : ModularCurve.Period.parabolicHoms ℝ Γ ℝ) (γ : Γ') :
    (res hle x : Additive Γ' →+ ℝ) (Additive.ofMul γ) =
      (x : Additive Γ →+ ℝ) (Additive.ofMul ⟨(γ : SL(2, ℤ)), hle γ.2⟩) := rfl

theorem res_injective [Γ'.FiniteIndex] (hle : Γ' ≤ Γ) : Function.Injective (res hle) := by
  intro x y hxy
  rw [← sub_eq_zero]
  set w := x - y with hw
  have hw0 : res hle w = 0 := by rw [hw, map_sub, hxy, sub_self]
  apply Subtype.ext
  refine AddMonoidHom.ext fun a => ?_

  obtain ⟨n, hn, -, hmem⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (Subgroup.FiniteIndex.index_ne_zero (H := Γ'))
      ((Additive.toMul a : Γ) : SL(2, ℤ))
  have hpow : ((Additive.toMul a ^ n : Γ) : SL(2, ℤ)) = ((Additive.toMul a : Γ) : SL(2, ℤ)) ^ n := by
    simp
  have hval : (w : Additive Γ →+ ℝ) (Additive.ofMul (Additive.toMul a ^ n)) = 0 := by
    have := congrArg (fun φ : ModularCurve.Period.parabolicHoms ℝ Γ' ℝ =>
      (φ : Additive Γ' →+ ℝ) (Additive.ofMul ⟨((Additive.toMul a : Γ) : SL(2, ℤ)) ^ n, hmem⟩)) hw0
    simp only [res_apply, Submodule.coe_zero, AddMonoidHom.zero_apply] at this
    convert this using 3 <;> first | rfl | exact Subtype.ext hpow
  rw [ofMul_pow, map_nsmul, nsmul_eq_mul, mul_eq_zero] at hval
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have h0 : (w : Additive Γ →+ ℝ) a = 0 := by
    rcases hval with h | h
    · exact absurd h hn'
    · simpa using h
  simpa using h0

theorem res_realPeriodMap [Γ'.FiniteIndex] [Γ.FiniteIndex] (hle : Γ' ≤ Γ) (f : CuspForm Γ 2) :
    res hle (realPeriodMap Γ f) = realPeriodMap Γ' (lower hle f) := by
  apply Subtype.ext
  refine AddMonoidHom.ext fun a => ?_
  rw [← ofMul_toMul a, res_apply, realPeriodMap_apply, realPeriodMap_apply, periodOf_lower]

end Lower

section Action

variable {Γ' Γ : Subgroup SL(2, ℤ)} (hle : Γ' ≤ Γ) (hn : (Γ'.subgroupOf Γ).Normal)

include hle hn in
theorem conj_mem {γ : SL(2, ℤ)} (hγ : γ ∈ Γ') (δ : Γ) : (δ : SL(2, ℤ)) * γ * (δ : SL(2, ℤ))⁻¹ ∈ Γ' :=
  (Subgroup.normal_subgroupOf_iff hle).mp hn γ δ hγ δ.2

include hle hn in
theorem conj_mem' {γ : SL(2, ℤ)} (hγ : γ ∈ Γ') (δ : Γ) : (δ : SL(2, ℤ))⁻¹ * γ * (δ : SL(2, ℤ)) ∈ Γ' := by
  have := conj_mem hle hn hγ δ⁻¹
  simpa using this

open scoped Pointwise in
include hle hn in

theorem smul_coe_eq (δ : Γ) :
    ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)))⁻¹ •
      (Γ' : Subgroup (GL (Fin 2) ℝ)) = (Γ' : Subgroup (GL (Fin 2) ℝ)) := by
  ext A
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv, ConjAct.smul_def,
    ConjAct.ofConjAct_toConjAct]
  constructor
  · rintro ⟨γ, hγ, hA⟩

    refine ⟨(δ : SL(2, ℤ))⁻¹ * γ * (δ : SL(2, ℤ)), conj_mem' hle hn hγ δ, ?_⟩
    have hA' : A = (Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)))⁻¹ *
        Matrix.SpecialLinearGroup.mapGL ℝ γ * Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)) := by
      rw [hA]; group
    rw [hA', map_mul, map_mul, map_inv]
  · rintro ⟨γ, hγ, rfl⟩
    refine ⟨(δ : SL(2, ℤ)) * γ * (δ : SL(2, ℤ))⁻¹, conj_mem hle hn hγ δ, ?_⟩
    rw [map_mul, map_mul, map_inv]

def act (δ : Γ) (g : CuspForm Γ' 2) : CuspForm Γ' 2 :=
  (CuspForm.translate g (Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)))).copy
    ((g : ℍ → ℂ) ∣[(2 : ℤ)] (δ : SL(2, ℤ))) rfl (smul_coe_eq hle hn δ).symm

theorem coe_act (δ : Γ) (g : CuspForm Γ' 2) :
    ((act hle hn δ g : CuspForm Γ' 2) : ℍ → ℂ) = (g : ℍ → ℂ) ∣[(2 : ℤ)] (δ : SL(2, ℤ)) := rfl

theorem act_apply (δ : Γ) (g : CuspForm Γ' 2) (z : ℍ) :
    act hle hn δ g z = ((g : ℍ → ℂ) ∣[(2 : ℤ)] (δ : SL(2, ℤ))) z := rfl


theorem hasDerivAt_smul_ofComplex (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => ((γ • ofComplex z : ℍ) : ℂ))
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ γ) ↑τ ^ (-2 : ℤ)) ↑τ :=
  P2MW.S_ModularCurve_exists_hasEquivariantPrimitiveOf.ModularCurve.PrimitiveConstructionOf.hasDerivAt_smul_ofComplex γ τ

theorem hasDerivAt_comp_smul {G : ℍ → ℂ} {g : ℍ → ℂ}
    (hG : ∀ τ : ℍ, HasDerivAt (G ∘ ofComplex) (g τ) ↑τ) (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ => G (γ • ofComplex z)) ((g ∣[(2:ℤ)] γ) τ) ↑τ :=
  P2MW.S_ModularCurve_exists_hasEquivariantPrimitiveOf.ModularCurve.PrimitiveConstructionOf.hasDerivAt_comp_smul hG γ τ

theorem hasEquivariantPrimitiveOf_act (δ : Γ) (g : CuspForm Γ' 2) {G : ℍ → ℂ}
    (hG : ModularCurve.HasEquivariantPrimitiveOf Γ' g G) :
    ∃ L : ℂ, ModularCurve.HasEquivariantPrimitiveOf Γ' (act hle hn δ g)
      (fun z => G ((δ : SL(2, ℤ)) • z) - L) := by
  obtain ⟨hder, _, hequiv, hlim⟩ := hG
  obtain ⟨L, hL⟩ := hlim (δ : SL(2, ℤ))
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  ·
    intro τ
    have h := (hasDerivAt_comp_smul (G := G) (g := (g : ℍ → ℂ)) hder (δ : SL(2, ℤ)) τ).sub_const L
    exact h
  ·
    have : Tendsto (fun w : ℍ => G ((δ : SL(2, ℤ)) • w) - L) atImInfty (𝓝 (L - L)) :=
      hL.sub_const L
    rwa [sub_self] at this
  ·
    intro γ
    refine ⟨hequiv.period ⟨(δ : SL(2, ℤ)) * γ * (δ : SL(2, ℤ))⁻¹, conj_mem hle hn γ.2 δ⟩, fun z => ?_⟩
    have hz : (δ : SL(2, ℤ)) • ((γ : SL(2, ℤ)) • z) =
        ((δ : SL(2, ℤ)) * γ * (δ : SL(2, ℤ))⁻¹) • ((δ : SL(2, ℤ)) • z) := by
      rw [← mul_smul, ← mul_smul]
      congr 1
      group
    show G ((δ : SL(2, ℤ)) • ((γ : SL(2, ℤ)) • z)) - L - (G ((δ : SL(2, ℤ)) • z) - L) = _
    rw [hz, sub_sub_sub_cancel_right]
    exact hequiv.sub_eq_period ⟨_, conj_mem hle hn γ.2 δ⟩ ((δ : SL(2, ℤ)) • z)
  ·
    intro δ₁
    obtain ⟨L₁, hL₁⟩ := hlim ((δ : SL(2, ℤ)) * δ₁)
    refine ⟨L₁ - L, ?_⟩
    have : (fun w : ℍ => G ((δ : SL(2, ℤ)) • (δ₁ • w)) - L) =
        fun w : ℍ => G (((δ : SL(2, ℤ)) * δ₁) • w) - L := by
      funext w; rw [mul_smul]
    rw [this]
    exact hL₁.sub_const L

theorem periodOf_act [Γ'.FiniteIndex] (δ : Γ) (g : CuspForm Γ' 2) (γ : Γ') :
    ModularCurve.periodOf Γ' γ (act hle hn δ g) =
      ModularCurve.periodOf Γ' ⟨(δ : SL(2, ℤ)) * γ * (δ : SL(2, ℤ))⁻¹, conj_mem hle hn γ.2 δ⟩ g := by
  obtain ⟨G, hG⟩ := ModularCurve.exists_hasEquivariantPrimitiveOf Γ' g
  obtain ⟨L, hG'⟩ := hasEquivariantPrimitiveOf_act hle hn δ g hG
  rw [ModularCurve.periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ' _ hG' γ,
    ModularCurve.periodOf_apply_eq_sub_of_hasEquivariantPrimitiveOf Γ' _ hG _]
  have hequiv : ModularCurve.Period.IsEquivariantPrimitive Γ' G := hG.2.2.1
  set ε : Γ' := ⟨(δ : SL(2, ℤ)) * γ * (δ : SL(2, ℤ))⁻¹, conj_mem hle hn γ.2 δ⟩ with hε
  have hz : (δ : SL(2, ℤ)) • ((γ : SL(2, ℤ)) • UpperHalfPlane.I) =
      (ε : SL(2, ℤ)) • ((δ : SL(2, ℤ)) • UpperHalfPlane.I) := by
    rw [← mul_smul, ← mul_smul, hε]
    congr 1
    group
  simp only [sub_sub_sub_cancel_right]
  rw [hz]
  have h1 := hequiv.sub_eq_period ε ((δ : SL(2, ℤ)) • UpperHalfPlane.I)
  have h2 := hequiv.sub_eq_period ε UpperHalfPlane.I
  rw [h1, ← h2]

end Action

section Descent

variable {Γ' Γ : Subgroup SL(2, ℤ)} [Γ'.FiniteIndex]

private theorem finiteIndex_of_le (hle : Γ' ≤ Γ) : Γ.FiniteIndex := Subgroup.finiteIndex_of_le hle


theorem isCusp_iff [Γ.FiniteIndex] {c : OnePoint ℝ} :
    IsCusp c (Γ : Subgroup (GL (Fin 2) ℝ)) ↔ IsCusp c (Γ' : Subgroup (GL (Fin 2) ℝ)) := by
  rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ : Subgroup (GL (Fin 2) ℝ)),
    Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z (Γ' : Subgroup (GL (Fin 2) ℝ))]

def lift [Γ.FiniteIndex] (g : CuspForm Γ' 2)
    (hg : ∀ δ : Γ, ((g : ℍ → ℂ) ∣[(2 : ℤ)] (δ : SL(2, ℤ))) = g) : CuspForm Γ 2 where
  toFun := g
  slash_action_eq' A hA := by
    obtain ⟨δ, hδ, rfl⟩ := hA
    exact hg ⟨δ, hδ⟩
  holo' := g.holo'
  zero_at_cusps' hc := CuspFormClass.zero_at_cusps g ((isCusp_iff (Γ' := Γ') (Γ := Γ)).mp hc)

theorem lower_lift [Γ.FiniteIndex] (hle : Γ' ≤ Γ) (g : CuspForm Γ' 2)
    (hg : ∀ δ : Γ, ((g : ℍ → ℂ) ∣[(2 : ℤ)] (δ : SL(2, ℤ))) = g) :
    lower hle (lift (Γ' := Γ') g hg) = g := by
  ext z; rfl

theorem realPeriodMap_surjective [Γ.FiniteIndex] (hle : Γ' ≤ Γ) (hn : (Γ'.subgroupOf Γ).Normal)
    (hbij : Function.Bijective (realPeriodMap Γ')) :
    Function.Surjective (realPeriodMap Γ) := by
  intro x
  obtain ⟨g, hg⟩ := hbij.2 (res hle x)

  have hinv : ∀ δ : Γ, act hle hn δ g = g := by
    intro δ
    apply hbij.1
    apply Subtype.ext
    refine AddMonoidHom.ext fun a => ?_
    rw [← ofMul_toMul a, realPeriodMap_apply, realPeriodMap_apply, periodOf_act hle hn δ g]
    set γ : Γ' := Additive.toMul a
    have h1 := congrArg (fun φ : ModularCurve.Period.parabolicHoms ℝ Γ' ℝ =>
      (φ : Additive Γ' →+ ℝ) (Additive.ofMul
        (⟨(δ : SL(2, ℤ)) * γ * (δ : SL(2, ℤ))⁻¹, conj_mem hle hn γ.2 δ⟩ : Γ'))) hg
    have h2 := congrArg (fun φ : ModularCurve.Period.parabolicHoms ℝ Γ' ℝ =>
      (φ : Additive Γ' →+ ℝ) (Additive.ofMul γ)) hg
    simp only [realPeriodMap_apply, res_apply] at h1 h2
    rw [h1, h2]

    have hconj : (⟨(δ : SL(2, ℤ)) * γ * (δ : SL(2, ℤ))⁻¹, hle (conj_mem hle hn γ.2 δ)⟩ : Γ) =
        δ * ⟨(γ : SL(2, ℤ)), hle γ.2⟩ * δ⁻¹ := rfl
    rw [hconj, ofMul_mul, ofMul_mul, ofMul_inv, map_add, map_add, map_neg]
    ring
  have hinv' : ∀ δ : Γ, ((g : ℍ → ℂ) ∣[(2 : ℤ)] (δ : SL(2, ℤ))) = g := fun δ => by
    have := congrArg (fun F : CuspForm Γ' 2 => (F : ℍ → ℂ)) (hinv δ)
    simpa only [coe_act] using this
  refine ⟨lift (Γ' := Γ') g hinv', ?_⟩
  apply res_injective hle
  rw [res_realPeriodMap hle, lower_lift hle g hinv', hg]

theorem main (hle : Γ' ≤ Γ) (hn : (Γ'.subgroupOf Γ).Normal)
    (h : Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ' ℤ) ≤
      2 * Module.finrank ℂ (CuspForm Γ' 2)) :
    Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) ≤
      2 * Module.finrank ℂ (CuspForm Γ 2) := by
  haveI : Γ.FiniteIndex := finiteIndex_of_le hle
  have hbij := realPeriodMap_bijective_of_le Γ' h
  have hsurj := realPeriodMap_surjective hle hn hbij
  obtain ⟨hfin, heq⟩ := finite_and_finrank_parabolicHoms_real_eq Γ
  haveI := hfin
  rw [← heq, ← finrank_real_cuspForm]
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

end Descent

end IntervalsTuran.OriginalProof.Section2.PeriodNormalDescent

end

theorem ModularCurve.finrank_parabolicHoms_le_two_mul_finrank_cuspForm_of_le_of_normal
    (Γ' Γ : Subgroup SL(2, ℤ)) [Γ'.FiniteIndex] (hle : Γ' ≤ Γ) (hn : (Γ'.subgroupOf Γ).Normal)
    (h : Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ' ℤ) ≤
      2 * Module.finrank ℂ (CuspForm Γ' 2)) :
    Module.finrank ℤ (ModularCurve.Period.parabolicHoms ℤ Γ ℤ) ≤
      2 * Module.finrank ℂ (CuspForm Γ 2) := by
  exact IntervalsTuran.OriginalProof.Section2.PeriodNormalDescent.main hle hn h
