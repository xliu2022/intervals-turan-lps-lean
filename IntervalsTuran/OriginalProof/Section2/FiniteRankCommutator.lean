/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Finite-rank trace and commutator proofs extracted from the fixed
TianyiPeng/fermats-last-theorem sources at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module

public import Mathlib.LinearAlgebra.Trace
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Abel

/-! # Trace calculus for finite-rank endomorphisms

The trace is taken on the actual finite-dimensional range. Cyclicity,
additivity, conjugation, and the commutator Leibniz identity are proved by
passing to common finite-dimensional subspaces.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open LinearMap Submodule
namespace IntervalsTuran.OriginalProof.Section2.ModularCurve.KwF4gRRTate
section FinrankTrace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def finrankTrace (φ : V →ₗ[K] V) [FiniteDimensional K (LinearMap.range φ)] : K :=
  LinearMap.trace K (LinearMap.range φ)
    (φ.restrict (fun x _ => LinearMap.mem_range_self φ x))

end FinrankTrace
section TateComm

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def tateComm (pA φ ψ : V →ₗ[K] V) : V →ₗ[K] V :=
  pA ∘ₗ φ ∘ₗ pA ∘ₗ ψ - pA ∘ₗ ψ ∘ₗ pA ∘ₗ φ

theorem tateComm_apply (pA φ ψ : V →ₗ[K] V) (x : V) :
    tateComm pA φ ψ x = pA (φ (pA (ψ x))) - pA (ψ (pA (φ x))) := rfl

theorem tateComm_mem_range (pA φ ψ : V →ₗ[K] V) (x : V) :
    tateComm pA φ ψ x ∈ LinearMap.range pA :=
  sub_mem (LinearMap.mem_range_self pA _) (LinearMap.mem_range_self pA _)

theorem tateComm_antisymm (pA φ ψ : V →ₗ[K] V) :
    tateComm pA φ ψ = - tateComm pA ψ φ := by
  unfold tateComm; rw [neg_sub]

def tateCommRestrict (pA φ ψ : V →ₗ[K] V) :
    LinearMap.range pA →ₗ[K] LinearMap.range pA :=
  (tateComm pA φ ψ).restrict (fun x _ => tateComm_mem_range pA φ ψ x)

theorem tateCommRestrict_apply (pA φ ψ : V →ₗ[K] V) (a : LinearMap.range pA) :
    (tateCommRestrict pA φ ψ a : V) = tateComm pA φ ψ (a : V) := rfl

def tateCommTrace (pA φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ ψ))] : K :=
  finrankTrace (tateCommRestrict pA φ ψ)

end TateComm
section TateFactoring

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem tateComm_eq_of_commute {pA φ ψ : V →ₗ[K] V}
    (hcomm : φ ∘ₗ ψ = ψ ∘ₗ φ) (a : V) :
    tateComm pA φ ψ a
      = pA (ψ (φ a - pA (φ a))) - pA (φ (ψ a - pA (ψ a))) := by
  have hφψ : φ (ψ a) = ψ (φ a) := by
    have := congrArg (fun f => f a) (congrArg DFunLike.coe hcomm)
    simpa using this
  rw [tateComm_apply, map_sub, map_sub, map_sub, map_sub, hφψ]
  abel

end TateFactoring
section FinrankTraceCyclicity

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]

theorem range_comp_map_left (f : M →ₗ[K] N) (g : N →ₗ[K] M) :
    ∀ x ∈ LinearMap.range (g ∘ₗ f), f x ∈ LinearMap.range (f ∘ₗ g) := by
  rintro x ⟨y, rfl⟩
  exact ⟨f y, rfl⟩

theorem finrankTrace_comp_comm (f : M →ₗ[K] N) (g : N →ₗ[K] M)
    [FiniteDimensional K (LinearMap.range (g ∘ₗ f))]
    [FiniteDimensional K (LinearMap.range (f ∘ₗ g))] :
    finrankTrace (g ∘ₗ f) = finrankTrace (f ∘ₗ g) := by
  set W := LinearMap.range (g ∘ₗ f)
  set W' := LinearMap.range (f ∘ₗ g)

  let fR : W →ₗ[K] W' := f.restrict (range_comp_map_left f g)
  let gR : W' →ₗ[K] W := g.restrict (range_comp_map_left g f)

  have hgf : (g ∘ₗ f).restrict (fun x _ => LinearMap.mem_range_self _ x) = gR ∘ₗ fR := by
    apply LinearMap.ext; intro x; apply Subtype.ext; rfl
  have hfg : (f ∘ₗ g).restrict (fun x _ => LinearMap.mem_range_self _ x) = fR ∘ₗ gR := by
    apply LinearMap.ext; intro x; apply Subtype.ext; rfl
  unfold finrankTrace
  rw [hgf, hfg, LinearMap.trace_comp_comm']

end FinrankTraceCyclicity
section TraceOnSuperspace

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finrankTrace_eq_trace_on_superspace
    (φ : V →ₗ[K] V) (W : Submodule K V) [FiniteDimensional K W]
    (hrange : LinearMap.range φ ≤ W) (hW : ∀ x ∈ W, φ x ∈ W) :
    haveI : FiniteDimensional K (LinearMap.range φ) :=
      Submodule.finiteDimensional_of_le hrange
    finrankTrace φ = LinearMap.trace K W (φ.restrict hW) := by
  haveI : FiniteDimensional K (LinearMap.range φ) := Submodule.finiteDimensional_of_le hrange

  let i : LinearMap.range φ →ₗ[K] W := Submodule.inclusion hrange

  let π : W →ₗ[K] LinearMap.range φ :=
    { toFun := fun w => ⟨φ (w : V), LinearMap.mem_range_self φ (w : V)⟩
      map_add' := fun w₁ w₂ => by simp [Subtype.ext_iff]
      map_smul' := fun c w => by simp [Subtype.ext_iff] }

  have hip : i ∘ₗ π = φ.restrict hW := by
    apply LinearMap.ext; intro w; apply Subtype.ext; rfl

  have hpi : π ∘ₗ i = φ.restrict (fun x _ => LinearMap.mem_range_self φ x) := by
    apply LinearMap.ext; intro x; apply Subtype.ext; rfl
  unfold finrankTrace
  rw [← hpi, ← hip, LinearMap.trace_comp_comm']

end TraceOnSuperspace
section Additivity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finrankTrace_sub_eq
    (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range φ)]
    [FiniteDimensional K (LinearMap.range ψ)] :
    haveI : FiniteDimensional K
        ((LinearMap.range φ ⊔ LinearMap.range ψ : Submodule K V) : Type _) :=
      Submodule.finiteDimensional_sup _ _
    finrankTrace φ - finrankTrace ψ
      = LinearMap.trace K (LinearMap.range φ ⊔ LinearMap.range ψ : Submodule K V)
          ((φ - ψ).restrict
            (p := (LinearMap.range φ ⊔ LinearMap.range ψ : Submodule K V))
            (fun x _ => sub_mem
              (Submodule.mem_sup_left (LinearMap.mem_range_self φ x))
              (Submodule.mem_sup_right (LinearMap.mem_range_self ψ x)))) := by
  set W' : Submodule K V := LinearMap.range φ ⊔ LinearMap.range ψ with hW'
  haveI : FiniteDimensional K W' := Submodule.finiteDimensional_sup _ _
  have hφW : ∀ x ∈ W', φ x ∈ W' := fun x _ =>
    Submodule.mem_sup_left (LinearMap.mem_range_self φ x)
  have hψW : ∀ x ∈ W', ψ x ∈ W' := fun x _ =>
    Submodule.mem_sup_right (LinearMap.mem_range_self ψ x)
  rw [finrankTrace_eq_trace_on_superspace φ W' le_sup_left hφW,
    finrankTrace_eq_trace_on_superspace ψ W' le_sup_right hψW,
    ← map_sub]

  refine congrArg (LinearMap.trace K W') (LinearMap.ext fun x => Subtype.ext ?_)
  rfl

end Additivity
section Additivity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem finrankTrace_congr {φ ψ : V →ₗ[K] V}
    [hφ : FiniteDimensional K (LinearMap.range φ)]
    [hψ : FiniteDimensional K (LinearMap.range ψ)]
    (h : φ = ψ) : finrankTrace φ = finrankTrace ψ := by
  subst h; rfl

theorem range_sub_le (φ ψ : V →ₗ[K] V) :
    LinearMap.range (φ - ψ) ≤ LinearMap.range φ ⊔ LinearMap.range ψ := by
  rintro x ⟨y, rfl⟩
  exact sub_mem (Submodule.mem_sup_left (mem_range_self φ y))
    (Submodule.mem_sup_right (mem_range_self ψ y))

scoped instance instFinDimRangeSub (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range φ)]
    [FiniteDimensional K (LinearMap.range ψ)] :
    FiniteDimensional K (LinearMap.range (φ - ψ)) :=
  haveI : FiniteDimensional K
      ((LinearMap.range φ ⊔ LinearMap.range ψ : Submodule K V) : Type _) :=
    Submodule.finiteDimensional_sup _ _
  Submodule.finiteDimensional_of_le (range_sub_le φ ψ)

theorem finrankTrace_sub (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range φ)]
    [FiniteDimensional K (LinearMap.range ψ)] :
    finrankTrace φ - finrankTrace ψ = finrankTrace (φ - ψ) := by
  set W' : Submodule K V := LinearMap.range φ ⊔ LinearMap.range ψ
  haveI : FiniteDimensional K W' := Submodule.finiteDimensional_sup _ _
  have hφψW : ∀ x ∈ W', (φ - ψ) x ∈ W' := fun x _ =>
    sub_mem (Submodule.mem_sup_left (mem_range_self φ x))
      (Submodule.mem_sup_right (mem_range_self ψ x))
  rw [finrankTrace_sub_eq φ ψ,
    finrankTrace_eq_trace_on_superspace (φ - ψ) W' (range_sub_le φ ψ) hφψW]

end Additivity
section Additivity

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

scoped instance instFinDimRangeNeg (φ : V →ₗ[K] V) [FiniteDimensional K (LinearMap.range φ)] :
    FiniteDimensional K (LinearMap.range (-φ)) := by
  have h : LinearMap.range (-φ) = LinearMap.range φ := by
    apply le_antisymm
    · rintro x ⟨y, rfl⟩; exact ⟨-y, by simp⟩
    · rintro x ⟨y, rfl⟩; exact ⟨-y, by simp⟩
  rw [h]; infer_instance

scoped instance instFinDimRangeZero : FiniteDimensional K (LinearMap.range (0 : V →ₗ[K] V)) := by
  rw [LinearMap.range_zero]; infer_instance

theorem finrankTrace_zero : finrankTrace (0 : V →ₗ[K] V) = 0 := by
  unfold finrankTrace
  have hrest : (0 : V →ₗ[K] V).restrict
      (p := LinearMap.range (0 : V →ₗ[K] V))
      (fun x _ => LinearMap.mem_range_self _ x) = 0 := by
    apply LinearMap.ext; intro; apply Subtype.ext; rfl
  rw [hrest, _root_.map_zero]

theorem finrankTrace_neg (φ : V →ₗ[K] V) [FiniteDimensional K (LinearMap.range φ)] :
    finrankTrace (-φ) = -finrankTrace φ := by
  have hsub := finrankTrace_sub (0 : V →ₗ[K] V) φ
  rw [finrankTrace_zero, zero_sub] at hsub
  calc finrankTrace (-φ) = finrankTrace ((0 : V →ₗ[K] V) - φ) :=
        finrankTrace_congr (zero_sub φ).symm
    _ = -finrankTrace φ := hsub.symm

scoped instance instFinDimRangeAdd (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range φ)]
    [FiniteDimensional K (LinearMap.range ψ)] :
    FiniteDimensional K (LinearMap.range (φ + ψ)) := by
  rw [show φ + ψ = φ - (-ψ) from (sub_neg_eq_add φ ψ).symm]
  exact instFinDimRangeSub φ (-ψ)

theorem finrankTrace_add (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range φ)]
    [FiniteDimensional K (LinearMap.range ψ)] :
    finrankTrace (φ + ψ) = finrankTrace φ + finrankTrace ψ := by
  have h := finrankTrace_sub φ (-ψ)
  rw [finrankTrace_neg, sub_neg_eq_add] at h
  calc finrankTrace (φ + ψ) = finrankTrace (φ - (-ψ)) :=
        finrankTrace_congr (sub_neg_eq_add φ ψ).symm
    _ = finrankTrace φ + finrankTrace ψ := h.symm

end Additivity
section ConjInvariance

variable {K M N : Type*} [Field K] [AddCommGroup M] [Module K M]
variable [AddCommGroup N] [Module K N]

theorem range_conj_eq_map (e : M ≃ₗ[K] N) (φ : M →ₗ[K] M) :
    LinearMap.range (e.conj φ) = (LinearMap.range φ).map (e : M →ₗ[K] N) := by
  rw [LinearEquiv.conj_apply, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top, LinearMap.range_comp]

theorem finrankTrace_conj (e : M ≃ₗ[K] N) (φ : M →ₗ[K] M)
    [hφ : FiniteDimensional K (LinearMap.range φ)] :
    haveI : FiniteDimensional K (LinearMap.range (e.conj φ)) := by
      rw [range_conj_eq_map]
      exact (Submodule.equivMapOfInjective _ e.injective _).finiteDimensional
    finrankTrace (e.conj φ) = finrankTrace φ := by

  have hgf : ((e : M →ₗ[K] N) ∘ₗ φ) ∘ₗ (e.symm : N →ₗ[K] M) = e.conj φ := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.conj_apply]
  have hfg : (e.symm : N →ₗ[K] M) ∘ₗ ((e : M →ₗ[K] N) ∘ₗ φ) = φ := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  haveI : FiniteDimensional K
      (LinearMap.range (((e : M →ₗ[K] N) ∘ₗ φ) ∘ₗ (e.symm : N →ₗ[K] M))) := by
    rw [hgf, range_conj_eq_map]
    exact (Submodule.equivMapOfInjective _ e.injective _).finiteDimensional
  haveI : FiniteDimensional K
      (LinearMap.range ((e.symm : N →ₗ[K] M) ∘ₗ ((e : M →ₗ[K] N) ∘ₗ φ))) := by
    rw [hfg]; exact hφ
  have hcyc := finrankTrace_comp_comm (e.symm : N →ₗ[K] M) ((e : M →ₗ[K] N) ∘ₗ φ)

  haveI hconj : FiniteDimensional K (LinearMap.range (e.conj φ)) := by
    rw [range_conj_eq_map]
    exact (Submodule.equivMapOfInjective _ e.injective _).finiteDimensional
  exact (finrankTrace_congr hgf.symm).trans (hcyc.trans (finrankTrace_congr hfg))

end ConjInvariance
section TateCommAddFst

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem tateComm_add_fst (pA φ₁ φ₂ ψ : V →ₗ[K] V) :
    tateComm pA (φ₁ + φ₂) ψ = tateComm pA φ₁ ψ + tateComm pA φ₂ ψ := by
  unfold tateComm
  ext x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add]
  abel

theorem tateCommRestrict_add_fst (pA φ₁ φ₂ ψ : V →ₗ[K] V) :
    tateCommRestrict pA (φ₁ + φ₂) ψ
      = tateCommRestrict pA φ₁ ψ + tateCommRestrict pA φ₂ ψ := by
  apply LinearMap.ext; intro a; apply Subtype.ext
  show (tateCommRestrict pA (φ₁ + φ₂) ψ a : V)
    = (tateCommRestrict pA φ₁ ψ a : V) + (tateCommRestrict pA φ₂ ψ a : V)
  rw [tateCommRestrict_apply, tateCommRestrict_apply, tateCommRestrict_apply]
  exact congrFun (congrArg DFunLike.coe (tateComm_add_fst pA φ₁ φ₂ ψ)) (a : V)

theorem tateCommTrace_add_fst (pA φ₁ φ₂ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ₁ ψ))]
    [FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ₂ ψ))] :
    haveI : FiniteDimensional K (LinearMap.range (tateCommRestrict pA (φ₁ + φ₂) ψ)) := by
      rw [tateCommRestrict_add_fst]; exact instFinDimRangeAdd _ _
    tateCommTrace pA (φ₁ + φ₂) ψ = tateCommTrace pA φ₁ ψ + tateCommTrace pA φ₂ ψ := by
  haveI : FiniteDimensional K (LinearMap.range (tateCommRestrict pA (φ₁ + φ₂) ψ)) := by
    rw [tateCommRestrict_add_fst]; exact instFinDimRangeAdd _ _
  unfold tateCommTrace
  rw [← finrankTrace_add]
  exact finrankTrace_congr (tateCommRestrict_add_fst pA φ₁ φ₂ ψ)

end TateCommAddFst
section AddSnd

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem tateComm_add_snd (pA φ ψ₁ ψ₂ : V →ₗ[K] V) :
    tateComm pA φ (ψ₁ + ψ₂) = tateComm pA φ ψ₁ + tateComm pA φ ψ₂ := by
  unfold tateComm
  ext x
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add]
  abel

theorem tateCommRestrict_add_snd (pA φ ψ₁ ψ₂ : V →ₗ[K] V) :
    tateCommRestrict pA φ (ψ₁ + ψ₂)
      = tateCommRestrict pA φ ψ₁ + tateCommRestrict pA φ ψ₂ := by
  apply LinearMap.ext; intro a; apply Subtype.ext
  show (tateCommRestrict pA φ (ψ₁ + ψ₂) a : V)
    = (tateCommRestrict pA φ ψ₁ a : V) + (tateCommRestrict pA φ ψ₂ a : V)
  rw [tateCommRestrict_apply, tateCommRestrict_apply, tateCommRestrict_apply]
  exact congrFun (congrArg DFunLike.coe (tateComm_add_snd pA φ ψ₁ ψ₂)) (a : V)

theorem tateCommTrace_add_snd (pA φ ψ₁ ψ₂ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ ψ₁))]
    [FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ ψ₂))] :
    haveI : FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ (ψ₁ + ψ₂))) := by
      rw [tateCommRestrict_add_snd]; exact instFinDimRangeAdd _ _
    tateCommTrace pA φ (ψ₁ + ψ₂) = tateCommTrace pA φ ψ₁ + tateCommTrace pA φ ψ₂ := by
  haveI : FiniteDimensional K (LinearMap.range (tateCommRestrict pA φ (ψ₁ + ψ₂))) := by
    rw [tateCommRestrict_add_snd]; exact instFinDimRangeAdd _ _
  unfold tateCommTrace
  rw [← finrankTrace_add]
  exact finrankTrace_congr (tateCommRestrict_add_snd pA φ ψ₁ ψ₂)

end AddSnd
section CommutatorVanish

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

scoped instance instFinDimRangeCompRight (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range ψ)] :
    FiniteDimensional K (LinearMap.range (φ ∘ₗ ψ)) := by
  rw [LinearMap.range_comp]; infer_instance

scoped instance instFinDimRangeCompLeft (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range ψ)] :
    FiniteDimensional K (LinearMap.range (ψ ∘ₗ φ)) :=
  Submodule.finiteDimensional_of_le (LinearMap.range_comp_le_range _ _)

theorem finrankTrace_commutator_eq_zero (φ ψ : V →ₗ[K] V)
    [FiniteDimensional K (LinearMap.range ψ)] :
    finrankTrace (φ ∘ₗ ψ - ψ ∘ₗ φ) = 0 := by
  rw [← finrankTrace_sub, finrankTrace_comp_comm ψ φ, sub_self]

end CommutatorVanish
section LeibnizAbstract

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

def piRestrict (pA φ : V →ₗ[K] V) : LinearMap.range pA →ₗ[K] LinearMap.range pA :=
  (pA ∘ₗ φ).restrict (fun x _ => LinearMap.mem_range_self pA (φ x))

theorem piRestrict_apply (pA φ : V →ₗ[K] V) (a : LinearMap.range pA) :
    (piRestrict pA φ a : V) = pA (φ (a : V)) := rfl

def epsRestrict (pA φ ψ : V →ₗ[K] V) : LinearMap.range pA →ₗ[K] LinearMap.range pA :=
  (pA ∘ₗ φ ∘ₗ (LinearMap.id - pA) ∘ₗ ψ).restrict
    (fun x _ => LinearMap.mem_range_self pA _)

theorem epsRestrict_apply (pA φ ψ : V →ₗ[K] V) (a : LinearMap.range pA) :
    (epsRestrict pA φ ψ a : V) = pA (φ (ψ (a : V) - pA (ψ (a : V)))) := by
  show pA (φ ((LinearMap.id (R := K) (M := V) - pA) (ψ (a : V)))) = _
  rw [LinearMap.sub_apply, LinearMap.id_apply]

theorem piRestrict_comp_eq (pA φ ψ : V →ₗ[K] V) :
    piRestrict pA (φ ∘ₗ ψ) = piRestrict pA φ ∘ₗ piRestrict pA ψ + epsRestrict pA φ ψ := by
  apply LinearMap.ext; intro a; apply Subtype.ext

  show pA (φ (ψ (a : V))) = pA (φ (pA (ψ (a : V)))) + (epsRestrict pA φ ψ a : V)
  rw [epsRestrict_apply, ← map_add, ← map_add]
  congr 2
  abel

theorem tateCommRestrict_eq_bracket (pA f g : V →ₗ[K] V) :
    tateCommRestrict pA f g
      = piRestrict pA f ∘ₗ piRestrict pA g - piRestrict pA g ∘ₗ piRestrict pA f := by
  apply LinearMap.ext; intro a; apply Subtype.ext
  simp only [LinearMap.sub_apply, AddSubgroupClass.coe_sub, LinearMap.comp_apply]
  rw [tateCommRestrict_apply, tateComm_apply, piRestrict_apply, piRestrict_apply,
    piRestrict_apply, piRestrict_apply]

theorem bracket_leibniz_defect {R W : Type*} [CommRing R] [AddCommGroup W] [Module R W]
    (F G H : W →ₗ[R] W) :
    (F ∘ₗ (G ∘ₗ H) - (G ∘ₗ H) ∘ₗ F)
      - ((F ∘ₗ G) ∘ₗ H - H ∘ₗ (F ∘ₗ G))
      - ((F ∘ₗ H) ∘ₗ G - G ∘ₗ (F ∘ₗ H))
      = G ∘ₗ (F ∘ₗ H - H ∘ₗ F) - (F ∘ₗ H - H ∘ₗ F) ∘ₗ G := by
  apply LinearMap.ext; intro x
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
  abel

theorem tateCommTrace_leibniz_snd (pA f g h : V →ₗ[K] V)
    (hfin_fh : FiniteDimensional K (LinearMap.range (tateCommRestrict pA f h)))
    (hfin_gh : FiniteDimensional K (LinearMap.range (epsRestrict pA g h)))
    (hfin_fg : FiniteDimensional K (LinearMap.range (epsRestrict pA f g)))
    (hfin_fh' : FiniteDimensional K (LinearMap.range (epsRestrict pA f h)))
    [FiniteDimensional K (LinearMap.range (tateCommRestrict pA f (g ∘ₗ h)))]
    [FiniteDimensional K (LinearMap.range (tateCommRestrict pA (f ∘ₗ g) h))]
    [FiniteDimensional K (LinearMap.range (tateCommRestrict pA (f ∘ₗ h) g))] :
    tateCommTrace pA f (g ∘ₗ h)
      = tateCommTrace pA (f ∘ₗ g) h + tateCommTrace pA (f ∘ₗ h) g := by
  set A := LinearMap.range pA
  set F := piRestrict pA f
  set G := piRestrict pA g
  set H := piRestrict pA h
  set εgh := epsRestrict pA g h
  set εfg := epsRestrict pA f g
  set εfh := epsRestrict pA f h
  set CFH := F ∘ₗ H - H ∘ₗ F
  haveI : FiniteDimensional K (LinearMap.range εgh) := hfin_gh
  haveI : FiniteDimensional K (LinearMap.range εfg) := hfin_fg
  haveI : FiniteDimensional K (LinearMap.range εfh) := hfin_fh'
  haveI hCFH : FiniteDimensional K (LinearMap.range CFH) := by
    have : CFH = tateCommRestrict pA f h := (tateCommRestrict_eq_bracket pA f h).symm
    rw [this]; exact hfin_fh

  have hLHS : tateCommRestrict pA f (g ∘ₗ h)
      = (F ∘ₗ (G ∘ₗ H) - (G ∘ₗ H) ∘ₗ F)
        + (F ∘ₗ εgh - εgh ∘ₗ F) := by
    rw [tateCommRestrict_eq_bracket, piRestrict_comp_eq]
    show piRestrict pA f ∘ₗ (piRestrict pA g ∘ₗ piRestrict pA h + epsRestrict pA g h)
        - (piRestrict pA g ∘ₗ piRestrict pA h + epsRestrict pA g h) ∘ₗ piRestrict pA f = _
    apply LinearMap.ext; intro a
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add]
    abel
  have hRHS₁ : tateCommRestrict pA (f ∘ₗ g) h
      = ((F ∘ₗ G) ∘ₗ H - H ∘ₗ (F ∘ₗ G))
        + (εfg ∘ₗ H - H ∘ₗ εfg) := by
    rw [tateCommRestrict_eq_bracket, piRestrict_comp_eq]
    show (piRestrict pA f ∘ₗ piRestrict pA g + epsRestrict pA f g) ∘ₗ piRestrict pA h
        - piRestrict pA h ∘ₗ (piRestrict pA f ∘ₗ piRestrict pA g + epsRestrict pA f g) = _
    apply LinearMap.ext; intro a
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add]
    abel
  have hRHS₂ : tateCommRestrict pA (f ∘ₗ h) g
      = ((F ∘ₗ H) ∘ₗ G - G ∘ₗ (F ∘ₗ H))
        + (εfh ∘ₗ G - G ∘ₗ εfh) := by
    rw [tateCommRestrict_eq_bracket, piRestrict_comp_eq]
    show (piRestrict pA f ∘ₗ piRestrict pA h + epsRestrict pA f h) ∘ₗ piRestrict pA g
        - piRestrict pA g ∘ₗ (piRestrict pA f ∘ₗ piRestrict pA h + epsRestrict pA f h) = _
    apply LinearMap.ext; intro a
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, map_add]
    abel

  have hDefect : tateCommRestrict pA f (g ∘ₗ h)
      - tateCommRestrict pA (f ∘ₗ g) h - tateCommRestrict pA (f ∘ₗ h) g
      = (G ∘ₗ CFH - CFH ∘ₗ G)
        + (F ∘ₗ εgh - εgh ∘ₗ F)
        - (εfg ∘ₗ H - H ∘ₗ εfg)
        - (εfh ∘ₗ G - G ∘ₗ εfh) := by
    rw [hLHS, hRHS₁, hRHS₂]
    have := bracket_leibniz_defect (R := K) F G H
    show _ = (G ∘ₗ CFH - CFH ∘ₗ G) + _ - _ - _
    rw [show G ∘ₗ CFH - CFH ∘ₗ G
      = (F ∘ₗ (G ∘ₗ H) - (G ∘ₗ H) ∘ₗ F)
        - ((F ∘ₗ G) ∘ₗ H - H ∘ₗ (F ∘ₗ G))
        - ((F ∘ₗ H) ∘ₗ G - G ∘ₗ (F ∘ₗ H)) from this.symm]
    abel

  have hT1 : finrankTrace (G ∘ₗ CFH - CFH ∘ₗ G) = 0 :=
    finrankTrace_commutator_eq_zero G CFH
  have hT2 : finrankTrace (F ∘ₗ εgh - εgh ∘ₗ F) = 0 :=
    finrankTrace_commutator_eq_zero F εgh
  have hT3' : finrankTrace (H ∘ₗ εfg - εfg ∘ₗ H) = 0 :=
    finrankTrace_commutator_eq_zero H εfg
  have hT3 : finrankTrace (εfg ∘ₗ H - H ∘ₗ εfg) = 0 := by
    have hneg : εfg ∘ₗ H - H ∘ₗ εfg = -(H ∘ₗ εfg - εfg ∘ₗ H) := by abel
    rw [show finrankTrace (εfg ∘ₗ H - H ∘ₗ εfg)
        = finrankTrace (-(H ∘ₗ εfg - εfg ∘ₗ H)) from finrankTrace_congr hneg,
      finrankTrace_neg, hT3', _root_.neg_zero]
  have hT4' : finrankTrace (G ∘ₗ εfh - εfh ∘ₗ G) = 0 :=
    finrankTrace_commutator_eq_zero G εfh
  have hT4 : finrankTrace (εfh ∘ₗ G - G ∘ₗ εfh) = 0 := by
    have hneg : εfh ∘ₗ G - G ∘ₗ εfh = -(G ∘ₗ εfh - εfh ∘ₗ G) := by abel
    rw [show finrankTrace (εfh ∘ₗ G - G ∘ₗ εfh)
        = finrankTrace (-(G ∘ₗ εfh - εfh ∘ₗ G)) from finrankTrace_congr hneg,
      finrankTrace_neg, hT4', _root_.neg_zero]

  unfold tateCommTrace
  set L := tateCommRestrict pA f (g ∘ₗ h)
  set R₁ := tateCommRestrict pA (f ∘ₗ g) h
  set R₂ := tateCommRestrict pA (f ∘ₗ h) g

  set D := L - R₁ - R₂ with hDdef
  haveI : FiniteDimensional K (LinearMap.range D) := by
    rw [hDdef]; exact instFinDimRangeSub _ _
  have hDtrace : finrankTrace D = 0 := by
    rw [finrankTrace_congr hDefect]

    set T1 := G ∘ₗ CFH - CFH ∘ₗ G
    set T2 := F ∘ₗ εgh - εgh ∘ₗ F
    set T3 := εfg ∘ₗ H - H ∘ₗ εfg
    set T4 := εfh ∘ₗ G - G ∘ₗ εfh
    haveI : FiniteDimensional K (LinearMap.range T1) := instFinDimRangeSub _ _
    haveI : FiniteDimensional K (LinearMap.range T2) := instFinDimRangeSub _ _
    haveI : FiniteDimensional K (LinearMap.range T3) := instFinDimRangeSub _ _
    haveI : FiniteDimensional K (LinearMap.range T4) := instFinDimRangeSub _ _
    haveI : FiniteDimensional K (LinearMap.range (T1 + T2)) := instFinDimRangeAdd _ _
    haveI : FiniteDimensional K (LinearMap.range (T1 + T2 - T3)) := instFinDimRangeSub _ _
    calc finrankTrace (T1 + T2 - T3 - T4)
        = finrankTrace (T1 + T2 - T3) - finrankTrace T4 := (finrankTrace_sub _ _).symm
      _ = finrankTrace (T1 + T2) - finrankTrace T3 - finrankTrace T4 := by
          rw [(finrankTrace_sub (T1 + T2) T3).symm]
      _ = finrankTrace T1 + finrankTrace T2 - finrankTrace T3 - finrankTrace T4 := by
          rw [finrankTrace_add T1 T2]
      _ = 0 := by rw [hT1, hT2, hT3, hT4]; ring

  have hLdecomp : L = R₁ + R₂ + D := by rw [hDdef]; abel
  rw [finrankTrace_congr hLdecomp, finrankTrace_add, finrankTrace_add, hDtrace, add_zero]

end LeibnizAbstract

end IntervalsTuran.OriginalProof.Section2.ModularCurve.KwF4gRRTate
