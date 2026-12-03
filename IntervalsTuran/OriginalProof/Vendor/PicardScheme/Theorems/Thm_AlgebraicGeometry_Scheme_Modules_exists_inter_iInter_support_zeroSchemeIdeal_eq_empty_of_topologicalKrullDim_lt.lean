/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptations copyright (c) 2026 Xizhi Liu. Released under Apache 2.0, see LICENSE.
Pinned source: Theorems/Thm_AlgebraicGeometry_Scheme_Modules_exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_ModulesSectionZeroScheme
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_AlgebraicGeometry_Scheme_Modules_exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

set_option autoImplicit false

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry TopologicalSpace

theorem AlgebraicGeometry.Scheme.Modules.exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt
    {k : Type u} [Field k] [Infinite k] {V : Scheme.{u}} (π : V ⟶ Spec (.of k)) [NoetherianSpace V]
    {n : ℕ} (N : Fin n → V.Modules) (hN : ∀ i, Scheme.Modules.IsInvertible (N i))
    (hbpf : ∀ (i : Fin n) (x : V), ∃ s : 𝟙_ V.Modules ⟶ N i, x ∉ (Scheme.Modules.zeroSchemeIdeal s).support)
    (B : Set V) (hB : IsClosed B) (hdim : topologicalKrullDim B < n) :
    ∃ s : ∀ i : Fin n, (𝟙_ V.Modules ⟶ N i),
      B ∩ ⋂ i, ((Scheme.Modules.zeroSchemeIdeal (s i)).support : Set V) = ∅ := by p2m_exact_reverting @_root_.P2MW.S_AlgebraicGeometry_Scheme_Modules_exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt.solution

#print axioms AlgebraicGeometry.Scheme.Modules.exists_inter_iInter_support_zeroSchemeIdeal_eq_empty_of_topologicalKrullDim_lt
