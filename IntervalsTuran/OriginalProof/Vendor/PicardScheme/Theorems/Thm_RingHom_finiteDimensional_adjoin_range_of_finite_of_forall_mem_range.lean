/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptations copyright (c) 2026 Xizhi Liu. Released under Apache 2.0, see LICENSE.
Pinned source: Theorems/Thm_RingHom_finiteDimensional_adjoin_range_of_finite_of_forall_mem_range.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module
public import Mathlib
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_RingHom_finiteDimensional_adjoin_range_of_finite_of_forall_mem_range

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

theorem RingHom.finiteDimensional_adjoin_range_of_finite_of_forall_mem_range
    {R S E K : Type*} [CommRing R] [CommRing S] [Algebra R S] [Module.Finite R S]
    [Field E] [Field K] [Algebra E K]
    (χ' : S →+* K) (h : ∀ r : R, χ' (algebraMap R S r) ∈ (algebraMap E K).range) :
    FiniteDimensional E (IntermediateField.adjoin E (Set.range χ')) := by p2m_exact_reverting @_root_.P2MW.S_RingHom_finiteDimensional_adjoin_range_of_finite_of_forall_mem_range.solution

#print axioms RingHom.finiteDimensional_adjoin_range_of_finite_of_forall_mem_range
