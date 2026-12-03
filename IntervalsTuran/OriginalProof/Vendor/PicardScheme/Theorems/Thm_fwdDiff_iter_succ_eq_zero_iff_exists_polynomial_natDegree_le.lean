/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: Theorems/Thm_fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Sol.S_fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000


set_option autoImplicit false

theorem fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le
    {R : Type*} [Field R] [CharZero R] (f : ℤ → R) (d : ℕ) :
    (∀ n : ℤ, (fwdDiff (1 : ℤ))^[d + 1] f n = 0) ↔
      ∃ p : Polynomial R, p.natDegree ≤ d ∧ ∀ n : ℤ, f n = p.eval (n : R) := by p2m_exact_reverting @_root_.P2MW.S_fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le.solution


#print axioms fwdDiff_iter_succ_eq_zero_iff_exists_polynomial_natDegree_le
