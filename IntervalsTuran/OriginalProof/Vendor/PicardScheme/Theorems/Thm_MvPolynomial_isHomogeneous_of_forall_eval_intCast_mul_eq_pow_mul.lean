/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: Theorems/Thm_MvPolynomial_isHomogeneous_of_forall_eval_intCast_mul_eq_pow_mul.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Section2.MultivariatePolynomialHomogeneity
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
namespace IntervalsTuran.OriginalProof.Vendor.PicardScheme.NativePureInterfaces
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000


set_option autoImplicit false

theorem MvPolynomial.isHomogeneous_of_forall_eval_intCast_mul_eq_pow_mul
    {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {ι : Type*} (P : MvPolynomial ι R) (d : ℕ)
    (h : ∀ (n : ℤ) (c : ι → ℤ), MvPolynomial.eval (fun i => ((n * c i : ℤ) : R)) P =
      (n : R) ^ d * MvPolynomial.eval (fun i => (c i : R)) P) :
    P.IsHomogeneous d := by p2m_exact_reverting @_root_.MvPolynomial.isHomogeneous_of_forall_eval_intCast_mul_eq_pow_mul


end IntervalsTuran.OriginalProof.Vendor.PicardScheme.NativePureInterfaces

#print axioms IntervalsTuran.OriginalProof.Vendor.PicardScheme.NativePureInterfaces.MvPolynomial.isHomogeneous_of_forall_eval_intCast_mul_eq_pow_mul
