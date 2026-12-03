/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_Scheme_Modules_finrank_baseChange_sections_eq_one_of_locallyTrivial.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Nakayama
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_projective_sections_of_locallyTrivial
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_finite_sections_of_locallyTrivial
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_Scheme_Modules_rankAtStalk_sections_eq_one_of_locallyTrivial
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_Module_finrank_baseChange_eq_one_of_rankAtStalk_eq_one
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.overlappingInstances false

namespace P2MW.S_AlgebraicGeometry_Scheme_Modules_finrank_baseChange_sections_eq_one_of_locallyTrivial

universe u

open CategoryTheory AlgebraicGeometry TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 16000000

noncomputable section

theorem solution
    {X : Scheme.{u}} (M : X.Modules)
    (htriv : ∀ x : X, ∃ (V : X.Opens), x ∈ V ∧
      Nonempty ((Scheme.Modules.pullback V.ι).obj M ≅ SheafOfModules.unit V.toScheme.ringCatSheaf))
    (U : X.affineOpens) (K : Type u) [Field K] [Algebra Γ(X, U.1) K] :
    Module.finrank K (K ⊗[Γ(X, U.1)] Γ(M, U.1)) = 1 := by
  haveI := Scheme.Modules.projective_sections_of_locallyTrivial M htriv U
  haveI := Scheme.Modules.finite_sections_of_locallyTrivial M htriv U
  haveI : Module.Flat ↑Γ(X, U.1) ↑Γ(M, U.1) := inferInstance
  exact Module.finrank_baseChange_eq_one_of_rankAtStalk_eq_one
    (R := ↑Γ(X, U.1)) ↑Γ(M, U.1)
    (fun 𝔭 => Scheme.Modules.rankAtStalk_sections_eq_one_of_locallyTrivial M htriv U 𝔭) K

end

#print axioms P2MW.S_AlgebraicGeometry_Scheme_Modules_finrank_baseChange_sections_eq_one_of_locallyTrivial.solution
