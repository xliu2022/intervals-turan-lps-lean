/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_RelPicard_HasChartSections_forall_geometricFibre_riemannRoch_imp_eq.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelPicardChartSections
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_CurveModel_eq_genusFF_of_forall_ell_sub_ell_eq
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_genusFF_eq_of_algEquiv
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_nonempty_algEquiv_functionField_of_iso
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
set_option backward.isDefEq.respectTransparency false

namespace P2MW.S_AlgebraicGeometry_RelPicard_HasChartSections_forall_geometricFibre_riemannRoch_imp_eq

set_option autoImplicit false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.RelPicard NeronModelInfra AlgebraicCurve

theorem solution
    {R : Type u} [CommRing R] {C : Scheme.{u}} {c : C ⟶ Spec (CommRingCat.of R)}
    {n g r : ℕ} {γ : Fin n → Fin (r - g) → SchemeHomOver (𝟙 (Spec (CommRingCat.of R))) c}
    (hγ : HasChartSections c γ) :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] (s : Spec (CommRingCat.of k) ⟶ Spec (CommRingCat.of R))
      (L : Type u) [Field L] [Algebra k L] (M : CurveModel k L) (e : M.C ≅ pullback c s)
      (_ : e.hom ≫ pullback.snd c s = M.toBase) (Kc : Divisor k L) (g' : ℕ),
      (∀ D : Divisor k L, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g') → g' = g := by
  intro k _ _ s L _ _ M e he Kc g' hRR
  obtain ⟨L₀, iF, iA, M₀, e₀, he₀, ⟨Kc₀, hRR₀⟩, -⟩ := hγ k s

  have h1 : g' = genusFF k L := CurveModel.eq_genusFF_of_forall_ell_sub_ell_eq M hRR
  have h0 : g = genusFF k L₀ := CurveModel.eq_genusFF_of_forall_ell_sub_ell_eq M₀ hRR₀

  have hφ : (e ≪≫ e₀.symm).hom ≫ M₀.toBase = M.toBase := by
    rw [Iso.trans_hom, Iso.symm_hom, Category.assoc, ← he₀, e₀.inv_hom_id_assoc, he]
  obtain ⟨ψ⟩ := AlgebraicCurve.nonempty_algEquiv_functionField_of_iso M.toBase M₀.toBase (e ≪≫ e₀.symm) hφ

  letI := M.functionFieldAlgebra
  letI := M₀.functionFieldAlgebra
  have σ : L ≃ₐ[k] L₀ := (M.ffAlgEquiv.trans ψ).trans M₀.ffAlgEquiv.symm
  rw [h1, h0]
  exact genusFF_eq_of_algEquiv σ
