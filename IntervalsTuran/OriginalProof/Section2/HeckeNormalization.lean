/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Vendor.TianyiHecke.HeckeOperator
public import IntervalsTuran.OriginalProof.Vendor.QECertHeckeSpace.LPSHeckeCoefficients

@[expose] public section

/-!
# Comparison with the upstream finite Hecke operators

The upstream matrix and finite-sum definitions are imported verbatim from
the pinned source. Their weight-two normalization agrees with the actual
LPS operator. A Gamma0 lift in the infinity term disappears by the input
cusp form's actual slash invariance.

This file does not import the external geometric comparison theorems.
-/

set_option autoImplicit false

namespace IntervalsTuran.OriginalProof.Section2.HeckeNormalization

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

theorem heckeMatrix_eq_lpsHeckeUpperGL (p : ℕ) [Fact p.Prime] (j : Fin p) :
    ModularForm.heckeMatrix p j.val = lpsHeckeUpperGL ℝ p (some j) := by
  apply Units.ext
  rw [ModularForm.val_heckeMatrix (Fact.out : p.Prime).ne_zero,
    lpsHeckeUpperGL_coe]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [lpsHeckeUpperMatrix, Matrix.map_apply, Matrix.of_apply]

theorem heckeDiagMatrix_eq_lpsHeckeUpperGL (p : ℕ) [Fact p.Prime] :
    ModularForm.heckeDiagMatrix p = lpsHeckeUpperGL ℝ p none := by
  apply Units.ext
  rw [ModularForm.val_heckeDiagMatrix (Fact.out : p.Prime).ne_zero,
    lpsHeckeUpperGL_coe]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [lpsHeckeUpperMatrix, Matrix.map_apply, Matrix.of_apply]

/-- The two independently defined finite sums are equal as functions. -/
theorem heckeT_eq_lpsHeckeSlashSum (p : ℕ) [Fact p.Prime] (f : ℍ → ℂ) :
    ModularForm.heckeT 2 p f = lpsHeckeSlashSum p f := by
  classical
  rw [ModularForm.heckeT_def, lpsHeckeSlashSum, Fintype.sum_option]
  rw [heckeDiagMatrix_eq_lpsHeckeUpperGL, add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  rw [heckeMatrix_eq_lpsHeckeUpperGL]

/-- Exact normalization on the genuine Gamma0 cusp space. -/
theorem coe_lpsCuspHeckeLinearMap_eq_heckeT
    (N p : ℕ) [NeZero N] [Fact p.Prime] (hNp : p.Coprime N)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    ⇑(lpsCuspHeckeLinearMap N p hNp f) = ModularForm.heckeT 2 p ⇑f := by
  exact (heckeT_eq_lpsHeckeSlashSum p ⇑f).symm

/-- The Gamma0 lift used by the GammaH construction acts trivially on f. -/
theorem coe_lpsCuspHeckeLinearMap_eq_heckeU_add_slash
    (N p : ℕ) [NeZero N] [Fact p.Prime] (hNp : p.Coprime N)
    (ρ : CongruenceSubgroup.Gamma0 N)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2) :
    ⇑(lpsCuspHeckeLinearMap N p hNp f) =
      ModularForm.heckeU 2 p ⇑f +
        ⇑f ∣[(2 : ℤ)]
          (Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) *
            ModularForm.heckeDiagMatrix p) := by
  rw [coe_lpsCuspHeckeLinearMap_eq_heckeT, ModularForm.heckeT_eq_heckeU_add,
    SlashAction.slash_mul]
  have hρ := SlashInvariantFormClass.slash_action_eq f
    (Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)))
    (Subgroup.mem_map_of_mem _ ρ.property)
  rw [hρ]

/-- Any actual cusp endomorphism with the upstream GammaH formula is the
existing LPS endomorphism; no spectral premise is involved. -/
theorem eq_lpsCuspHeckeLinearMap_of_heckeU_add_slash
    (N p : ℕ) [NeZero N] [Fact p.Prime] (hNp : p.Coprime N)
    (ρ : CongruenceSubgroup.Gamma0 N)
    (T : Module.End ℂ
      (CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2))
    (hT : ∀ f, ⇑(T f) = ModularForm.heckeU 2 p ⇑f +
      ⇑f ∣[(2 : ℤ)]
        (Matrix.SpecialLinearGroup.mapGL ℝ (ρ : SL(2, ℤ)) *
          ModularForm.heckeDiagMatrix p)) :
    T = lpsCuspHeckeLinearMap N p hNp := by
  apply LinearMap.ext
  intro f
  apply DFunLike.coe_injective
  rw [hT, coe_lpsCuspHeckeLinearMap_eq_heckeU_add_slash N p hNp ρ]

end

end IntervalsTuran.OriginalProof.Section2.HeckeNormalization
