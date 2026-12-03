/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicCurve_eq_genusFF_of_forall_ell_sub_ell_eq.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import Mathlib.Tactic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_DivisorClassGroup
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_Repartitions
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_IsCurveOver
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicCurve_AdelicIndex
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_indexOfSpecialty_eq_finrank_H1
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicCurve_stichtenothGenusExists_of_isCurveOver
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.NativeAdelicInterfaces
public import IntervalsTuran.OriginalProof.Section2.PerfectWeilRiemannRoch

@[expose] public section
p2m_native_aliases
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

namespace P2MW.S_AlgebraicCurve_eq_genusFF_of_forall_ell_sub_ell_eq

set_option autoImplicit false

universe u v

open AlgebraicCurve

theorem solution
    {K : Type u} {F : Type v} [Field K] [PerfectField K] [Field F] [Algebra K F]
    [Algebra.EssFiniteType K F] [IsCurveOver K F] (hC : ConstantsAreBase K F)
    {Kc : Divisor K F} {g : ℕ}
    (hRR : ∀ D : Divisor K F, (ell D : ℤ) - ell (Kc - D) = Divisor.degree D + 1 - g) :
    g = genusFF K F  := by
  classical
  obtain ⟨t, ht, hfin, _⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have hfg : ∃ x : F, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F := ⟨t, ht, hfin⟩
  haveI : Nonempty (Place K F) := exists_place_of_perfectField_of_transcendental ht hfin
  haveI : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  obtain ⟨W, hW⟩ := exists_weilCanonical_riemannRoch_of_perfectField_of_exists_transcendental hfg hC
  let P : Place K F := Classical.choice inferInstance
  let n : ℤ := max 0 (max (Divisor.degree Kc) (Divisor.degree W)) + 1
  let D : Divisor K F := n • Finsupp.single P 1
  have hn : 0 ≤ n := by dsimp [n]; omega
  have hnK : Divisor.degree Kc < n := by dsimp [n]; omega
  have hnW : Divisor.degree W < n := by dsimp [n]; omega
  have hP : (1 : ℤ) ≤ P.deg := by exact_mod_cast (one_le_deg P)
  have hD : Divisor.degree D = n * P.deg := by
    simp [D, Divisor.degree_single]
  have hKzero : ell (Kc - D) = 0 := ell_eq_zero_of_degree_neg (by
    rw [map_sub, hD]
    nlinarith)
  have hWzero : ell (W - D) = 0 := ell_eq_zero_of_degree_neg (by
    rw [map_sub, hD]
    nlinarith)
  have h1 := hRR D
  have h2 := hW D
  rw [hKzero] at h1
  rw [hWzero] at h2
  omega
