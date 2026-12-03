/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
The complete fixed upstream division-value separation proof uses the actual
Weierstrass value-separation theorem and lattice automorphism construction.
-/
module

public import IntervalsTuran.OriginalProof.Section2.GammaHDivisionValueCore
public import IntervalsTuran.OriginalProof.Section2.WeierstrassValueSeparation

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups ComplexConjugate
open PeriodPair Complex

namespace IntervalsTuran.OriginalProof.Section2.GammaHDivisionValues
open GammaHDivisionValueCore.DivisionValuesCore

theorem exists_mem_GammaH_smul_eq_of_forall_sum_weierstrassP_pow_eq (N : ℕ) [NeZero N]
    (H : Subgroup (ZMod N)ˣ) [Fintype H] (τ : UpperHalfPlane)
    (γ₀ : SL(2, ℤ)) (hγ₀ : γ₀ ∈ CongruenceSubgroup.Gamma0 N) (d : ℕ)
    (hd : d = 1 ∨ (d = 2 ∧ (LevelNFunctionRing.ofTau τ).g₃ = 0) ∨ (d = 3 ∧ (LevelNFunctionRing.ofTau τ).g₂ = 0))
    (hsum : ∀ j : ℕ, 0 < j →
      ∑ h : H, (LevelNFunctionRing.ofTau τ).weierstrassP ((((h : (ZMod N)ˣ) : ZMod N).val : ℂ) / N) ^ (d * j) =
        ∑ h : H, (LevelNFunctionRing.ofTau τ).weierstrassP
          ((((CohCarrier.gamma0Units N ⟨γ₀, hγ₀⟩ * (h : (ZMod N)ˣ) : (ZMod N)ˣ) : ZMod N).val : ℂ) / N) ^
            (d * j)) :
    ∃ γ ∈ CohCarrier.GammaH N H, γ • τ = γ₀ • τ := by
  classical

  by_cases hN : N = 1
  · subst hN
    refine ⟨γ₀, ?_, rfl⟩
    rw [CohCarrier.mem_GammaH_iff]
    refine ⟨hγ₀, ?_⟩
    rw [Subsingleton.elim (CohCarrier.gamma0Units 1 ⟨γ₀, hγ₀⟩) 1]
    exact H.one_mem
  set L : PeriodPair := LevelNFunctionRing.ofTau τ with hL
  set d₀ : (ZMod N)ˣ := CohCarrier.gamma0Units N ⟨γ₀, hγ₀⟩ with hd₀

  set φ : (ZMod N)ˣ → ℂ := fun u => L.weierstrassP (((u : ZMod N).val : ℂ) / N) with hφ

  have hms : (Finset.univ : Finset H).val.map (fun h : H => φ (h : (ZMod N)ˣ) ^ d) =
      (Finset.univ : Finset H).val.map (fun h : H => φ (d₀ * (h : (ZMod N)ˣ)) ^ d) := by
    apply multiset_eq_of_forall_sum_pow_eq
    · simp
    · intro n hn
      simp only [Multiset.map_map, Function.comp_def, ← pow_mul]
      rw [← Finset.sum_eq_multiset_sum, ← Finset.sum_eq_multiset_sum]
      simp only [hφ]
      exact hsum n hn
  have hmem : φ d₀ ^ d ∈ (Finset.univ : Finset H).val.map (fun h : H => φ (h : (ZMod N)ˣ) ^ d) := by
    rw [hms, Multiset.mem_map]
    exact ⟨1, Finset.mem_univ _, by simp⟩
  obtain ⟨h₀, -, hh₀⟩ := Multiset.mem_map.1 hmem

  obtain ⟨ι, hι0, hιn, hιΛ, hιv⟩ := exists_unit L d hd hh₀.symm

  have hscale : L.weierstrassP (ι * ((((h₀ : (ZMod N)ˣ) : ZMod N).val : ℂ) / N)) = (ι ^ 2)⁻¹ * φ h₀ := by
    have := PeriodPair.weierstrassP_scale L (Units.mk0 ι hι0) ((((h₀ : (ZMod N)ˣ) : ZMod N).val : ℂ) / N)
    rw [weierstrassP_congr hιΛ] at this
    simpa only [Units.val_mk0, hφ] using this
  have heqP : L.weierstrassP ((((d₀ : ZMod N)).val : ℂ) / N) =
      L.weierstrassP (ι * ((((h₀ : (ZMod N)ˣ) : ZMod N).val : ℂ) / N)) := by
    rw [hscale]
    simpa only [hφ] using hιv
  have ha : ((((d₀ : ZMod N)).val : ℂ) / N) ∉ L.lattice := div_notMem N hN τ d₀
  have hb : ι * ((((h₀ : (ZMod N)ˣ) : ZMod N).val : ℂ) / N) ∉ L.lattice := by
    intro hb
    apply div_notMem N hN τ (h₀ : (ZMod N)ˣ)
    rw [← hιΛ] at hb
    obtain ⟨m, n, hmn⟩ := (mem_scale_lattice L _ _).1 hb
    simp only [Units.val_mk0] at hmn
    have := mul_left_cancel₀ hι0 hmn
    rw [PeriodPair.mem_lattice]
    exact ⟨m, n, this⟩
  have hι1 : ι ∈ L.lattice := by
    have := (L.scale (Units.mk0 ι hι0)).ω₂_mem_lattice
    rw [hιΛ] at this
    simpa [hL] using this
  have hιτ : ι * τ ∈ L.lattice := by
    have := (L.scale (Units.mk0 ι hι0)).ω₁_mem_lattice
    rw [hιΛ] at this
    simpa [hL] using this

  rcases PeriodPair.sub_mem_lattice_or_add_mem_lattice_of_weierstrassP_eq L ha hb heqP with h | h
  · refine finish N H τ γ₀ hγ₀ (h₀ : (ZMod N)ˣ) h₀.2 ι hιn hι1 hιτ ?_
    convert h using 1
    ring
  · refine finish N H τ γ₀ hγ₀ (h₀ : (ZMod N)ˣ) h₀.2 (-ι) (by simpa using hιn) (neg_mem hι1) ?_ ?_
    · have h__af := neg_mem hιτ
      simp at h__af ⊢
      exact h__af
    · convert h using 1
      ring

end IntervalsTuran.OriginalProof.Section2.GammaHDivisionValues
