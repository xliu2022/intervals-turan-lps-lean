/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
The rational slash calculations are adapted from the pinned upstream
Atkin-Lehner source retained in verification/resume-work/hecke/upstream.
-/
module
public import IntervalsTuran.OriginalProof.Section2.AtkinLehnerSwaps
public import IntervalsTuran.OriginalProof.Section2.LaurentBaseChangeAutomorphism
public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckeCorrespondence

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 30000
noncomputable section
open scoped MatrixGroups ModularForm Pointwise

namespace ModularCurve.HeckeCorrespondence
open IntermediateField A2K1A
open scoped A2K1A.ALData
variable (K : Type*) [Field K] [Algebra ℚ K]
local instance atkinBaseChangeAlgebra (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra K (laurentBaseChange K F₀) :=
  (laurentBaseChange K F₀).toSubalgebra.algebra
variable {M : ℕ} [NeZero M] {ℓ : ℕ} [NeZero ℓ]
local notation "FH" => laurentBaseChange K (xHFunctionField M ⊤)
local notation "FT" => laurentBaseChange K (xHTopFunctionFieldC ℚ M ⊤ (M * ℓ))

theorem atkin_comp_alpha_top (d : ALData M ℓ) (w : FT ≃ₐ[K] FT)
  (hw : ∀ y : xHTopFunctionFieldC ℚ M ⊤ (M * ℓ),
    ((w ⟨coeffEmb K (y : LaurentSeries ℚ), coeffEmb_mem_laurentBaseChange K y.2⟩ : FT) :
        LaurentSeries K) = coeffEmb K ((σ₀ (H := ⊤) d y : xHTopFunctionFieldC ℚ M ⊤ (M * ℓ)) : LaurentSeries ℚ)) : w.toAlgHom.comp (alpha K M ⊤ ℓ) = beta K M ⊤ ℓ := by
  refine IntermediateField.algHom_ext_of_eq_adjoin (F := K)
    (S := FH) (s := ⇑(coeffEmb K) '' (xHFunctionField M ⊤ : Set (LaurentSeries ℚ)))
    rfl fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩ := A2K1A.mem_Sb_of_mem (M := M) (H := ⊤) hz
  have hzt : intSeriesC ℚ pf / intSeriesC ℚ pg ∈ xHTopFunctionFieldC ℚ M ⊤ (M * ℓ) :=
    xHFunctionFieldC_le_top ℚ M ⊤ (M * ℓ) hz
  apply Subtype.ext
  change ((w ⟨coeffEmb K (intSeriesC ℚ pf / intSeriesC ℚ pg),
    coeffEmb_mem_laurentBaseChange K hzt⟩ : FT) : LaurentSeries K) =
    qExpand K ℓ (coeffEmb K (intSeriesC ℚ pf / intSeriesC ℚ pg))
  exact (hw ⟨_, hzt⟩).trans
    ((congrArg (coeffEmb K) (A2K1A.σ₀_apply_bot (H := ⊤) d f g pf pg hf hg hg0 hzt)).trans
      (coeffEmb_qExpand K ℓ _))

theorem atkin_comp_beta_top (d : ALData M ℓ) (w : FT ≃ₐ[K] FT)
  (hw : ∀ y : xHTopFunctionFieldC ℚ M ⊤ (M * ℓ),
    ((w ⟨coeffEmb K (y : LaurentSeries ℚ), coeffEmb_mem_laurentBaseChange K y.2⟩ : FT) :
        LaurentSeries K) = coeffEmb K ((σ₀ (H := ⊤) d y : xHTopFunctionFieldC ℚ M ⊤ (M * ℓ)) : LaurentSeries ℚ)) : w.toAlgHom.comp (beta K M ⊤ ℓ) = alpha K M ⊤ ℓ := by
  refine IntermediateField.algHom_ext_of_eq_adjoin (F := K)
    (S := FH) (s := ⇑(coeffEmb K) '' (xHFunctionField M ⊤ : Set (LaurentSeries ℚ)))
    rfl fun x hx => ?_
  obtain ⟨z, hz, rfl⟩ := hx
  obtain ⟨k, f, g, pf, pg, hf, hg, hg0, rfl⟩ := A2K1A.mem_Sb_of_mem (M := M) (H := ⊤) hz
  have hzt : qExpand ℚ ℓ (intSeriesC ℚ pf / intSeriesC ℚ pg) ∈
      xHTopFunctionFieldC ℚ M ⊤ (M * ℓ) :=
    HeckeDegeneracy.qExpand_mem_xHTopFunctionFieldC ℚ hz
  apply Subtype.ext
  change ((w (beta K M ⊤ ℓ
    ⟨coeffEmb K (intSeriesC ℚ pf / intSeriesC ℚ pg),
      coeffEmb_mem_laurentBaseChange K hz⟩) : FT) : LaurentSeries K) =
    coeffEmb K (intSeriesC ℚ pf / intSeriesC ℚ pg)
  have hβ : beta K M ⊤ ℓ
      ⟨coeffEmb K (intSeriesC ℚ pf / intSeriesC ℚ pg),
        coeffEmb_mem_laurentBaseChange K hz⟩ =
      ⟨coeffEmb K (qExpand ℚ ℓ (intSeriesC ℚ pf / intSeriesC ℚ pg)),
        coeffEmb_mem_laurentBaseChange K hzt⟩ :=
    Subtype.ext (coeffEmb_qExpand K ℓ _).symm
  exact (congrArg (fun z : FT => ((w z : FT) : LaurentSeries K)) hβ).trans
    ((hw ⟨_, hzt⟩).trans
      (congrArg (coeffEmb K) (A2K1A.σ₀_apply_levelRaise_top d f g pf pg hf hg hg0 hzt)))

local notation "Qb" => AlgebraicClosure ℚ
/-- A true automorphism of the auxiliary original q-expansion field exchanges
both actual degeneracy maps at Gamma-zero level. -/
theorem exists_atkinLehner_top (M : ℕ) [NeZero M] (p : ℕ) [Fact p.Prime]
    (hpM : ¬ p ∣ M) :
    ∃ w : laurentBaseChange Qb (xHTopFunctionFieldC ℚ M ⊤ (M * p)) ≃ₐ[Qb]
        laurentBaseChange Qb (xHTopFunctionFieldC ℚ M ⊤ (M * p)),
      (∀ x : xHFunctionFieldBar M ⊤, w (alpha Qb M ⊤ p x) = beta Qb M ⊤ p x) ∧
      (∀ x : xHFunctionFieldBar M ⊤, w (beta Qb M ⊤ p x) = alpha Qb M ⊤ p x) := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨d⟩ := A2K1A.nonempty_alData ((Nat.Prime.coprime_iff_not_dvd Fact.out).mpr hpM)
  obtain ⟨w, hw⟩ := exists_algEquiv_laurentBaseChange_cover Qb
    (xHTopFunctionFieldC ℚ M ⊤ (M * p)) (A2K1A.σ₀ (H := ⊤) d).toRingEquiv
  exact ⟨w, fun x => DFunLike.congr_fun (atkin_comp_alpha_top Qb d w hw) x,
    fun x => DFunLike.congr_fun (atkin_comp_beta_top Qb d w hw) x⟩

end ModularCurve.HeckeCorrespondence

#print axioms ModularCurve.HeckeCorrespondence.exists_atkinLehner_top
