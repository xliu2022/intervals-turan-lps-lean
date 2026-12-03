/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptation and actual-field implementation copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
The restriction argument adapts the fixed commit
9e5f05a13048588eeef806e16f4cb2161801bc8a of TianyiPeng/fermats-last-theorem.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionHeckeCorrespondence
public import IntervalsTuran.OriginalProof.Section2.QExpansionComplexPlaces

@[expose] public section

/-! # The actual degeneracy maps on complex places

The two genuine field embeddings restrict actual analytic places exactly as
the maps z ↦ z and z ↦ ℓz. The normalized valuation ramification satisfies
the corresponding local analytic-order identity. These assertions use the
already constructed dictionaries of the original q-expansion fields.
-/

set_option autoImplicit false
noncomputable section

namespace ModularCurve.HeckeCorrespondence

open UpperHalfPlane Filter
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open ComplexPlaceDictionaryOfExistence
open scoped MatrixGroups Topology Manifold

theorem realizeOf_eventuallyEq_of_le {Γ Γ' : Subgroup SL(2, ℤ)} (hle : Γ' ≤ Γ)
    (hT : ModularGroup.T ∈ Γ') {x : LaurentSeries ℂ}
    (hx : x ∈ laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ)) (τ : ℍ) :
    (fun z : ℍ => realizeOf Γ x z) =ᶠ[𝓝[≠] τ] fun z : ℍ => realizeOf Γ' x z := by
  have : Fact (ModularGroup.T ∈ Γ) := ⟨hle hT⟩
  obtain ⟨P⟩ := nonempty_pres_of_mem hx
  let g' : ModularForm Γ' P.k := restrictForm (Subgroup.map_mono hle) P.g
  let h' : ModularForm Γ' P.k := restrictForm (Subgroup.map_mono hle) P.h
  have heq : x * ((qExpansion 1 h' : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((qExpansion 1 g' : PowerSeries ℂ) : LaurentSeries ℂ) := P.eq
  filter_upwards [eventually_ne_zero P.h P.h_ne τ] with z hz
  rw [realizeOf_eq_div Γ (hle hT) P.g P.h x P.eq z hz,
    realizeOf_eq_div Γ' hT g' h' x heq z hz]
  rfl

theorem isBoundedUnder_congr {α : Type*} {l : Filter α} {u v : α → ℝ} (h : u =ᶠ[l] v) :
    IsBoundedUnder (· ≤ ·) l u ↔ IsBoundedUnder (· ≤ ·) l v :=
  ⟨fun hu => hu.mono_le h.symm.le, fun hv => hv.mono_le h.le⟩

theorem mem_restrictAlong_iff {K E E' : Type*} [Field K] [Field E] [Field E']
    [Algebra K E] [Algebra K E'] (φ : E →ₐ[K] E') (hφ : φ.toRingHom.IsIntegral)
    (w : Place K E') (x : E) :
    x ∈ (w.restrictAlong φ hφ).toValuationSubring ↔ φ x ∈ w.toValuationSubring :=
  Iff.rfl

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]

local notation "Γ" => CohCarrier.GammaH M H
local notation "ΓT" => CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ)
local notation "CF" => laurentBaseChange ℂ (xHFunctionField M H)
local notation "FT" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ M H (M * ℓ))
local notation "A" => ModularForm.heckeDiagMatrix ℓ

local instance : IsCurveOver ℂ FT := aux_isCurveOver ℂ M H ℓ

local instance : Fact (ModularGroup.T ∈ Γ) := ⟨translation_mem_GammaH M H⟩
local instance : Fact (ModularGroup.T ∈ ΓT) := ⟨JacobianBaseChange.T_mem_inf M H ℓ⟩

variable (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H))
  (D' : ComplexPlaceDictionaryOf
    (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ))
    (xHTopFunctionFieldC ℚ M H (M * ℓ)))

/-- The actual place correspondence is the finite fibre sum with normalized
valuation multiplicities and residue degree one. -/
theorem divisorHecke_single_fiber (v : Place ℂ CF) (n : ℤ) :
    divisorHecke ℂ M H ℓ (Finsupp.single v n) =
      ∑ w ∈ Place.fiberAlong (beta ℂ M H ℓ) (beta_integral ℂ M H ℓ) v,
        Finsupp.single (w.restrictAlong (alpha ℂ M H ℓ) (alpha_integral ℂ M H ℓ))
          (n * (w.ramificationIndexAlong (beta ℂ M H ℓ) : ℤ)) := by
  simp only [divisorHecke, Divisor.correspondence_apply, Divisor.pullbackAlong_single,
    map_sum, Divisor.pushforwardAlong_single, inertia_alpha, Nat.cast_one, mul_one]

/-- Restriction through the actual level inclusion fixes each analytic point. -/
theorem restrictAlong_alpha (τ : ℍ) :
    (D'.pt τ).restrictAlong (alpha ℂ M H ℓ) (alpha_integral ℂ M H ℓ) = D.pt τ := by
  apply Place.ext
  ext x
  rw [mem_restrictAlong_iff, D'.mem_pt_iff, D.mem_pt_iff, coe_alpha]
  have h := (realizeOf_eventuallyEq_of_le (inf_le_left : ΓT ≤ Γ)
    (JacobianBaseChange.T_mem_inf M H ℓ) x.2 τ).fun_comp (‖·‖)
  exact (isBoundedUnder_congr h).symm

/-- The local degree of α is the exact ratio of the two analytic ramification factors. -/
theorem ramification_alpha (τ : ℍ) :
    D'.ramification τ * (D'.pt τ).ramificationIndexAlong (alpha ℂ M H ℓ) =
      D.ramification τ := by
  let x : CF := (D.pt τ).uniformizer
  have hx0 : x ≠ 0 := (D.pt τ).uniformizer_ne_zero
  have hordx : (D.pt τ).ord x = 1 := (D.pt τ).ord_uniformizer
  have hA := D'.meromorphicOrderAt_realizeOf τ (alpha ℂ M H ℓ x)
    ((map_ne_zero _).mpr hx0)
  rw [Place.ord_restrictAlong _ (alpha_integral ℂ M H ℓ),
    restrictAlong_alpha M H ℓ D D', hordx, mul_one] at hA
  have hB := D.meromorphicOrderAt_realizeOf τ x hx0
  rw [hordx, mul_one] at hB
  have hev : (fun z : ℂ => realizeOf Γ ((x : CF) : LaurentSeries ℂ) (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ => realizeOf ΓT ((x : CF) : LaurentSeries ℂ) (ofComplex z) :=
    eventually_nhdsNE_coe_iff.mpr (realizeOf_eventuallyEq_of_le
      (inf_le_left : ΓT ≤ Γ) (JacobianBaseChange.T_mem_inf M H ℓ) x.2 τ)
  rw [coe_alpha, ← meromorphicOrderAt_congr hev, hB] at hA
  exact_mod_cast (WithTop.coe_injective hA).symm

theorem qExpansion_levelRaise {k : ℤ} (f : ModularForm Γ k) :
    ((qExpansion 1 (HeckeDegeneracy.levelRaise (ℓ := ℓ) f) : PowerSeries ℂ) : LaurentSeries ℂ) =
      qExpand ℂ ℓ ((qExpansion 1 f : PowerSeries ℂ) : LaurentSeries ℂ) := by
  ext m
  by_cases hdvd : (ℓ : ℤ) ∣ m
  · obtain ⟨j, rfl⟩ := hdvd
    rw [qExpand_coeff_mul, PowerSeries.coeff_coe, PowerSeries.coeff_coe]
    have hℓ0 : (0 : ℤ) < ℓ := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne ℓ)
    by_cases hj : j < 0
    · rw [if_pos hj, if_pos (mul_neg_of_pos_of_neg hℓ0 hj)]
    · rw [if_neg hj, if_neg (by push Not at hj ⊢; positivity)]
      rw [HeckeDegeneracy.coeff_qExpansion_levelRaise]
      have h1 : ((ℓ : ℤ) * j).natAbs = ℓ * j.natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
      rw [h1, if_pos (dvd_mul_right _ _),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero (NeZero.ne ℓ))]
  · rw [qExpand_coeff_of_not_dvd ℓ _ hdvd, PowerSeries.coeff_coe]
    split_ifs with hm
    · rfl
    · rw [HeckeDegeneracy.coeff_qExpansion_levelRaise, if_neg]
      intro h
      apply hdvd
      have hm' : m = (m.natAbs : ℕ) := (Int.natAbs_of_nonneg (le_of_not_gt hm)).symm
      rw [hm']
      exact_mod_cast h

theorem map_diag_nhdsNE (τ : ℍ) : Filter.map (fun z : ℍ => A • z) (𝓝[≠] τ) = 𝓝[≠] (A • τ) :=
  (Homeomorph.smul A : ℍ ≃ₜ ℍ).map_punctured_nhds_eq τ

/-- Actual q-substitution agrees locally with the analytic degeneracy map. -/
theorem realizeOf_beta_eventuallyEq (x : CF) (τ : ℍ) :
    (fun z : ℍ => realizeOf ΓT (qExpand ℂ ℓ (x : LaurentSeries ℂ)) z) =ᶠ[𝓝[≠] τ]
      fun z : ℍ => realizeOf Γ (x : LaurentSeries ℂ) (A • z) := by
  obtain ⟨P⟩ := nonempty_pres_of_mem x.2
  have heq : qExpand ℂ ℓ (x : LaurentSeries ℂ) *
      ((qExpansion 1 (HeckeDegeneracy.levelRaise (ℓ := ℓ) P.h) : PowerSeries ℂ) : LaurentSeries ℂ) =
      ((qExpansion 1 (HeckeDegeneracy.levelRaise (ℓ := ℓ) P.g) : PowerSeries ℂ) : LaurentSeries ℂ) := by
    rw [qExpansion_levelRaise, qExpansion_levelRaise, ← map_mul]
    exact congrArg (qExpand ℂ ℓ) P.eq
  have hev : ∀ᶠ z in 𝓝[≠] τ, P.h (A • z) ≠ 0 := by
    have hh := eventually_ne_zero P.h P.h_ne (A • τ)
    rw [← map_diag_nhdsNE ℓ τ, Filter.eventually_map] at hh
    exact hh
  filter_upwards [hev] with z hz
  have hz' : HeckeDegeneracy.levelRaise (ℓ := ℓ) P.h z ≠ 0 := by
    rwa [HeckeDegeneracy.levelRaise_apply]
  rw [realizeOf_eq_div ΓT (JacobianBaseChange.T_mem_inf M H ℓ)
    (HeckeDegeneracy.levelRaise (ℓ := ℓ) P.g) (HeckeDegeneracy.levelRaise (ℓ := ℓ) P.h)
    _ heq z hz', realizeOf_eq_div Γ (translation_mem_GammaH M H) P.g P.h _ P.eq (A • z) hz,
    HeckeDegeneracy.levelRaise_apply, HeckeDegeneracy.levelRaise_apply]

/-- Restriction through q ↦ q^ℓ sends the place of z to the place of ℓz. -/
theorem restrictAlong_beta (τ : ℍ) :
    (D'.pt τ).restrictAlong (beta ℂ M H ℓ) (beta_integral ℂ M H ℓ) = D.pt (A • τ) := by
  apply Place.ext
  ext x
  rw [mem_restrictAlong_iff, D'.mem_pt_iff, D.mem_pt_iff, coe_beta]
  have heq : (fun z : ℍ => ‖realizeOf ΓT (qExpand ℂ ℓ (x : LaurentSeries ℂ)) z‖) =ᶠ[𝓝[≠] τ]
      fun z : ℍ => ‖realizeOf Γ (x : LaurentSeries ℂ) (A • z)‖ :=
    (realizeOf_beta_eventuallyEq M H ℓ x τ).fun_comp (‖·‖)
  rw [isBoundedUnder_congr heq, ← map_diag_nhdsNE ℓ τ]
  exact Filter.isBoundedUnder_map_iff.symm

/-- Genuine divisor pushforward along α agrees with the analytic point map. -/
theorem pushforward_alpha_single (τ : ℍ) (n : ℤ) :
    Divisor.pushforwardAlong (alpha ℂ M H ℓ) (alpha_integral ℂ M H ℓ)
      (Finsupp.single (D'.pt τ) n) = Finsupp.single (D.pt τ) n := by
  rw [Divisor.pushforwardAlong_single, inertia_alpha, Nat.cast_one, mul_one,
    restrictAlong_alpha M H ℓ D D']

/-- Genuine divisor pushforward along β agrees with z ↦ ℓz, with residue degree one. -/
theorem pushforward_beta_single (τ : ℍ) (n : ℤ) :
    Divisor.pushforwardAlong (beta ℂ M H ℓ) (beta_integral ℂ M H ℓ)
      (Finsupp.single (D'.pt τ) n) = Finsupp.single (D.pt (A • τ)) n := by
  rw [Divisor.pushforwardAlong_single, inertia_beta, Nat.cast_one, mul_one,
    restrictAlong_beta M H ℓ D D']

/-- The actual local degree of β is determined by the two analytic orders. -/
theorem ramification_beta (τ : ℍ) :
    D'.ramification τ * (D'.pt τ).ramificationIndexAlong (beta ℂ M H ℓ) =
      D.ramification (A • τ) := by
  let x : CF := (D.pt (A • τ)).uniformizer
  have hx0 : x ≠ 0 := (D.pt (A • τ)).uniformizer_ne_zero
  have hordx : (D.pt (A • τ)).ord x = 1 := (D.pt (A • τ)).ord_uniformizer
  have hA := D'.meromorphicOrderAt_realizeOf τ (beta ℂ M H ℓ x)
    ((map_ne_zero _).mpr hx0)
  rw [Place.ord_restrictAlong _ (beta_integral ℂ M H ℓ),
    restrictAlong_beta M H ℓ D D', hordx, mul_one] at hA
  have hB := D.meromorphicOrderAt_realizeOf (A • τ) x hx0
  rw [hordx, mul_one] at hB
  have hev : (fun z : ℂ => realizeOf ΓT (qExpand ℂ ℓ (x : LaurentSeries ℂ)) (ofComplex z)) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ => realizeOf Γ (x : LaurentSeries ℂ) (A • ofComplex z) :=
    eventually_nhdsNE_coe_iff.mpr (realizeOf_beta_eventuallyEq M H ℓ x τ)
  have hcomp := UpperHalfPlane.meromorphicOrderAt_comp_smul
    (f := fun z : ℍ => realizeOf Γ (x : LaurentSeries ℂ) z) (τ := τ) (g := A)
    (by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact ModularForm.det_heckeDiagMatrix_pos ℓ)
  rw [coe_beta, meromorphicOrderAt_congr hev, hcomp, hB] at hA
  exact_mod_cast (WithTop.coe_injective hA).symm

end ModularCurve.HeckeCorrespondence
