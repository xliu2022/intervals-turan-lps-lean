/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptation and q-expansion-field implementation copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
The order-map construction adapts the fixed TianyiPeng/fermats-last-theorem
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a, using the already proved
nonconstant parameter E6^2/E4^3 instead of a separate integral j-series.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionAnalyticRealization
public import IntervalsTuran.OriginalProof.Section2.LaurentBaseChangeFiniteGeneration
public import IntervalsTuran.OriginalProof.Section2.PlaceOfOrderMap
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveDifferentialCoordinates
public import IntervalsTuran.OriginalProof.Section2.QExpansionJacobian
public import IntervalsTuran.OriginalProof.Section2.AbelOrbifoldStabilizer
public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold

/-! # Actual complex places of the original q-expansion field

The field is literally the Laurent complex constant extension of the original
rational q-expansion field. Analytic orders provide nontrivial discrete
valuation rings, invariant under the original group, and a positive integral
ramification factor relating their normalized order to meromorphic order.
No identification with a distinct Fricke field is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups Topology Manifold
open IntervalsTuran.OriginalProof.Section2
namespace ModularCurve
structure ComplexPlaceDictionaryOf (Γ : Subgroup SL(2, ℤ))
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) where

  pt : ℍ → AlgebraicCurve.Place ℂ (laurentBaseChange ℂ F₀)

  ramification : ℍ → ℕ

  ramification_pos : ∀ τ : ℍ, 0 < ramification τ

  pt_smul : ∀ (γ : Γ) (τ : ℍ), pt ((γ : SL(2, ℤ)) • τ) = pt τ

  mem_pt_iff : ∀ (τ : ℍ) (x : laurentBaseChange ℂ F₀),
    x ∈ (pt τ).toValuationSubring ↔
      Filter.IsBoundedUnder (· ≤ ·) (𝓝[≠] τ)
        (fun z : ℍ => ‖realizeOf Γ (x : LaurentSeries ℂ) z‖)

  meromorphicOrderAt_realizeOf : ∀ (τ : ℍ) (x : laurentBaseChange ℂ F₀), x ≠ 0 →
    meromorphicOrderAt (fun z : ℂ => realizeOf Γ (x : LaurentSeries ℂ) (ofComplex z)) (τ : ℂ) =
      (((ramification τ : ℤ) * (pt τ).ord x : ℤ) : WithTop ℤ)

namespace ComplexPlaceDictionaryOf

variable {Γ : Subgroup SL(2, ℤ)} {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}

theorem pt_smul_of_mem (D : ComplexPlaceDictionaryOf Γ F₀) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ) (τ : ℍ) :
    D.pt (γ • τ) = D.pt τ :=
  D.pt_smul ⟨γ, hγ⟩ τ

theorem ramification_ne_zero (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) : D.ramification τ ≠ 0 :=
  (D.ramification_pos τ).ne'

/-- Analytic boundedness determines the place independently of all choices. -/
theorem pt_eq (D D' : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) : D.pt τ = D'.pt τ := by
  apply AlgebraicCurve.Place.ext
  ext x
  rw [D.mem_pt_iff, D'.mem_pt_iff]

/-- Once normalized place orders are fixed, the ramification factor is unique. -/
theorem ramification_eq (D D' : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) :
    D.ramification τ = D'.ramification τ := by
  let P := D.pt τ
  have hp : D'.pt τ = P := (pt_eq D D' τ).symm
  have h₁ := D.meromorphicOrderAt_realizeOf τ P.uniformizer P.uniformizer_ne_zero
  have h₂ := D'.meromorphicOrderAt_realizeOf τ P.uniformizer P.uniformizer_ne_zero
  rw [hp] at h₂
  have hh := h₁.symm.trans h₂
  change (((D.ramification τ : ℤ) * P.ord P.uniformizer : ℤ) : WithTop ℤ) =
    (((D'.ramification τ : ℤ) * P.ord P.uniformizer : ℤ) : WithTop ℤ) at hh
  rw [P.ord_uniformizer, mul_one, mul_one] at hh
  exact_mod_cast hh

end ComplexPlaceDictionaryOf


namespace ComplexPlaceDictionaryOfExistence
variable {Γ : Subgroup SL(2, ℤ)} [hT : Fact (ModularGroup.T ∈ Γ)]
section OrderFunction

abbrev CF (Γ : Subgroup SL(2, ℤ)) : Type :=
  ↥(laurentBaseChange ℂ (qExpFunctionFieldC ℚ Γ))

def pres (x : CF Γ) : Pres Γ (x : LaurentSeries ℂ) :=
  (nonempty_pres_of_mem x.2).some

def mu (τ : ℍ) (x : CF Γ) : WithTop ℤ :=
  meromorphicOrderAt (fun z : ℂ => realizeOf Γ (x : LaurentSeries ℂ) (ofComplex z)) (τ : ℂ)

theorem meromorphicAt_realize' (x : CF Γ) (τ : ℍ) :
    MeromorphicAt (fun z : ℂ => realizeOf Γ (x : LaurentSeries ℂ) (ofComplex z)) (τ : ℂ) :=
  meromorphicAt_realize (pres x) τ

theorem mu_mul (τ : ℍ) (x y : CF Γ) : mu τ (x * y) = mu τ x + mu τ y := by
  show meromorphicOrderAt
      (fun z : ℂ => realizeOf Γ ((x : LaurentSeries ℂ) * (y : LaurentSeries ℂ)) (ofComplex z)) (τ : ℂ) = _
  rw [meromorphicOrderAt_congr (realize_mul_eventuallyEq (pres x) (pres y) τ),
    meromorphicOrderAt_mul (meromorphicAt_realize' x τ) (meromorphicAt_realize' y τ)]
  rfl

theorem mu_add (τ : ℍ) (x y : CF Γ) : min (mu τ x) (mu τ y) ≤ mu τ (x + y) := by
  show _ ≤ meromorphicOrderAt
      (fun z : ℂ => realizeOf Γ ((x : LaurentSeries ℂ) + (y : LaurentSeries ℂ)) (ofComplex z)) (τ : ℂ)
  rw [meromorphicOrderAt_congr (realize_add_eventuallyEq (pres x) (pres y) τ)]
  exact meromorphicOrderAt_add (meromorphicAt_realize' x τ) (meromorphicAt_realize' y τ)

theorem mu_algebraMap (τ : ℍ) (c : ℂ) (hc : c ≠ 0) : mu τ (algebraMap ℂ (CF Γ) c) = 0 := by
  classical
  show meromorphicOrderAt
      (fun z : ℂ => realizeOf Γ (algebraMap ℂ (LaurentSeries ℂ) c) (ofComplex z)) (τ : ℂ) = 0
  rw [meromorphicOrderAt_congr (realize_const_eventuallyEq c τ), meromorphicOrderAt_const,
    ite_eq_right hc]

theorem mu_eq_top_iff (τ : ℍ) (x : CF Γ) : mu τ x = ⊤ ↔ x = 0 := by
  obtain ⟨m, hm0, hmh, hmu⟩ := meromorphicOrderAt_realize_eq (pres x) τ
  constructor
  · intro hx
    unfold mu at hx
    rw [hx] at hmu
    have hg : meromorphicOrderAt (fun z : ℂ => ((pres x).g : ℍ → ℂ) (ofComplex z)) (τ : ℂ) = ⊤ := by
      rcases WithTop.add_eq_top.mp hmu.symm with h | h
      · exact h
      · exact absurd h WithTop.coe_ne_top
    have hg0 : (pres x).g = 0 := by
      by_contra hne
      exact meromorphicOrderAt_comp_ofComplex_ne_top _ hne τ hg
    have heq := (pres x).eq
    rw [hg0, show qL (0 : ModularForm Γ (pres x).k) = 0 by
      simp [qL, UpperHalfPlane.qExpansion_zero]] at heq
    have hx0 : (x : LaurentSeries ℂ) = 0 :=
      (mul_eq_zero.mp heq).resolve_right (qL_ne_zero _ (pres x).h_ne)
    exact_mod_cast hx0
  · rintro rfl
    have heq : (0 : LaurentSeries ℂ) * qL (pres (0 : CF Γ)).h = qL (pres (0 : CF Γ)).g :=
      (pres (0 : CF Γ)).eq
    rw [zero_mul] at heq
    have hg0 : (pres (0 : CF Γ)).g = 0 := by
      by_contra hne
      exact qL_ne_zero _ hne heq.symm
    unfold mu
    rw [hmu, hg0]
    have h0 : meromorphicOrderAt (fun z : ℂ =>
        ((0 : ModularForm Γ (pres (0 : CF Γ)).k) : ℍ → ℂ)
          (ofComplex z)) (τ : ℂ) = ⊤ :=
      meromorphicOrderAt_eq_top_iff.mpr (Filter.Eventually.of_forall fun _ => by simp)
    rw [h0, top_add]

theorem mu_ne_top (τ : ℍ) {x : CF Γ} (hx : x ≠ 0) : mu τ x ≠ ⊤ :=
  fun h => hx ((mu_eq_top_iff τ x).mp h)

theorem mu_one (τ : ℍ) : mu τ (1 : CF Γ) = 0 := by
  rw [← map_one (algebraMap ℂ (CF Γ))]
  exact mu_algebraMap τ 1 one_ne_zero

def X (Γ : Subgroup SL(2, ℤ)) : CF Γ :=
  ⟨coeffEmb ℂ IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESRat.xq,
    coeffEmb_mem_laurentBaseChange ℂ
      IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESRat.xq_mem⟩

theorem X_ne_algebraMap (c : ℂ) : X Γ ≠ algebraMap ℂ (CF Γ) c := by
  intro h
  have hval := congrArg (fun y : CF Γ => (y : LaurentSeries ℂ)) h
  have ht := IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESBC.transcendental_coeffEmb
    ℂ IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESRat.xq_transcendental
  apply ht
  change coeffEmb ℂ IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite.JOneESRat.xq =
    algebraMap ℂ (LaurentSeries ℂ) c at hval
  rw [hval]
  exact isAlgebraic_algebraMap _

theorem X_ne_zero : X Γ ≠ 0 := by
  simpa using X_ne_algebraMap (Γ := Γ) 0

theorem exists_mu_pos (τ : ℍ) : ∃ x : CF Γ, 0 < mu τ x ∧ mu τ x ≠ ⊤ := by
  have hXt := mu_ne_top τ (X_ne_zero (Γ := Γ))
  by_cases hneg : mu τ (X Γ) < 0
  ·
    refine ⟨(X Γ)⁻¹, ?_, mu_ne_top τ (inv_ne_zero (X_ne_zero (Γ := Γ)))⟩
    have hsum : mu τ (X Γ)⁻¹ + mu τ (X Γ) = 0 := by
      rw [← mu_mul, inv_mul_cancel₀ (X_ne_zero (Γ := Γ)), mu_one]
    obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp hXt
    obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (mu_ne_top τ (inv_ne_zero (X_ne_zero (Γ := Γ))))
    rw [← hm, ← hn, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hsum
    rw [← hm, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hneg
    rw [← hn, ← WithTop.coe_zero, WithTop.coe_lt_coe]
    omega
  ·
    rw [not_lt] at hneg
    obtain ⟨c, hc⟩ :=
      (tendsto_nhds_iff_meromorphicOrderAt_nonneg (meromorphicAt_realize' (X Γ) τ)).mpr hneg
    refine ⟨X Γ - algebraMap ℂ (CF Γ) c, ?_, mu_ne_top τ (sub_ne_zero.mpr (X_ne_algebraMap c))⟩
    apply (tendsto_zero_iff_meromorphicOrderAt_pos (meromorphicAt_realize' _ τ)).mp
    have hlim : Tendsto ((fun z : ℂ => realizeOf Γ ((X Γ : CF Γ) : LaurentSeries ℂ) (ofComplex z)) +
        fun _ => -c) (𝓝[≠] (τ : ℂ)) (𝓝 0) := by
      have h__af := hc.add (tendsto_const_nhds (x := -c))
      simp at h__af
      exact h__af
    refine hlim.congr' ?_
    have hcoe : ((X Γ - algebraMap ℂ (CF Γ) c : CF Γ) : LaurentSeries ℂ) =
        ((X Γ : CF Γ) : LaurentSeries ℂ) + algebraMap ℂ (LaurentSeries ℂ) (-c) := by
      rw [map_neg, ← sub_eq_add_neg]; rfl
    rw [hcoe]
    exact ((realize_add_eventuallyEq (pres (X Γ)) (Pres.const Γ (-c)) τ).trans
      (EventuallyEq.rfl.add (realize_const_eventuallyEq (-c) τ))).symm

theorem mu_smul (γ : Γ) (τ : ℍ) (x : CF Γ) :
    mu ((γ : SL(2, ℤ)) • τ) x = mu τ x := by
  unfold mu
  have hdet1 : (((γ : SL(2, ℤ)) : GL (Fin 2) ℝ)).val.det = 1 := Matrix.SpecialLinearGroup.det_coe _
  have hdet : 0 < (((γ : SL(2, ℤ)) : GL (Fin 2) ℝ)).val.det := by rw [hdet1]; exact one_pos
  rw [show ((((γ : SL(2, ℤ)) • τ : ℍ)) : ℂ) = ↑((((γ : SL(2, ℤ)) : GL (Fin 2) ℝ)) • τ) by simp,
    ← meromorphicOrderAt_comp_smul hdet]
  exact meromorphicOrderAt_congr (realize_smul_eventuallyEq (pres x) γ τ)

theorem mu_nonneg_iff (τ : ℍ) (x : CF Γ) :
    0 ≤ mu τ x ↔
      IsBoundedUnder (· ≤ ·) (𝓝[≠] τ) (fun z : ℍ => ‖realizeOf Γ (x : LaurentSeries ℂ) z‖) := by
  rw [← isBoundedUnder_nhdsNE_coe_iff, mu,
    ← tendsto_nhds_iff_meromorphicOrderAt_nonneg (meromorphicAt_realize' x τ)]
  constructor
  · rintro ⟨c, hc⟩
    exact hc.norm.isBoundedUnder_le
  · intro hb
    by_contra hno
    have hneg : meromorphicOrderAt
        (fun z : ℂ => realizeOf Γ (x : LaurentSeries ℂ) (ofComplex z)) (τ : ℂ) < 0 := by
      rw [tendsto_nhds_iff_meromorphicOrderAt_nonneg (meromorphicAt_realize' x τ), not_le] at hno
      exact hno
    have hcob := (tendsto_cobounded_iff_meromorphicOrderAt_neg (meromorphicAt_realize' x τ)).mpr hneg
    rw [← tendsto_norm_atTop_iff_cobounded] at hcob
    exact Filter.not_isBoundedUnder_of_tendsto_atTop hcob hb

theorem exists_place (τ : ℍ) :
    ∃ (P : AlgebraicCurve.Place ℂ (CF Γ)) (e : ℕ), 0 < e ∧
      (∀ x, x ∈ P.toValuationSubring ↔ 0 ≤ mu τ x) ∧
      ∀ x, x ≠ 0 → mu τ x = (((e : ℤ) * P.ord x : ℤ) : WithTop ℤ) :=
  AlgebraicCurve.Place.exists_of_orderMap (mu τ) (mu_eq_top_iff τ) (mu_mul τ) (mu_add τ)
    (fun c hc => mu_algebraMap τ c hc) (exists_mu_pos τ)

end OrderFunction


end ComplexPlaceDictionaryOfExistence
open ComplexPlaceDictionaryOfExistence
theorem exists_complexPlaceDictionaryOf
    (Γ : Subgroup SL(2, ℤ)) (hT : ModularGroup.T ∈ Γ)
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (hF : F₀ = ModularCurve.qExpFunctionFieldC ℚ Γ) :
    Nonempty (ModularCurve.ComplexPlaceDictionaryOf Γ F₀) := by
  subst hF
  have : Fact (ModularGroup.T ∈ Γ) := ⟨hT⟩
  refine ⟨{ pt := fun τ => (exists_place (Γ := Γ) τ).choose
            ramification := fun τ => (exists_place (Γ := Γ) τ).choose_spec.choose
            ramification_pos := fun τ => (exists_place (Γ := Γ) τ).choose_spec.choose_spec.1
            pt_smul := ?_
            mem_pt_iff := ?_
            meromorphicOrderAt_realizeOf := ?_ }⟩
  · intro γ τ
    apply AlgebraicCurve.Place.ext
    ext x
    rw [((exists_place (Γ := Γ) ((γ : SL(2, ℤ)) • τ)).choose_spec.choose_spec.2.1 x),
      ((exists_place (Γ := Γ) τ).choose_spec.choose_spec.2.1 x), mu_smul]
  · intro τ x
    rw [((exists_place (Γ := Γ) τ).choose_spec.choose_spec.2.1 x), mu_nonneg_iff]
  · intro τ x hx
    exact (exists_place (Γ := Γ) τ).choose_spec.choose_spec.2.2 x hx


/-- The totalized realization is exactly Γ-invariant, including its values at
points where every available denominator vanishes. -/
theorem realizeOf_smul (Γ : Subgroup SL(2, ℤ)) (hT : ModularGroup.T ∈ Γ)
    (x : LaurentSeries ℂ) (γ : Γ) (τ : ℍ) :
    realizeOf Γ x ((γ : SL(2, ℤ)) • τ) = realizeOf Γ x τ := by
  classical
  have hden (k : ℤ) : (denom (γ : SL(2, ℤ)) τ : ℂ) ^ k ≠ 0 :=
    zpow_ne_zero _ (denom_ne_zero _ _)
  have hslash {k : ℤ} (f : ModularForm Γ k) :
      f ((γ : SL(2, ℤ)) • τ) = denom (γ : SL(2, ℤ)) τ ^ k * f τ :=
    SlashInvariantForm.slash_action_eqn_SL'' f γ.2 τ
  by_cases hreg : ∃ p : (k : ℤ) × (ModularForm Γ k × ModularForm Γ k),
      (p.2.2 : ℍ → ℂ) τ ≠ 0 ∧
        x * ((qExpansion 1 (p.2.2 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ) =
          ((qExpansion 1 (p.2.1 : ℍ → ℂ) : PowerSeries ℂ) : LaurentSeries ℂ)
  · obtain ⟨⟨k, f, g⟩, hg, hx⟩ := hreg
    have hg' : g ((γ : SL(2, ℤ)) • τ) ≠ 0 := by
      rw [hslash g]
      exact mul_ne_zero (hden k) hg
    rw [realizeOf_eq_div Γ hT f g x hx _ hg',
      realizeOf_eq_div Γ hT f g x hx _ hg, hslash f, hslash g,
      mul_div_mul_left _ _ (hden k)]
  · rw [realizeOf_of_not Γ x τ hreg]
    apply realizeOf_of_not
    rintro ⟨⟨k, f, g⟩, hg, hx⟩
    have hg' : g τ ≠ 0 := by
      intro h
      apply hg
      rw [hslash g, h, mul_zero]
    exact hreg ⟨⟨k, f, g⟩, hg', hx⟩

/-- The geometric stabilizer forces the expected divisibility of the actual
local ramification. This is one direction of the ramification normalization. -/
theorem ComplexPlaceDictionaryOf.card_stabilizer_dvd_two_mul_ramification
    {Γ : Subgroup SL(2, ℤ)} (hT : ModularGroup.T ∈ Γ)
    {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}
    (D : ComplexPlaceDictionaryOf Γ F₀) (τ : ℍ) :
    (Nat.card (MulAction.stabilizer
      (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) : ℤ) ∣
      2 * (D.ramification τ : ℤ) := by
  let P := D.pt τ
  let F : ℍ → ℂ := realizeOf Γ (P.uniformizer : LaurentSeries ℂ)
  have hΓ : ∀ γ ∈ (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)),
      ∀ z : ℍ, F (γ • z) = F z := by
    intro γ hγ z
    rcases (AbelOrbifoldStabilizer.mem_sup_zpowers_neg_one_iff Γ γ).mp hγ with h | h
    · exact realizeOf_smul Γ hT _ ⟨γ, h⟩ z
    · have he : (-γ) • z = γ • z := by
        rw [← neg_one_mul, mul_smul]
        simp
      have hi := realizeOf_smul Γ hT (P.uniformizer : LaurentSeries ℂ) ⟨-γ, h⟩ z
      simpa only [he] using hi
  have hord := D.meromorphicOrderAt_realizeOf τ P.uniformizer P.uniformizer_ne_zero
  change meromorphicOrderAt (fun z : ℂ => F (ofComplex z)) (τ : ℂ) =
    (((D.ramification τ : ℤ) * P.ord P.uniformizer : ℤ) : WithTop ℤ) at hord
  rw [P.ord_uniformizer, mul_one] at hord
  exact AbelOrbifoldStabilizer.natCard_stabilizer_dvd_two_mul_of_meromorphicOrderAt_eq
    _ F hΓ τ (D.ramification τ : ℤ) hord

/-- A concrete analytic place dictionary for exactly the original ΓH field. -/
noncomputable def complexPlaceDictionaryH (M : ℕ) (H : Subgroup (ZMod M)ˣ) :
    ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H) :=
  (exists_complexPlaceDictionaryOf (CohCarrier.GammaH M H)
    (translation_mem_GammaH M H) (xHFunctionField M H) rfl).some

end ModularCurve
