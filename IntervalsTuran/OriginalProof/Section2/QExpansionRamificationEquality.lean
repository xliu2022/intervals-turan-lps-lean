/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Complete fixed upstream source and source hashes are retained under
verification/resume-work/abel/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionRamificationLocal
public import IntervalsTuran.OriginalProof.Section2.SimpleFieldFiberDegree
public import IntervalsTuran.OriginalProof.Section2.QExpansionInteriorPlaceSurjectivity
public import IntervalsTuran.OriginalProof.Section2.QExpansionOrbitPlaceSeparation

/-! # Exact ramification of the original complex q-expansion field

The actual j subfield supplies the finite fiber degree. Full interior-place
coverage and actual orbit separation identify this fiber with subgroup orbits.
The relative stabilizer index bound is therefore an equality at every orbit.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 6400000
noncomputable section

open IntervalsTuran.OriginalProof.Section2
open UpperHalfPlane AlgebraicCurve Filter IntermediateField
open scoped MatrixGroups Topology Manifold

namespace ModularCurve.ComplexPlaceDictionaryOf.RamEqCard

variable {Γ : Subgroup SL(2, ℤ)} {F₀ : IntermediateField ℚ (LaurentSeries ℚ)}

/-- A genuine transcendental parameter with its proved finite extension. -/
structure JLine (Γ : Subgroup SL(2, ℤ)) (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) where
  x : CF F₀
  hx : (x : LaurentSeries ℂ) = jqModC ℂ
  htr : Transcendental ℂ x
  hfd : FiniteDimensional ℂ⟮x⟯ (CF F₀)

def JLine.degree (J : JLine Γ F₀) : ℕ := Module.finrank ℂ⟮J.x⟯ (CF F₀)

theorem JLine.sum_fiber (J : JLine Γ F₀) (c : ℂ) (S : Finset (Place ℂ (CF F₀)))
    (hS : ∀ W, W ∈ S ↔ 0 < W.ord (J.x - algebraMap ℂ (CF F₀) c)) :
    ∑ W ∈ S, W.ord (J.x - algebraMap ℂ (CF F₀) c) = (J.degree : ℤ) := by
  have := J.hfd
  exact SimpleFieldPlace.sum_ord_sub_eq_finrank J.x J.htr c S hS

theorem nonempty_jLine (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (hF : F₀ = qExpFunctionFieldC ℚ Γ) :
    Nonempty (JLine Γ F₀) := by
  obtain ⟨x, hx⟩ := exists_coe_eq_jqModC Γ F₀ hF
  subst hF
  obtain ⟨htr, hfd⟩ :=
    transcendental_and_finiteDimensional_adjoin_laurentBaseChange_qExpFunctionFieldC_of_coe_eq_jqModC
      ℂ Γ hT x hx
  exact ⟨⟨x, hx, htr, hfd⟩⟩

section Orbits

variable (Γ)

abbrev OrbQ (τ : ℍ) : Type :=
  MulAction.orbitRel.Quotient (pm Γ) (MulAction.orbit SL(2, ℤ) τ)

def rep (τ : ℍ) (q : OrbQ Γ τ) : ℍ := ((q.out : MulAction.orbit SL(2, ℤ) τ) : ℍ)

variable {Γ}

theorem exists_smul_eq_rep (τ : ℍ) (q : OrbQ Γ τ) : ∃ g : SL(2, ℤ), g • τ = rep Γ τ q :=
  MulAction.mem_orbit_iff.mp (q.out : MulAction.orbit SL(2, ℤ) τ).2

theorem jfun_rep (τ : ℍ) (q : OrbQ Γ τ) : jfun (rep Γ τ q) = jfun τ := by
  obtain ⟨g, hg⟩ := exists_smul_eq_rep τ q
  rw [← hg, jfun_smul]

theorem card_stabilizer_rep (τ : ℍ) (q : OrbQ Γ τ) :
    Nat.card (MulAction.stabilizer SL(2, ℤ) (rep Γ τ q)) = Nat.card (MulAction.stabilizer SL(2, ℤ) τ) := by
  obtain ⟨g, hg⟩ := exists_smul_eq_rep τ q
  rw [← hg]
  exact (Nat.card_congr (MulAction.stabilizerEquivStabilizer (rfl : g • τ = g • τ)).toEquiv).symm

theorem exists_mem_pm_smul_rep_eq (τ : ℍ) (σ : ℍ) (hσ : σ ∈ MulAction.orbit SL(2, ℤ) τ) :
    ∃ h ∈ pm Γ, h • rep Γ τ (Quotient.mk _ ⟨σ, hσ⟩) = σ :=
  OrbitStabilizerIndex.exists_smul_out_eq (pm Γ) τ ⟨σ, hσ⟩

theorem two_mul_card_div_two (σ : ℍ) :
    (2 : ℤ) * ((Nat.card (MulAction.stabilizer SL(2, ℤ) σ) / 2 : ℕ) : ℤ) =
      (Nat.card (MulAction.stabilizer SL(2, ℤ) σ) : ℤ) := by
  obtain ⟨m, hm⟩ := two_dvd_card_stabilizer σ
  rw [hm, Nat.mul_div_cancel_left _ two_pos]
  push_cast
  ring

theorem two_le_card_stabilizer_pm (σ : ℍ) : 2 ≤ Nat.card (MulAction.stabilizer (pm Γ) σ) := by
  let n : MulAction.stabilizer (pm Γ) σ :=
    ⟨⟨-1, neg_one_mem_pm Γ⟩, by
      rw [MulAction.mem_stabilizer_iff]
      show ((-1 : SL(2, ℤ))) • σ = σ
      rw [ModularGroup.SL_neg_smul, one_smul]⟩
  have hn : orderOf n = 2 := by
    apply orderOf_eq_prime
    · apply Subtype.ext; apply Subtype.ext
      simp [n]
    · intro h
      have := congrArg (fun γ : MulAction.stabilizer (pm Γ) σ => (((γ : pm Γ) : SL(2, ℤ)) 0 0)) h
      simp [n] at this
  have h := orderOf_dvd_natCard n
  rw [hn] at h
  exact Nat.le_of_dvd Nat.card_pos h

theorem termwise (hT : ModularGroup.T ∈ Γ) (D : ComplexPlaceDictionaryOf Γ F₀) (x : CF F₀)
    (hx : (x : LaurentSeries ℂ) = jqModC ℂ) (σ : ℍ) (c : ℂ) (hc : jfun σ = c) :
    0 < (D.pt σ).ord (x - algebraMap ℂ (CF F₀) c) ∧
      (D.pt σ).ord (x - algebraMap ℂ (CF F₀) c) ≤
        ((pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) σ) : ℤ) ∧
      ((D.pt σ).ord (x - algebraMap ℂ (CF F₀) c) =
          ((pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) σ) : ℤ) →
        2 * D.ramification σ = Nat.card (MulAction.stabilizer (pm Γ) σ)) := by
  subst hc
  set A : ℤ := (D.pt σ).ord (x - algebraMap ℂ (CF F₀) (jfun σ)) with hA
  set B : ℕ := (pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) σ) with hB
  set s : ℕ := Nat.card (MulAction.stabilizer (pm Γ) σ) with hs
  set s₁ : ℕ := Nat.card (MulAction.stabilizer SL(2, ℤ) σ) with hs₁
  set e : ℕ := D.ramification σ with he
  have hApos : 0 < A := ord_pos_of_jfun_eq hT D x hx rfl
  have hAe : A * (e : ℤ) = ((s₁ / 2 : ℕ) : ℤ) := ord_mul_ramification hT D x hx σ
  have hAe2 : 2 * (A * (e : ℤ)) = (s₁ : ℤ) := by rw [hAe]; exact two_mul_card_div_two σ
  have hBs : (B : ℤ) * (s : ℤ) = (s₁ : ℤ) := by
    exact_mod_cast OrbitStabilizerIndex.relIndex_stabilizer_mul_card_stabilizer (pm Γ) σ
  obtain ⟨k, hk⟩ := D.card_stabilizer_dvd_two_mul_ramification hT σ
  have hk' : (2 : ℤ) * (e : ℤ) = (s : ℤ) * k := hk
  have hspos : (0 : ℤ) < (s : ℤ) := by exact_mod_cast (Nat.card_pos (α := MulAction.stabilizer (pm Γ) σ))
  have hepos : (0 : ℤ) < (e : ℤ) := by exact_mod_cast D.ramification_pos σ
  have hkpos : (0 : ℤ) < (k : ℤ) := by
    by_contra hle
    push Not at hle
    have : (s : ℤ) * (k : ℤ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hspos.le hle
    linarith

  have hAkB : A * (k : ℤ) = (B : ℤ) := by
    have h1 : A * (k : ℤ) * (s : ℤ) = (B : ℤ) * (s : ℤ) := by
      calc A * (k : ℤ) * (s : ℤ) = A * ((s : ℤ) * (k : ℤ)) := by ring
        _ = A * (2 * (e : ℤ)) := by rw [hk']
        _ = 2 * (A * (e : ℤ)) := by ring
        _ = (s₁ : ℤ) := hAe2
        _ = (B : ℤ) * (s : ℤ) := hBs.symm
    exact mul_right_cancel₀ hspos.ne' h1
  refine ⟨hApos, ?_, ?_⟩
  · nlinarith
  · intro hAB

    have hk1 : (k : ℤ) = 1 := by
      have : A * (k : ℤ) = A * 1 := by rw [hAkB, ← hAB, mul_one]
      exact mul_left_cancel₀ hApos.ne' this
    have : (2 : ℤ) * (e : ℤ) = (s : ℤ) := by rw [hk', hk1, mul_one]
    exact_mod_cast this

theorem sum_relIndex_eq_index [Γ.FiniteIndex] (τ : ℍ) [Fintype (OrbQ Γ τ)] :
    ∑ q : OrbQ Γ τ, (((pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) (rep Γ τ q)) : ℕ) : ℤ) =
      ((pm Γ).index : ℤ) := by
  have h := OrbitStabilizerIndex.finsum_relIndex_stabilizer_eq_index_negOne_sup Γ τ
  rw [finsum_eq_sum_of_fintype] at h
  have h' : ∑ q : OrbQ Γ τ, (pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) (rep Γ τ q)) =
      (pm Γ).index := by
    rw [← h]
    exact Finset.sum_congr rfl fun q _ => rfl
  exact_mod_cast h'

theorem sum_ord_rep_eq [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ) (hF : F₀ = qExpFunctionFieldC ℚ Γ)
    (D : ComplexPlaceDictionaryOf Γ F₀)
    (hsep : ∀ τ τ' : ℍ, D.pt τ = D.pt τ' → ∃ γ ∈ Γ, γ • τ = τ') (J : JLine Γ F₀)
    (τ : ℍ) [Fintype (OrbQ Γ τ)] :
    ∑ q : OrbQ Γ τ, (D.pt (rep Γ τ q)).ord (J.x - algebraMap ℂ (CF F₀) (jfun τ)) =
      (J.degree : ℤ) := by
  classical
  have hinj : Function.Injective (fun q : OrbQ Γ τ => D.pt (rep Γ τ q)) := by
    intro q₁ q₂ h
    obtain ⟨γ, hγ, hγe⟩ := hsep _ _ h
    have hrel : (MulAction.orbitRel (pm Γ) (MulAction.orbit SL(2, ℤ) τ)) (q₂.out) (q₁.out) := by
      show (q₂.out : MulAction.orbit SL(2, ℤ) τ) ∈
        MulAction.orbit (pm Γ) (q₁.out : MulAction.orbit SL(2, ℤ) τ)
      refine MulAction.mem_orbit_iff.mpr ⟨⟨γ, le_pm Γ hγ⟩, ?_⟩
      apply Subtype.ext
      exact hγe
    calc q₁ = Quotient.mk _ q₁.out := (Quotient.out_eq q₁).symm
      _ = Quotient.mk _ q₂.out := (Quotient.sound hrel).symm
      _ = q₂ := Quotient.out_eq q₂
  have hS : ∀ W, W ∈ Finset.univ.image (fun q : OrbQ Γ τ => D.pt (rep Γ τ q)) ↔
      0 < W.ord (J.x - algebraMap ℂ (CF F₀) (jfun τ)) := by
    intro W
    constructor
    · intro hW
      obtain ⟨q, -, rfl⟩ := Finset.mem_image.mp hW
      exact ord_pos_of_jfun_eq hT D J.x J.hx (jfun_rep τ q)
    · intro hpos

      have hne : J.x - algebraMap ℂ (CF F₀) (jfun τ) ≠ 0 := sub_algebraMap_ne_zero J.x J.hx _
      have hmem_sub : J.x - algebraMap ℂ (CF F₀) (jfun τ) ∈ W.toValuationSubring :=
        Place.mem_of_ord_nonneg W hne hpos.le
      have hmem_c : (algebraMap ℂ (CF F₀) (jfun τ)) ∈ W.toValuationSubring := W.algebraMap_mem' _
      have hxW : J.x ∈ W.toValuationSubring := by
        have := add_mem hmem_sub hmem_c
        simpa using this
      obtain ⟨σ, hσ⟩ := exists_pt_eq_of_mem Γ hT F₀ hF D W J.x J.hx hxW
      have hj : jfun σ = jfun τ :=
        jfun_eq_of_ord_pos hT D J.x J.hx (by rw [hσ]; exact hpos)
      obtain ⟨g, hg⟩ := exists_smul_eq_of_jfun_eq hj
      have hσorb : σ ∈ MulAction.orbit SL(2, ℤ) τ := MulAction.mem_orbit_iff.mpr ⟨g, hg⟩
      obtain ⟨h, hh, hhe⟩ := exists_mem_pm_smul_rep_eq (Γ := Γ) τ σ hσorb
      refine Finset.mem_image.mpr ⟨Quotient.mk _ ⟨σ, hσorb⟩, Finset.mem_univ _, ?_⟩
      calc D.pt (rep Γ τ (Quotient.mk _ ⟨σ, hσorb⟩))
          = D.pt (h • rep Γ τ (Quotient.mk _ ⟨σ, hσorb⟩)) := (pt_smul_of_mem_pm D hh _).symm
        _ = D.pt σ := by rw [hhe]
        _ = W := hσ
  have := J.sum_fiber (jfun τ) (Finset.univ.image fun q : OrbQ Γ τ => D.pt (rep Γ τ q)) hS
  rw [Finset.sum_image (fun q₁ _ q₂ _ h => hinj h)] at this
  exact this

end Orbits

def twoI : ℍ := ⟨2 * Complex.I, by simp⟩

theorem twoI_mem_fd : twoI ∈ ModularGroup.fd := by
  constructor
  · show 1 ≤ Complex.normSq (2 * Complex.I)
    norm_num [Complex.normSq_apply]
  · show |(2 * Complex.I).re| ≤ 1 / 2
    simp

theorem card_stabilizer_twoI : Nat.card (MulAction.stabilizer SL(2, ℤ) twoI) = 2 := by
  have him : (twoI : ℂ).im = 2 := by simp [twoI]
  have hI : twoI ≠ UpperHalfPlane.I := by
    intro h
    have := congrArg (fun z : ℍ => (z : ℂ).im) h
    simp [twoI] at this
  have hρ : twoI ≠ UpperHalfPlane.ρ := by
    intro h
    have h2 : ((twoI : ℍ) : ℂ).im = ((UpperHalfPlane.ρ : ℍ) : ℂ).im := by rw [h]
    rw [him] at h2
    have h3 : ((UpperHalfPlane.ρ : ℍ) : ℂ).im ≤ 1 := by
      have := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ 4 by norm_num)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      simp [UpperHalfPlane.ρ]
      linarith
    linarith
  have hρ' : twoI ≠ (1 : ℝ) +ᵥ UpperHalfPlane.ρ := by
    intro h
    have h2 : ((twoI : ℍ) : ℂ).im = (((1 : ℝ) +ᵥ UpperHalfPlane.ρ : ℍ) : ℂ).im := by rw [h]
    rw [him] at h2
    have h3 : (((1 : ℝ) +ᵥ UpperHalfPlane.ρ : ℍ) : ℂ).im ≤ 1 := by
      have := Real.sqrt_le_sqrt (show (3 : ℝ) ≤ 4 by norm_num)
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at this
      simp [UpperHalfPlane.ρ, UpperHalfPlane.coe_vadd]
      linarith
    linarith
  have hiff : ∀ g : SL(2, ℤ), g ∈ MulAction.stabilizer SL(2, ℤ) twoI ↔
      g ∈ ({1, -1} : Finset SL(2, ℤ)) := by
    intro g
    rw [MulAction.mem_stabilizer_iff, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun hg => ModularGroup.stabilizer_of_ne twoI_mem_fd hg hI hρ hρ', ?_⟩
    rintro (rfl | rfl)
    · exact one_smul _ _
    · rw [ModularGroup.SL_neg_smul, one_smul]
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    (q := fun g => g ∈ ({1, -1} : Finset SL(2, ℤ))) hiff), Nat.card_eq_finsetCard]
  decide

theorem index_le_degree [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ) (hF : F₀ = qExpFunctionFieldC ℚ Γ)
    (D : ComplexPlaceDictionaryOf Γ F₀)
    (hsep : ∀ τ τ' : ℍ, D.pt τ = D.pt τ' → ∃ γ ∈ Γ, γ • τ = τ') (J : JLine Γ F₀) :
    ((pm Γ).index : ℤ) ≤ (J.degree : ℤ) := by
  classical
  haveI : Finite (OrbQ Γ twoI) := OrbitStabilizerIndex.finite_orbitRelQuotient_orbit (pm Γ) twoI
  letI : Fintype (OrbQ Γ twoI) := Fintype.ofFinite _
  rw [← sum_relIndex_eq_index (Γ := Γ) twoI, ← sum_ord_rep_eq hT hF D hsep J twoI]
  refine Finset.sum_le_sum fun q _ => ?_

  have hs₁ : Nat.card (MulAction.stabilizer SL(2, ℤ) (rep Γ twoI q)) = 2 := by
    rw [card_stabilizer_rep, card_stabilizer_twoI]
  have hBs := OrbitStabilizerIndex.relIndex_stabilizer_mul_card_stabilizer (pm Γ) (rep Γ twoI q)
  rw [hs₁] at hBs
  have hs2 := two_le_card_stabilizer_pm (Γ := Γ) (rep Γ twoI q)
  have hB : (pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) (rep Γ twoI q)) ≤ 1 := by
    by_contra hlt
    push Not at hlt
    have : 2 * 2 ≤ (pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) (rep Γ twoI q)) *
        Nat.card (MulAction.stabilizer (pm Γ) (rep Γ twoI q)) := Nat.mul_le_mul hlt hs2
    omega
  have hA := (termwise hT D J.x J.hx (rep Γ twoI q) (jfun twoI) (jfun_rep twoI q)).1
  calc (((pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) (rep Γ twoI q)) : ℕ) : ℤ) ≤ 1 := by
        exact_mod_cast hB
    _ ≤ _ := hA

theorem two_mul_ramification_eq (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (hF : F₀ = qExpFunctionFieldC ℚ Γ)
    (D : ComplexPlaceDictionaryOf Γ F₀)
    (hsep : ∀ τ τ' : ℍ, D.pt τ = D.pt τ' → ∃ γ ∈ Γ, γ • τ = τ')
    (τ : ℍ) :
    2 * D.ramification τ = Nat.card (MulAction.stabilizer (pm Γ) τ) := by
  classical
  obtain ⟨J⟩ := nonempty_jLine Γ hT F₀ hF
  haveI : Finite (OrbQ Γ τ) := OrbitStabilizerIndex.finite_orbitRelQuotient_orbit (pm Γ) τ
  letI : Fintype (OrbQ Γ τ) := Fintype.ofFinite _

  have hle : ∀ q ∈ (Finset.univ : Finset (OrbQ Γ τ)),
      (D.pt (rep Γ τ q)).ord (J.x - algebraMap ℂ (CF F₀) (jfun τ)) ≤
        (((pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) (rep Γ τ q)) : ℕ) : ℤ) :=
    fun q _ => (termwise hT D J.x J.hx (rep Γ τ q) (jfun τ) (jfun_rep τ q)).2.1
  have hge : ∑ q : OrbQ Γ τ, (((pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) (rep Γ τ q)) : ℕ) : ℤ) ≤
      ∑ q : OrbQ Γ τ, (D.pt (rep Γ τ q)).ord (J.x - algebraMap ℂ (CF F₀) (jfun τ)) := by
    rw [sum_relIndex_eq_index (Γ := Γ) τ, sum_ord_rep_eq hT hF D hsep J τ]
    exact index_le_degree hT hF D hsep J
  have heq := (Finset.sum_eq_sum_iff_of_le hle).mp (le_antisymm (Finset.sum_le_sum hle) hge)

  set q₀ : OrbQ Γ τ := Quotient.mk _ ⟨τ, MulAction.mem_orbit_self τ⟩ with hq₀
  obtain ⟨h, hh, hhe⟩ := exists_mem_pm_smul_rep_eq (Γ := Γ) τ τ (MulAction.mem_orbit_self τ)
  have h0 := heq q₀ (Finset.mem_univ _)

  have hpt : D.pt (rep Γ τ q₀) = D.pt τ := by
    rw [← (pt_smul_of_mem_pm D hh (rep Γ τ q₀)), hhe]
  have hrel : (pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) (rep Γ τ q₀)) =
      (pm Γ).relIndex (MulAction.stabilizer SL(2, ℤ) τ) := by
    rw [← OrbitStabilizerIndex.relIndex_stabilizer_smul_of_mem (pm Γ) hh (rep Γ τ q₀), hhe]
  rw [hpt, hrel] at h0
  exact (termwise hT D J.x J.hx τ (jfun τ) rfl).2.2 h0

end ModularCurve.ComplexPlaceDictionaryOf.RamEqCard

namespace ModularCurve.ComplexPlaceDictionaryOf

/-- Exact normalization for a finite-index subgroup with a separating place map. -/
theorem two_mul_ramification_eq_card_stabilizer
    (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (hT : ModularGroup.T ∈ Γ)
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) (hF : F₀ = qExpFunctionFieldC ℚ Γ)
    (D : ComplexPlaceDictionaryOf Γ F₀)
    (hsep : ∀ τ τ' : ℍ, D.pt τ = D.pt τ' → ∃ γ ∈ Γ, γ • τ = τ')
    (τ : ℍ) :
    2 * D.ramification τ =
      Nat.card (MulAction.stabilizer (Γ ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) :=
  RamEqCard.two_mul_ramification_eq Γ hT F₀ hF D hsep τ

/-- The exact normalization for the original ΓH field, with actual orbit
separation and no external comparison hypothesis. -/
theorem two_mul_ramification_eq_card_stabilizer_gammaH
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH M H) (xHFunctionField M H)) (τ : ℍ) :
    2 * D.ramification τ =
      Nat.card (MulAction.stabilizer
        (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) := by
  have : (CohCarrier.GammaH M H).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH M H)
  exact two_mul_ramification_eq_card_stabilizer (CohCarrier.GammaH M H)
    (translation_mem_GammaH M H) (xHFunctionField M H) rfl D
    (fun z w h => (D.pt_eq_pt_iff_gammaH M H z w).mp h) τ

end ModularCurve.ComplexPlaceDictionaryOf

namespace ModularCurve

/-- The canonical original-field dictionary has exactly the orbifold ramification. -/
theorem complexPlaceDictionaryH_two_mul_ramification
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (τ : ℍ) :
    2 * (complexPlaceDictionaryH M H).ramification τ =
      Nat.card (MulAction.stabilizer
        (CohCarrier.GammaH M H ⊔ Subgroup.zpowers (-1 : SL(2, ℤ)) : Subgroup SL(2, ℤ)) τ) :=
  ComplexPlaceDictionaryOf.two_mul_ramification_eq_card_stabilizer_gammaH
    M H (complexPlaceDictionaryH M H) τ

end ModularCurve
