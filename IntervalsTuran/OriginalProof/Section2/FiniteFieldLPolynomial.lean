/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ZetaLPolynomialAlgebra
public import IntervalsTuran.OriginalProof.Section2.PerfectWeilRiemannRoch
public import IntervalsTuran.OriginalProof.Section2.FiniteLinearSystems
public import IntervalsTuran.OriginalProof.Section2.FiniteConstantPicard

/-! # The integral L-polynomial from the native curve divisor spaces

The proof partitions actual effective divisors into the actual Picard group,
counts each linear system using its projective space, and applies the proved
Riemann–Roch theorem. A degree-one divisor is an explicit geometric input; the
q-expansion application supplies it by the actual rational cusp.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators IntermediateField

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.LPolynomial

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem ell_eq_of_isPrincipal_sub {D E : Divisor K F} (h : Divisor.IsPrincipal (D - E)) :
    ell D = ell E := by
  obtain ⟨z, hz, hP⟩ := h
  have := PerfectWeilRiemannRoch.ell_add_eq_of_ord_eq hz hP E
  rwa [add_sub_cancel] at this

theorem degree_eq_zero_of_isPrincipal [HasPrincipalDivisors K F] {P : Divisor K F}
    (h : Divisor.IsPrincipal P) : Divisor.degree P = 0 := by
  obtain ⟨z, hz, hP⟩ := h
  obtain ⟨D, hD, hdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) z hz
  have : D = P := Finsupp.ext fun v => by rw [hD v, hP v]
  rwa [this] at hdeg

theorem mk_eq_mk_iff (x y : Divisor.degZero (K := K) (F := F)) :
    Pic0.mk x = Pic0.mk y ↔ Divisor.IsPrincipal ((x : Divisor K F) - (y : Divisor K F)) := by
  show (QuotientAddGroup.mk x : Pic0 K F) = QuotientAddGroup.mk y ↔ _
  rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
  show -(x : Divisor K F) + y ∈ Divisor.principal ↔ _
  rw [neg_add_eq_sub, ← neg_sub, neg_mem_iff]
  rfl

section Count

variable [IsCurveOver K F] [Nonempty (Place K F)]

abbrev Eff (n : ℕ) : Type _ :=
  {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)}

abbrev LinSys (C : Divisor K F) : Type _ :=
  {D : Divisor K F // 0 ≤ D ∧ Divisor.IsPrincipal (D - C)}

theorem card_eff_zero : Nat.card (Eff (K := K) (F := F) 0) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun D E => Subtype.ext ?_⟩, ⟨⟨0, le_rfl, by simp⟩⟩⟩
  have hD : (D : Divisor K F) = 0 := by
    by_contra h
    have := PerfectWeilRiemannRoch.degree_pos_of_nonneg_of_ne_zero D.2.1 h
    rw [D.2.2] at this
    simp at this
  have hE : (E : Divisor K F) = 0 := by
    by_contra h
    have := PerfectWeilRiemannRoch.degree_pos_of_nonneg_of_ne_zero E.2.1 h
    rw [E.2.2] at this
    simp at this
  rw [hD, hE]

theorem finite_linSys [Finite K] (hC : ConstantsAreBase K F) (C : Divisor K F) :
    Finite (LinSys C) := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  have h := CardLinearSystem.main hC C
  rw [@Nat.card_eq_zero_of_infinite _ hinf, mul_zero, zero_add] at h
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hell : ell C = 0 := by
    rcases Nat.pow_eq_one.mp h.symm with h1 | h1
    · omega
    · exact h1
  obtain ⟨⟨D, hD0, f, hf, hfD⟩⟩ := (inferInstance : Nonempty (LinSys C))
  have hmem : f ∈ LSpace C := by
    rw [mem_lSpace_iff_ord]
    refine Or.inr fun v => ?_
    have h1 := (Finsupp.le_def.mp hD0) v
    have h2 := hfD v
    simp only [Finsupp.coe_zero, Pi.zero_apply, Finsupp.coe_sub, Pi.sub_apply] at h1 h2
    linarith
  haveI : FiniteDimensional K (LSpace (0 : Divisor K F)) := by
    have hC' : LSpace (0 : Divisor K F) = LinearMap.range (Algebra.linearMap K F) := hC
    rw [hC']
    infer_instance
  haveI : FiniteDimensional K (LSpace C) := finiteDimensional_lSpace C
  have hpos : 0 < ell C :=
    Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨f, hmem⟩, fun h0 => hf (congrArg Subtype.val h0)⟩
  omega

theorem exists_W [PerfectField K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) (hC : ConstantsAreBase K F) :
    ∃ W : Divisor K F, Divisor.degree W = 2 * (genusFF K F : ℤ) - 2 ∧
      ∀ D : Divisor K F, (ell D : ℤ) - (ell (W - D) : ℤ) =
        Divisor.degree D + 1 - (genusFF K F : ℤ) := by
  obtain ⟨W, hW⟩ := exists_weilCanonical_riemannRoch_of_perfectField_of_exists_transcendental hfg hC
  refine ⟨W, ?_, hW⟩
  have h0 := hW 0
  have hW' := hW W
  rw [sub_zero, map_zero, ell_zero_eq_one_of_constantsAreBase hC] at h0
  rw [sub_self, ell_zero_eq_one_of_constantsAreBase hC] at hW'
  push_cast at h0 hW'
  linarith

variable (D₁ : {D : Divisor K F // Divisor.degree D = 1})

def toDegZero (D : Divisor K F) : Divisor.degZero (K := K) (F := F) :=
  ⟨D - Divisor.degree D • (D₁ : Divisor K F), by
    rw [Divisor.mem_degZero, map_sub, map_zsmul, D₁.2, smul_eq_mul, mul_one, sub_self]⟩

omit [IsCurveOver K F] in
@[scoped simp] theorem coe_toDegZero (D : Divisor K F) :
    (toDegZero D₁ D : Divisor K F) = D - Divisor.degree D • (D₁ : Divisor K F) := rfl

def cls (D : Divisor K F) : Pic0 K F := Pic0.mk (toDegZero D₁ D)

def rep (c : Pic0 K F) (n : ℤ) : Divisor K F :=
  ((Pic0.mk_surjective c).choose : Divisor K F) + n • (D₁ : Divisor K F)

omit [IsCurveOver K F] in
theorem degree_rep (c : Pic0 K F) (n : ℤ) : Divisor.degree (rep D₁ c n) = n := by
  have h : Divisor.degree ((Pic0.mk_surjective c).choose : Divisor K F) = 0 :=
    (Pic0.mk_surjective c).choose.2
  rw [rep, map_add, map_zsmul, D₁.2, h, smul_eq_mul, mul_one, zero_add]

omit [IsCurveOver K F] in

theorem cls_eq_iff {D : Divisor K F} {n : ℤ} (hD : Divisor.degree D = n) (c : Pic0 K F) :
    cls D₁ D = c ↔ Divisor.IsPrincipal (D - rep D₁ c n) := by
  conv_lhs => rw [← (Pic0.mk_surjective c).choose_spec]
  rw [cls, mk_eq_mk_iff, coe_toDegZero, hD, rep]
  congr! 1
  abel

def effEquiv (n : ℕ) :
    Eff (K := K) (F := F) n ≃ Σ c : Pic0 K F, LinSys (rep D₁ c n) :=
  (Equiv.sigmaFiberEquiv fun D : Eff (K := K) (F := F) n => cls D₁ (D : Divisor K F)).symm.trans
    (Equiv.sigmaCongrRight fun c =>
      { toFun := fun D => ⟨(D.1 : Divisor K F), D.1.2.1, (cls_eq_iff D₁ D.1.2.2 c).mp D.2⟩
        invFun := fun D =>
          have hdeg : Divisor.degree (D.1 : Divisor K F) = n := by
            have := degree_eq_zero_of_isPrincipal D.2.2
            rw [map_sub, degree_rep] at this
            linarith
          ⟨⟨D.1, D.2.1, hdeg⟩, (cls_eq_iff D₁ hdeg c).mpr D.2.2⟩
        left_inv := fun D => Subtype.ext (Subtype.ext rfl)
        right_inv := fun D => Subtype.ext rfl })

theorem card_eff_eq_sum [Finite K] [Fintype (Pic0 K F)] (hC : ConstantsAreBase K F) (n : ℕ) :
    Nat.card (Eff (K := K) (F := F) n) = ∑ c : Pic0 K F, Nat.card (LinSys (rep D₁ c n)) := by
  haveI : ∀ c : Pic0 K F, Finite (LinSys (rep D₁ c (n : ℤ))) := fun c => finite_linSys hC _
  rw [Nat.card_congr (effEquiv D₁ n), Nat.card_sigma]

theorem H1 [Finite K] [Fintype (Pic0 K F)] (hC : ConstantsAreBase K F) (n : ℕ) :
    ((Nat.card K : ℤ) - 1) * Nat.card (Eff (K := K) (F := F) n) + Nat.card (Pic0 K F) =
      ∑ c : Pic0 K F, (Nat.card K : ℤ) ^ ell (rep D₁ c n) := by
  have hq : 1 ≤ Nat.card K := Nat.card_pos
  have hc : ∀ c : Pic0 K F,
      ((Nat.card K : ℤ) - 1) * Nat.card (LinSys (rep D₁ c (n : ℤ))) + 1 =
        (Nat.card K : ℤ) ^ ell (rep D₁ c n) := fun c => by
    have := CardLinearSystem.main hC (rep D₁ c n)
    have h2 : ((Nat.card K - 1 : ℕ) : ℤ) = (Nat.card K : ℤ) - 1 := by push_cast [hq]; ring
    rw [← h2]
    exact_mod_cast this
  rw [card_eff_eq_sum D₁ hC n, Nat.cast_sum, Finset.mul_sum,
    Nat.card_eq_fintype_card (α := Pic0 K F), ← Finset.sum_congr rfl fun c _ => hc c,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

theorem H2 [PerfectField K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) (hC : ConstantsAreBase K F)
    [Fintype (Pic0 K F)] (n : ℕ) (hn : 2 * genusFF K F ≤ n + 1) :
    ∑ c : Pic0 K F, (Nat.card K : ℤ) ^ ell (rep D₁ c n) =
      Nat.card (Pic0 K F) * (Nat.card K : ℤ) ^ (n + 1 - genusFF K F) := by
  obtain ⟨W, hdegW, hRR⟩ := exists_W hfg hC
  have hc : ∀ c : Pic0 K F, ell (rep D₁ c n) = n + 1 - genusFF K F := fun c => by
    have h1 := hRR (rep D₁ c n)
    have h2 : ell (W - rep D₁ c n) = 0 := by
      apply ell_eq_zero_of_degree_neg
      rw [map_sub, hdegW, degree_rep]
      omega
    rw [h2, degree_rep] at h1
    push_cast at h1
    omega
  simp_rw [hc]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card (α := Pic0 K F)]

theorem H3 [PerfectField K]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) (hC : ConstantsAreBase K F)
    [Fintype (Pic0 K F)] (n : ℕ) (hn : n + 2 ≤ 2 * genusFF K F) :
    (Nat.card K : ℤ) ^ (genusFF K F - 1) *
        ∑ c : Pic0 K F, (Nat.card K : ℤ) ^ ell (rep D₁ c n) =
      (Nat.card K : ℤ) ^ n *
        ∑ c : Pic0 K F,
          (Nat.card K : ℤ) ^ ell (rep D₁ c ((2 * genusFF K F - 2 - n : ℕ) : ℤ)) := by
  obtain ⟨W, hdegW, hRR⟩ := exists_W hfg hC
  set g := genusFF K F with hg
  set m : ℕ := 2 * g - 2 - n with hm
  have hmn : (m : ℤ) + n = 2 * (g : ℤ) - 2 := by rw [hm]; omega

  set w₀ : Pic0 K F := cls D₁ W with hw₀
  have hkey : ∀ c : Pic0 K F, ell (rep D₁ (w₀ - c) m) = ell (W - rep D₁ c n) := by
    intro c
    apply ell_eq_of_isPrincipal_sub

    have h1 : cls D₁ (rep D₁ (w₀ - c) (m : ℤ) + rep D₁ c n) = w₀ := by
      have e1 := (cls_eq_iff D₁ (degree_rep D₁ (w₀ - c) (m : ℤ)) (w₀ - c)).mpr
        (by rw [sub_self]; exact ⟨1, one_ne_zero, fun v => by simp⟩)
      have e2 := (cls_eq_iff D₁ (degree_rep D₁ c (n : ℤ)) c).mpr
        (by rw [sub_self]; exact ⟨1, one_ne_zero, fun v => by simp⟩)
      have hadd : cls D₁ (rep D₁ (w₀ - c) (m : ℤ) + rep D₁ c n) =
          cls D₁ (rep D₁ (w₀ - c) (m : ℤ)) + cls D₁ (rep D₁ c n) := by
        rw [cls, cls, cls, ← Pic0.mk_add]
        congr 1
        apply Subtype.ext
        simp only [coe_toDegZero, AddSubgroup.coe_add, map_add, degree_rep]
        rw [add_smul]
        abel
      rw [hadd, e1, e2, sub_add_cancel]
    have h2 := (cls_eq_iff D₁ (n := 2 * (g : ℤ) - 2) (by
      rw [map_add, degree_rep, degree_rep, hmn]) w₀).mp h1
    have h3 : Divisor.IsPrincipal (W - rep D₁ w₀ (2 * (g : ℤ) - 2)) :=
      (cls_eq_iff D₁ hdegW w₀).mp rfl
    obtain ⟨f₂, hf₂, hP₂⟩ := h2
    obtain ⟨f₃, hf₃, hP₃⟩ := h3
    refine ⟨f₂ * f₃⁻¹, mul_ne_zero hf₂ (inv_ne_zero hf₃), fun v => ?_⟩
    rw [v.ord_mul hf₂ (inv_ne_zero hf₃), Place.ord_inv, ← hP₂ v, ← hP₃ v]
    simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_add, Pi.add_apply]
    ring

  have hexp : ∀ c : Pic0 K F, (g - 1) + ell (rep D₁ c n) = n + ell (rep D₁ (w₀ - c) m) := by
    intro c
    have h1 := hRR (rep D₁ c n)
    rw [degree_rep, ← hkey c] at h1
    omega
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.subLeft w₀) _ _ fun c => ?_
  rw [← pow_add, ← pow_add, hexp c, Equiv.subLeft_apply]

end Count

theorem main [Finite K] [IsCurveOver K F] [Nonempty (Place K F)]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hC : ConstantsAreBase K F) (hD₁ : ∃ D : Divisor K F, Divisor.degree D = 1) :
    ∃ L : Polynomial ℤ,
      L.natDegree ≤ 2 * genusFF K F ∧
      L.coeff 0 = 1 ∧
      (∀ i ≤ 2 * genusFF K F,
        L.coeff (2 * genusFF K F - i) * (Nat.card K : ℤ) ^ i =
          (Nat.card K : ℤ) ^ genusFF K F * L.coeff i) ∧
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card K : ℤ) * PowerSeries.X) *
          PowerSeries.mk (fun n : ℕ =>
            (Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} : ℤ)) =
        (L : PowerSeries ℤ) := by
  haveI : Finite (Pic0 K F) := Pic0.finite_of_exists_transcendental K F hfg
  letI : Fintype (Pic0 K F) := Fintype.ofFinite _
  obtain ⟨D₁, hD₁⟩ := hD₁
  have hq1 : (Nat.card K : ℤ) - 1 ≠ 0 := by
    have : 1 < Nat.card K := Finite.one_lt_card
    omega
  exact lpoly_of_counts (Nat.card K : ℤ) (Nat.card (Pic0 K F)) hq1 (genusFF K F)
    (fun n => (Nat.card (Eff (K := K) (F := F) n) : ℤ))
    (fun n => ∑ c : Pic0 K F, (Nat.card K : ℤ) ^ ell (rep ⟨D₁, hD₁⟩ c n))
    (fun n => H1 ⟨D₁, hD₁⟩ hC n) (fun n hn => H2 ⟨D₁, hD₁⟩ hfg hC n hn)
    (fun n hn => H3 ⟨D₁, hD₁⟩ hfg hC n hn)
    (show (Nat.card (Eff (K := K) (F := F) 0) : ℤ) = 1 by exact_mod_cast card_eff_zero)


end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.LPolynomial

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

/-- The native effective-divisor zeta series has an integral numerator with the
Riemann–Roch coefficient functional equation. -/
theorem exists_LPolynomial_of_exists_transcendental_of_degree_one
    {K F : Type*} [Field K] [Finite K] [Field F] [Algebra K F]
    (hfg : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hC : ConstantsAreBase K F)
    (hD₁ : ∃ D : Divisor K F, Divisor.degree D = 1) :
    ∃ L : Polynomial ℤ,
      L.natDegree ≤ 2 * genusFF K F ∧ L.coeff 0 = 1 ∧
      (∀ i ≤ 2 * genusFF K F,
        L.coeff (2 * genusFF K F - i) * (Nat.card K : ℤ) ^ i =
          (Nat.card K : ℤ) ^ genusFF K F * L.coeff i) ∧
      (1 - PowerSeries.X) * (1 - PowerSeries.C (Nat.card K : ℤ) * PowerSeries.X) *
          PowerSeries.mk (fun n : ℕ =>
            (Nat.card {D : Divisor K F // 0 ≤ D ∧ Divisor.degree D = (n : ℤ)} : ℤ)) =
        (L : PowerSeries ℤ) := by
  letI : IsCurveOver K F := isCurveOver_of_perfectField_of_exists_transcendental hfg
  obtain ⟨x, hx, hfin⟩ := hfg
  have hplace := exists_place_of_perfectField_of_transcendental hx hfin
  letI : Nonempty (Place K F) := hplace
  exact LPolynomial.main ⟨x, hx, hfin⟩ hC hD₁

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
