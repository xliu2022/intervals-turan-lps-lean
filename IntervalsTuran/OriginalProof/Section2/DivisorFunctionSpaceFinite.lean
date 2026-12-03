/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and new finite-dimensional induction copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The local residue calculation is adapted from the fixed upstream source retained at
verification/hdimension-work/finite/upstream/P2M/Sol/S_AlgebraicCurve_finiteDimensional_lSpace.lean.txt.
The induction below uses a degree-one place and principal-divisor degree zero;
it does not assume finite-dimensional L(0) or any Riemann-Roch theorem.
-/
module

public import IntervalsTuran.OriginalProof.Section2.DivisorFunctionSpace
public import IntervalsTuran.OriginalProof.Section2.AlgebraicCurveStructure
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Finiteness.Finsupp

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem Divisor.degree_nonneg_of_nonneg {D : Divisor K F}
    (hD : 0 ≤ D) : 0 ≤ Divisor.degree D := by
  rw [Divisor.degree_eq_sum]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (hD v) (Int.natCast_nonneg _)

theorem lSpace_eq_bot_of_degree_neg [HasPrincipalDivisors K F]
    {D : Divisor K F} (hD : Divisor.degree D < 0) : LSpace D = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  rw [Submodule.mem_bot]
  by_contra hf0
  obtain ⟨P, hPord, hPdeg⟩ := HasPrincipalDivisors.exists_divisor (K := K) f hf0
  have heff : 0 ≤ P + D := by
    intro v
    change 0 ≤ (P + D) v
    rw [Finsupp.add_apply, hPord]
    have h := (mem_lSpace_iff_ord.mp hf).resolve_left hf0 v
    linarith
  have hdegPD := Divisor.degree_nonneg_of_nonneg heff
  rw [map_add, hPdeg, zero_add] at hdegPD
  omega

namespace Place

variable (v : Place K F)

theorem mk_mem_maximalIdeal_iff_ord {f : F} (hf : f ∈ v.toValuationSubring) :
    (⟨f, hf⟩ : v.toValuationSubring) ∈ IsLocalRing.maximalIdeal v.toValuationSubring
      ↔ f = 0 ∨ 0 < v.ord f := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro hu
    rcases eq_or_ne f 0 with rfl | hf0
    · exact Or.inl rfl
    · refine Or.inr ?_
      rcases lt_or_eq_of_le (v.ord_nonneg_of_mem hf) with h | h
      · exact h
      ·
        exfalso
        apply hu
        rw [← v.adicValuation_coe_eq_one_iff ⟨f, hf⟩]
        show v.adicValuation f = 1
        rw [v.adicValuation_eq_exp_neg_ord hf0, ← h, neg_zero, WithZero.exp_zero]
  · intro h hu
    have hne : f ≠ 0 := fun h0 => hu.ne_zero (Subtype.ext h0)
    have h0 : v.ord f = 0 := by
      obtain ⟨u, hu'⟩ := hu
      have hcoe : f = ((u : v.toValuationSubring) : F) := by rw [hu']
      rw [hcoe]; exact v.ord_coe_unit u
    rcases h with rfl | hpos
    · exact hne rfl
    · omega


end Place

theorem exists_residueMap_ker (D : Divisor K F) (P : Place K F) :
    ∃ φ : LSpace D →ₗ[K] P.ResidueField,
      LinearMap.ker φ = (LSpace (D - Finsupp.single P 1)).comap (LSpace D).subtype := by
  classical
  set E : Divisor K F := D - Finsupp.single P 1 with hE
  have hEP : E P = D P - 1 := by rw [hE, Finsupp.sub_apply, Finsupp.single_eq_same]
  have hEv : ∀ v, v ≠ P → E v = D v := by
    intro v hv; rw [hE, Finsupp.sub_apply, Finsupp.single_eq_of_ne hv, sub_zero]

  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible P.toValuationSubring
  set t : F := (π : F) with ht
  have ht0 : t ≠ 0 := by
    simpa [ht, ne_eq, ZeroMemClass.coe_eq_zero] using hπ.ne_zero
  have ht1 : P.ord t = 1 := P.ord_coe_irreducible hπ
  have htn0 : t ^ (D P) ≠ 0 := zpow_ne_zero _ ht0

  have hordmul : ∀ {g : F}, g ≠ 0 → P.ord (t ^ (D P) * g) = D P + P.ord g := by
    intro g hg
    rw [P.ord_mul htn0 hg, P.ord_zpow, ht1, mul_one]

  have hmem : ∀ g : F, g ∈ LSpace D → t ^ (D P) * g ∈ P.toValuationSubring := by
    intro g hg
    rcases eq_or_ne g 0 with rfl | hg0
    · simp
    · refine P.mem_of_ord_nonneg (mul_ne_zero htn0 hg0) ?_
      rw [hordmul hg0]
      have := (mem_lSpace_iff_ord.mp hg).resolve_left hg0 P
      linarith

  let ψ : LSpace D →ₗ[K] P.toValuationSubring :=
    { toFun := fun f => ⟨t ^ (D P) * (f : F), hmem _ f.2⟩
      map_add' := by intro f g; apply Subtype.ext; push_cast; ring
      map_smul' := by
        intro c f; apply Subtype.ext
        simp only [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def, MulMemClass.coe_mul,
          Place.coe_algebraMap]
        ring }

  let res : P.toValuationSubring →ₗ[K] P.ResidueField :=
    (Algebra.linearMap P.toValuationSubring P.ResidueField).restrictScalars K
  have hres : ∀ x : P.toValuationSubring, res x = IsLocalRing.residue _ x := by
    intro x
    show (Algebra.linearMap P.toValuationSubring P.ResidueField).restrictScalars K x = _
    rw [LinearMap.restrictScalars_apply, Algebra.linearMap_apply,
      IsLocalRing.ResidueField.algebraMap_eq]
  let φ : LSpace D →ₗ[K] P.ResidueField := res ∘ₗ ψ

  have hphi : ∀ f : LSpace D, φ f = 0 ↔
      (⟨t ^ (D P) * (f : F), hmem _ f.2⟩ : P.toValuationSubring)
        ∈ IsLocalRing.maximalIdeal P.toValuationSubring := by
    intro f
    rw [show φ f = IsLocalRing.residue P.toValuationSubring ⟨t ^ (D P) * (f : F), hmem _ f.2⟩
          from hres (ψ f),
      IsLocalRing.residue_eq_zero_iff]

  have hED : E ≤ D := by
    rw [Finsupp.le_def]; intro v; rw [hE, Finsupp.sub_apply]
    have : (0 : ℤ) ≤ Finsupp.single P 1 v := by
      rcases eq_or_ne v P with rfl | hv
      · simp
      · simp [Finsupp.single_eq_of_ne hv]
    linarith
  have hsub : LSpace E ≤ LSpace D := lSpace_mono hED
  have hker : LinearMap.ker φ = (LSpace E).comap (LSpace D).subtype := by
    ext f
    simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    rw [hphi f, P.mk_mem_maximalIdeal_iff_ord]
    rcases eq_or_ne (f : F) 0 with hf0 | hf0
    ·
      simp only [hf0, mul_zero, true_or, true_iff]
      exact (LSpace E).zero_mem
    ·
      rw [mem_lSpace_iff_ord]
      have hfD := (mem_lSpace_iff_ord.mp f.2).resolve_left hf0
      constructor
      · rintro (h | h)
        · exact absurd h (mul_ne_zero htn0 hf0)
        · refine Or.inr (fun v => ?_)
          rcases eq_or_ne v P with rfl | hv
          · rw [hEP]; rw [hordmul hf0] at h; omega
          · rw [hEv v hv]; exact hfD v
      · rintro (h | h)
        · exact absurd h hf0
        · refine Or.inr ?_
          have hP := h P
          rw [hEP] at hP
          rw [hordmul hf0]; omega

  exact ⟨φ, hker⟩

theorem lSpace_sub_single_le (D : Divisor K F) (P : Place K F) :
    LSpace (D - Finsupp.single P 1) ≤ LSpace D := by
  apply lSpace_mono
  intro v
  simp only [Finsupp.sub_apply]
  have h : (0 : ℤ) ≤ Finsupp.single P 1 v := by
    by_cases hv : v = P
    · simp [hv]
    · simp [Finsupp.single_eq_of_ne hv]
  omega

theorem finite_and_ell_le_of_sub_single (D : Divisor K F) (P : Place K F)
    [Module.Finite K P.ResidueField]
    [Module.Finite K (LSpace (D - Finsupp.single P 1))] :
    Module.Finite K (LSpace D) ∧ ell D ≤ ell (D - Finsupp.single P 1) + P.deg := by
  obtain ⟨φ, hker⟩ := exists_residueMap_ker D P
  let e : LinearMap.ker φ ≃ₗ[K] LSpace (D - Finsupp.single P 1) :=
    (LinearEquiv.ofEq _ _ hker).trans
      (Submodule.comapSubtypeEquivOfLe (lSpace_sub_single_le D P))
  have : Module.Finite K (LinearMap.ker φ) := Module.Finite.equiv e.symm
  have : Module.Finite K (LSpace D ⧸ LinearMap.ker φ) :=
    Module.Finite.equiv φ.quotKerEquivRange.symm
  have : Module.Finite K (LSpace D) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker φ)
  refine ⟨inferInstance, ?_⟩
  have hdim := Submodule.finrank_quotient_add_finrank (LinearMap.ker φ)
  have hk : finrank K (LinearMap.ker φ) = ell (D - Finsupp.single P 1) := e.finrank_eq
  have hq : finrank K (LSpace D ⧸ LinearMap.ker φ) ≤ P.deg := by
    rw [φ.quotKerEquivRange.finrank_eq]
    exact Submodule.finrank_le (LinearMap.range φ)
  change finrank K (LSpace D) ≤ _
  omega

theorem finite_and_ell_bound_of_place [HasPrincipalDivisors K F]
    (P : Place K F) [Module.Finite K P.ResidueField] (hP : P.deg = 1)
    (D : Divisor K F) :
    Module.Finite K (LSpace D) ∧ ell D ≤ (Divisor.degree D + 1).toNat := by
  suffices h : ∀ n : ℕ, ∀ E : Divisor K F, (Divisor.degree E + 1).toNat = n →
      Module.Finite K (LSpace E) ∧ ell E ≤ (Divisor.degree E + 1).toNat from
    h _ D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE
    by_cases hneg : Divisor.degree E < 0
    · have hb : LSpace E = ⊥ := lSpace_eq_bot_of_degree_neg hneg
      constructor
      · rw [hb]; infer_instance
      · change finrank K (LSpace E) ≤ _
        rw [hb, finrank_bot]
        exact Nat.zero_le _
    · let E' := E - Finsupp.single P 1
      have hd : Divisor.degree E' = Divisor.degree E - 1 := by
        simp only [E', map_sub, Divisor.degree_single, hP, Nat.cast_one, mul_one]
      have hlt : (Divisor.degree E' + 1).toNat < n := by
        rw [hd]
        omega
      obtain ⟨hfin, hbound⟩ := ih _ hlt E' rfl
      have := hfin
      obtain ⟨hfinE, hstep⟩ := finite_and_ell_le_of_sub_single E P
      refine ⟨hfinE, ?_⟩
      change ell E ≤ ell E' + P.deg at hstep
      rw [hP] at hstep
      rw [hd] at hbound
      omega

theorem finiteDimensional_lSpace_of_place [HasPrincipalDivisors K F]
    (P : Place K F) [Module.Finite K P.ResidueField] (hP : P.deg = 1)
    (D : Divisor K F) : Module.Finite K (LSpace D) :=
  (finite_and_ell_bound_of_place P hP D).1

theorem ell_le_degree_add_one_of_place [HasPrincipalDivisors K F]
    (P : Place K F) [Module.Finite K P.ResidueField] (hP : P.deg = 1)
    {D : Divisor K F} (hD : 0 ≤ Divisor.degree D) :
    (ell D : ℤ) ≤ Divisor.degree D + 1 := by
  have h := (finite_and_ell_bound_of_place P hP D).2
  omega

/-- A single place of positive finite residue degree already forces all divisor
function spaces to be finite dimensional. No finite-dimensionality of L(0)
is assumed. -/
theorem finiteDimensional_lSpace_of_finite_residue [HasPrincipalDivisors K F]
    (P : Place K F) [Module.Finite K P.ResidueField] (D : Divisor K F) :
    Module.Finite K (LSpace D) := by
  have hP : 0 < P.deg := Module.finrank_pos
  suffices h : ∀ n : ℕ, ∀ E : Divisor K F, (Divisor.degree E + 1).toNat = n →
      Module.Finite K (LSpace E) from h _ D rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro E hE
    by_cases hneg : Divisor.degree E < 0
    · rw [lSpace_eq_bot_of_degree_neg hneg]
      infer_instance
    · let E' := E - Finsupp.single P 1
      have hd : Divisor.degree E' = Divisor.degree E - P.deg := by
        simp only [E', map_sub, Divisor.degree_single, one_mul]
      have hlt : (Divisor.degree E' + 1).toNat < n := by
        rw [hd]
        omega
      have := ih _ hlt E' rfl
      exact (finite_and_ell_le_of_sub_single E P).1

/-- The original curve assumptions provide the finite residue of any place. -/
theorem finiteDimensional_lSpace [IsCurveOver K F] [Nonempty (Place K F)]
    (D : Divisor K F) : Module.Finite K (LSpace D) := by
  let P : Place K F := Classical.choice inferInstance
  have := IsCurveOver.finite_residueField P
  exact finiteDimensional_lSpace_of_finite_residue P D

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
