/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/resume-work/torsion/reduction-upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.RegularProlongationDimension

/-! # Uniqueness of the valuation ring in a regular prolongation

The common coefficient and residue-independence lemmas are reused from
`RegularProlongationDimension`. The strengthened covering argument and the
entire valuation-uniqueness proof are retained from the pinned supplier.
-/

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RegularProlongation
open IsLocalRing AJDFXA
open scoped AJDFXA

namespace AJDFXU
variable {L : Type*} [Field L] {A : ValuationSubring L}
variable {F : Type*} [Field F] [Algebra L F]
variable {Fbar : Type*} [Field Fbar] [Algebra (ResidueField A) Fbar]

section covering

variable (R : RegularProlongation A F Fbar) (x : R.integers)
  (hx : Transcendental (ResidueField A) (R.residue x))
  {n : ℕ} (y : Fin n → R.integers)
  (hy : LinearIndependent (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar))
    (fun i => R.residue (y i)))

include hx hy in

theorem exists_unit_mul_mem_span
    [FiniteDimensional (IntermediateField.adjoin L ({(x : F)} : Set F)) F]
    (hcard : Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F = n)
    (V : Submodule L F) [FiniteDimensional L V] :
    ∃ U : R.integers, R.residue U ≠ 0 ∧ (U : F) ∈ IntermediateField.adjoin L ({(x : F)} : Set F) ∧
      ∃ T : Finset (ℕ × Fin n), ∀ v ∈ V, (U : F) * v ∈
        Submodule.span L (Set.range fun p : T => (x : F) ^ p.1.1 * (y p.1.2 : F)) := by
  classical
  let bV := Module.finBasis L V

  choose r hr using
    fun a : Fin (Module.finrank L V) => exists_repr_adjoinField R x hx y hy hcard ((bV a : V) : F)

  have hfrac : ∀ a i, ∃ PQ : Polynomial L × Polynomial L, Polynomial.aeval (x : F) PQ.2 ≠ 0 ∧
      (r a i : F) = Polynomial.aeval (x : F) PQ.1 / Polynomial.aeval (x : F) PQ.2 := by
    intro a i
    obtain ⟨P, Q, hPQ⟩ := (IntermediateField.mem_adjoin_simple_iff L (r a i : F)).mp (r a i).2
    by_cases hQ : Polynomial.aeval (x : F) Q = 0
    · refine ⟨(0, 1), by simp, ?_⟩
      rw [hPQ, hQ, div_zero]
      simp
    · exact ⟨(P, Q), hQ, hPQ⟩
  choose PQ hQne hPQ using hfrac

  set q : Polynomial L := ∏ p : Fin (Module.finrank L V) × Fin n, (PQ p.1 p.2).2 with hqdef
  have haevalq : Polynomial.aeval (x : F) q =
      ∏ p : Fin (Module.finrank L V) × Fin n, Polynomial.aeval (x : F) (PQ p.1 p.2).2 := by
    rw [hqdef, map_prod]
  have hqx : Polynomial.aeval (x : F) q ≠ 0 := by
    rw [haevalq]
    exact Finset.prod_ne_zero_iff.mpr fun p _ => hQne p.1 p.2
  have hq0 : q ≠ 0 := by
    rintro h
    rw [h, map_zero] at hqx
    exact hqx rfl
  obtain ⟨U, hU, c, hc, hUq⟩ := exists_normalize_aeval R x hx q hq0

  obtain ⟨H, hH⟩ : ∃ H : Fin (Module.finrank L V) → Fin n → Polynomial L,
      ∀ a i, (U : F) * ((r a i : F) * (y i : F)) =
        Polynomial.aeval (x : F) (H a i) * (y i : F) := by
    refine ⟨fun a i => Polynomial.C c⁻¹ *
      ((∏ p ∈ Finset.univ.erase (a, i), (PQ p.1 p.2).2) * (PQ a i).1), fun a i => ?_⟩
    rw [hUq, hPQ a i, ← mul_assoc]
    congr 1
    simp only [map_mul, Polynomial.aeval_C, map_prod]
    rw [haevalq, ← Finset.mul_prod_erase Finset.univ
      (fun p : Fin (Module.finrank L V) × Fin n => Polynomial.aeval (x : F) (PQ p.1 p.2).2)
      (Finset.mem_univ (a, i))]
    have hQ := hQne a i
    field_simp
  have hN : ∃ N : ℕ, ∀ a i, (H a i).natDegree < N := by
    let g : Fin (Module.finrank L V) × Fin n → ℕ := fun p => (H p.1 p.2).natDegree
    refine ⟨Finset.univ.sup g + 1, fun a i => Nat.lt_succ_of_le ?_⟩
    exact Finset.le_sup (f := g) (Finset.mem_univ (a, i))
  obtain ⟨N, hlt⟩ := hN
  have hUmem : (U : F) ∈ IntermediateField.adjoin L ({(x : F)} : Set F) := by
    rw [hUq]
    refine mul_mem (IntermediateField.algebraMap_mem _ _) ?_
    rw [Polynomial.aeval_eq_sum_range]
    refine sum_mem fun j _ => IntermediateField.smul_mem _ ?_
    exact pow_mem (IntermediateField.mem_adjoin_simple_self L (x : F)) _
  refine ⟨U, hU, hUmem, Finset.range N ×ˢ Finset.univ, ?_⟩
  let S : Submodule L F := Submodule.span L
    (Set.range fun p : ↥(Finset.range N ×ˢ (Finset.univ : Finset (Fin n))) =>
      (x : F) ^ p.1.1 * (y p.1.2 : F))
  change ∀ v ∈ V, (U : F) * v ∈ S
  have hgen : ∀ j < N, ∀ i, (x : F) ^ j * (y i : F) ∈ S := by
    intro j hj i
    apply Submodule.subset_span
    exact ⟨⟨(j, i), Finset.mk_mem_product (Finset.mem_range.mpr hj) (Finset.mem_univ i)⟩, rfl⟩
  have hbasis : ∀ a, (U : F) * ((bV a : V) : F) ∈ S := by
    intro a
    rw [hr a, Finset.mul_sum]
    refine S.sum_mem fun i _ => ?_
    rw [hH a i, Polynomial.aeval_eq_sum_range' (hlt a i), Finset.sum_mul]
    refine S.sum_mem fun j hj => ?_
    rw [smul_mul_assoc]
    exact S.smul_mem _ (hgen j (Finset.mem_range.mp hj) i)
  intro v hv
  have hvsum : v = ∑ a, bV.repr ⟨v, hv⟩ a • ((bV a : V) : F) := by
    have h := congrArg (fun w : V => (w : F)) (bV.sum_repr ⟨v, hv⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul] at h
    exact h.symm
  rw [hvsum, Finset.mul_sum]
  refine S.sum_mem fun a _ => ?_
  rw [mul_smul_comm]
  exact S.smul_mem _ (hbasis a)

end covering

section uniqueness

variable (R : RegularProlongation A F Fbar) (x : R.integers)
  (hx : Transcendental (ResidueField A) (R.residue x))
  {n : ℕ} (y : Fin n → R.integers)
  (hy : LinearIndependent (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar))
    (fun i => R.residue (y i)))

include hx hy in

theorem exists_repr_mem_inf
    [FiniteDimensional (IntermediateField.adjoin L ({(x : F)} : Set F)) F]
    (hcard : Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F = n)
    (f : R.integers) :
    ∃ r : Fin n → F, (∀ i, r i ∈ R.integers ∧ r i ∈ IntermediateField.adjoin L ({(x : F)} : Set F)) ∧
      (f : F) = ∑ i, r i * (y i : F) := by
  classical
  set Lx := IntermediateField.adjoin L ({(x : F)} : Set F) with hLx
  obtain ⟨U, hU, hULx, T, hT⟩ :=
    exists_unit_mul_mem_span R x hx y hy hcard (L ∙ (f : F))
  have hmem := hT (f : F) (Submodule.mem_span_singleton_self _)
  obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun L).mp hmem

  have hgO : ∑ p ∈ (Finset.univ : Finset T), g p • ((frame R x y p.1 : R.integers) : F) ∈
      R.integers := by
    have : ∑ p ∈ (Finset.univ : Finset T), g p • ((frame R x y p.1 : R.integers) : F) =
        (U : F) * (f : F) := by
      rw [← hg]
      exact Finset.sum_congr rfl fun p _ => by rw [coe_frame]
    rw [this]
    exact (U * f).2
  have hEind : LinearIndependent (ResidueField A)
      (fun p : T => R.residue (frame R x y p.1)) :=
    (linearIndependent_residue_frame R x hx y hy).comp _ Subtype.val_injective
  have hgA : ∀ p : T, g p ∈ A := fun p =>
    mem_of_sum_smul_mem R (fun p : T => frame R x y p.1) hEind Finset.univ g hgO p
      (Finset.mem_univ p)

  obtain ⟨u, hu⟩ := R.isUnit_of_residue_ne_zero hU
  have huinv : ((↑u⁻¹ : R.integers) : F) * (U : F) = 1 := by
    rw [← hu, ← Subring.coe_mul, Units.inv_mul]; rfl
  have hU0 : (U : F) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at huinv; exact zero_ne_one huinv
  have huinv' : ((↑u⁻¹ : R.integers) : F) = (U : F)⁻¹ :=
    eq_inv_of_mul_eq_one_left huinv

  refine ⟨fun i => ∑ p ∈ Finset.univ.filter (fun p : T => p.1.2 = i),
      (U : F)⁻¹ * (algebraMap L F (g p) * (x : F) ^ p.1.1), fun i => ⟨?_, ?_⟩, ?_⟩
  · refine sum_mem fun p _ => mul_mem ?_ (mul_mem ?_ (pow_mem x.2 _))
    · rw [← huinv']; exact (↑u⁻¹ : R.integers).2
    · exact (R.algebraMap_mem_iff (g p)).mpr (hgA p)
  · refine sum_mem fun p _ => mul_mem (inv_mem hULx) (mul_mem (Lx.algebraMap_mem _) ?_)
    exact pow_mem (IntermediateField.mem_adjoin_simple_self L (x : F)) _
  ·
    have hf : (f : F) = (U : F)⁻¹ * ((U : F) * (f : F)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hU0, one_mul]
    rw [hf, ← hg, Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : T => p.1.2) (t := Finset.univ)
      (fun p _ => Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.mem_filter] at hp
    rw [← hp.2, Algebra.smul_def]
    ring

include hx hy in

theorem integers_le_of_forall_mem
    [FiniteDimensional (IntermediateField.adjoin L ({(x : F)} : Set F)) F]
    (hcard : Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F = n)
    (V : ValuationSubring F)
    (hV : ∀ e : F, e ∈ IntermediateField.adjoin L ({(x : F)} : Set F) → e ∈ R.integers → e ∈ V) :
    R.integers ≤ V := by
  classical

  have hyV : ∀ i, (y i : F) ∈ V := by
    by_contra hne
    obtain ⟨i₁, hi₁⟩ := not_forall.mp hne
    obtain ⟨i₀, -, hmax⟩ :=
      Finset.univ.exists_max_image (fun i => V.valuation (y i : F)) ⟨i₁, Finset.mem_univ _⟩
    set w : F := (y i₀ : F) with hw
    have hw1 : 1 < V.valuation w := by
      have h1 : 1 < V.valuation (y i₁ : F) := by
        rw [← not_le, V.valuation_le_one_iff]; exact hi₁
      exact lt_of_lt_of_le h1 (hmax i₁ (Finset.mem_univ _))
    have hw0 : w ≠ 0 := by
      intro h0; rw [h0, map_zero] at hw1; exact not_lt_zero hw1
    have hvw0 : V.valuation w ≠ 0 := by rwa [ne_eq, map_eq_zero]
    have hquot : ∀ i, V.valuation ((y i : F) * w⁻¹) ≤ 1 := by
      intro i
      rw [map_mul, map_inv₀]
      calc V.valuation (y i : F) * (V.valuation w)⁻¹
          ≤ V.valuation w * (V.valuation w)⁻¹ := by
            gcongr; exact hmax i (Finset.mem_univ _)
        _ = 1 := mul_inv_cancel₀ hvw0
    have hwinv : V.valuation w⁻¹ < 1 := by
      rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hw1

    obtain ⟨r, hr, hsum⟩ := exists_repr_mem_inf R x hx y hy hcard (y i₀ * y i₀)
    have hrV : ∀ i, V.valuation (r i) ≤ 1 := fun i =>
      (V.valuation_le_one_iff _).mpr (hV _ (hr i).2 (hr i).1)

    have hone : (1 : F) = ∑ i, r i * ((y i : F) * w⁻¹) * w⁻¹ := by
      have h2 : w * w = ∑ i, r i * (y i : F) := by rw [hw]; exact_mod_cast hsum
      calc (1 : F) = (w * w) * w⁻¹ * w⁻¹ := by field_simp
        _ = ∑ i, r i * ((y i : F) * w⁻¹) * w⁻¹ := by
          rw [h2, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    have hlt : V.valuation (∑ i, r i * ((y i : F) * w⁻¹) * w⁻¹) < 1 := by
      refine Valuation.map_sum_lt _ one_ne_zero fun i _ => ?_
      rw [map_mul, map_mul]
      calc V.valuation (r i) * V.valuation ((y i : F) * w⁻¹) * V.valuation w⁻¹
          ≤ 1 * 1 * V.valuation w⁻¹ := by
            gcongr
            · exact hrV i
            · exact hquot i
        _ = V.valuation w⁻¹ := by rw [one_mul, one_mul]
        _ < 1 := hwinv
    rw [← hone, map_one] at hlt
    exact lt_irrefl _ hlt

  intro f hf
  obtain ⟨r, hr, hsum⟩ := exists_repr_mem_inf R x hx y hy hcard ⟨f, hf⟩
  change f = _ at hsum
  rw [show f ∈ V ↔ (f : F) ∈ V from Iff.rfl, hsum]
  exact sum_mem fun i _ => mul_mem (hV _ (hr i).2 (hr i).1) (hyV i)

theorem le_integers_of_integers_le (V : ValuationSubring F) (hOV : R.integers ≤ V)
    (hV : ∀ c : L, algebraMap L F c ∈ V → algebraMap L F c ∈ R.integers) :
    V ≤ R.integers := by
  intro f hfV
  by_contra hfO
  have hf0 : f ≠ 0 := by
    rintro rfl; exact hfO (zero_mem _)
  obtain ⟨c, hcf, hres⟩ := R.exists_smul_mem f hf0
  obtain ⟨u, hu⟩ := R.isUnit_of_residue_ne_zero hres
  have hc0 : c ≠ 0 := by
    rintro rfl
    apply hres
    have : (⟨(0 : L) • f, hcf⟩ : R.integers) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]

  have hinvO : (c • f)⁻¹ ∈ R.integers := by
    have h1 : ((↑u⁻¹ : R.integers) : F) * (c • f) = 1 := by
      have := congrArg (fun z : R.integers => (z : F)) (Units.inv_mul u)
      simpa [hu] using this
    have : (c • f)⁻¹ = ((↑u⁻¹ : R.integers) : F) := (eq_inv_of_mul_eq_one_left h1).symm
    rw [this]; exact (↑u⁻¹ : R.integers).2

  have hcinv : algebraMap L F c⁻¹ = f * (c • f)⁻¹ := by
    rw [Algebra.smul_def, mul_inv, ← mul_assoc, mul_comm f, mul_assoc, mul_inv_cancel₀ hf0,
      mul_one, map_inv₀]
  have hcinvV : algebraMap L F c⁻¹ ∈ V := by
    rw [hcinv]; exact mul_mem hfV (hOV hinvO)
  have hcinvO := hV _ hcinvV

  apply hfO
  have : f = algebraMap L F c⁻¹ * (c • f) := by
    rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0, map_one, one_mul]
  rw [this]
  exact mul_mem hcinvO hcf

end uniqueness

theorem eq_integers_of_forall_mem_adjoin_iff' (R : RegularProlongation A F Fbar)
    (x : R.integers) (hx : Transcendental (ResidueField A) (R.residue x))
    (hfin : 0 < Module.finrank
      (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar)) Fbar)
    (hdeg : Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F =
      Module.finrank
        (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar)) Fbar)
    (V : ValuationSubring F)
    (hV : ∀ e : F, e ∈ IntermediateField.adjoin L {(x : F)} → (e ∈ V ↔ e ∈ R.integers)) :
    V = R.integers := by
  haveI : FiniteDimensional
      (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar)) Fbar :=
    Module.finite_of_finrank_pos hfin
  haveI : FiniteDimensional (IntermediateField.adjoin L ({(x : F)} : Set F)) F :=
    Module.finite_of_finrank_pos (hdeg ▸ hfin)
  let yb := Module.finBasis
    (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar)) Fbar
  choose y hy using fun i => R.residue_surjective (yb i)
  have hyind : LinearIndependent
      (IntermediateField.adjoin (ResidueField A) ({R.residue x} : Set Fbar))
      (fun i => R.residue (y i)) := by
    have : (fun i => R.residue (y i)) = yb := funext hy
    rw [this]; exact yb.linearIndependent
  have hOV : R.integers ≤ V :=
    integers_le_of_forall_mem R x hx y hyind hdeg V (fun e he heO => (hV e he).mpr heO)
  have hVO : V ≤ R.integers :=
    le_integers_of_integers_le R V hOV
      (fun c hc => (hV _ (IntermediateField.algebraMap_mem _ c)).mp hc)
  exact le_antisymm hVO hOV

end AJDFXU

theorem eq_integers_of_forall_mem_adjoin_iff
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : RegularProlongation A F Fbar)
    (x : R.integers) (hx : Transcendental (IsLocalRing.ResidueField A) (R.residue x))
    (hfin : 0 < Module.finrank
      (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue x} : Set Fbar)) Fbar)
    (hdeg : Module.finrank (IntermediateField.adjoin L ({(x : F)} : Set F)) F =
      Module.finrank
        (IntermediateField.adjoin (IsLocalRing.ResidueField A) ({R.residue x} : Set Fbar)) Fbar)
    (V : ValuationSubring F)
    (hV : ∀ e : F, e ∈ IntermediateField.adjoin L {(x : F)} → (e ∈ V ↔ e ∈ R.integers)) :
    V = R.integers :=
  AJDFXU.eq_integers_of_forall_mem_adjoin_iff'
    R x hx hfin hdeg V hV

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.RegularProlongation

end
