/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/jacobian-work/source/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LaurentCoefficientField
public import Mathlib.FieldTheory.PrimitiveElement
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite

namespace JOneESAlg

open HahnSeries Polynomial

section A1

variable {K : Type*} [Field K]

theorem valuation_algebraMap_le_one (d : K) :
    Valued.v (algebraMap K (LaurentSeries K) d) ≤ (1 : WithZero (Multiplicative ℤ)) := by
  rw [show algebraMap K (LaurentSeries K) d = ((PowerSeries.C d : PowerSeries K) : LaurentSeries K) by
    rw [LaurentSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C]]
  rw [LaurentSeries.valuation_def, ← LaurentSeries.coe_algebraMap]
  exact IsDedekindDomain.HeightOneSpectrum.valuation_le_one _ _

theorem valuation_le_one_of_isAlgebraic {y : LaurentSeries K} (hy : IsAlgebraic K y) :
    Valued.v y ≤ (1 : WithZero (Multiplicative ℤ)) := by
  have hint : IsIntegral K y := hy.isIntegral
  let v : Valuation (LaurentSeries K) (WithZero (Multiplicative ℤ)) := Valued.v
  let O : Subring (LaurentSeries K) := v.integer
  have hInt : v.Integers O := Valuation.integer.integers _
  have hcoef : ∀ c : K, algebraMap K (LaurentSeries K) c ∈ O := fun c =>
    (Valuation.mem_integer_iff _ _).2 (valuation_algebraMap_le_one c)
  have hint' : IsIntegral O y := by
    obtain ⟨p, hp, hpy⟩ := hint
    let φ : K →+* O := (algebraMap K (LaurentSeries K)).codRestrict O hcoef
    refine ⟨p.map φ, hp.map φ, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap O (LaurentSeries K)).comp φ = algebraMap K (LaurentSeries K) := by
      ext c; rfl
    rw [hcomp]
    exact hpy
  exact (Valuation.mem_integer_iff _ _).1 (hInt.mem_of_integral hint')

theorem eq_C_of_isAlgebraic {y : LaurentSeries K} (hy : IsAlgebraic K y) :
    ∃ c : K, y = HahnSeries.C c := by
  refine ⟨y.coeff 0, ?_⟩
  set z : LaurentSeries K := y - HahnSeries.C (y.coeff 0) with hz
  have hzalg : IsAlgebraic K z := by
    have h2 : IsAlgebraic K (algebraMap K (LaurentSeries K) (y.coeff 0)) := isAlgebraic_algebraMap _
    rw [LaurentSeries.algebraMap_apply] at h2
    exact hy.sub h2

  have hy1 := valuation_le_one_of_isAlgebraic hy
  have hy0 : ∀ m < (0 : ℤ), y.coeff m = 0 :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K (D := 0) (f := y)).1 (by simpa using hy1)
  have hcoef : ∀ n < (1 : ℤ), z.coeff n = 0 := by
    intro n hn
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp (by simpa using hn) : n ≤ 0) with h | h
    · simp [hz, HahnSeries.coeff_sub, hy0 n h, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne h.ne]
    · subst h; simp [hz, HahnSeries.C_apply]
  have hzval : Valued.v z ≤ WithZero.exp (-(1 : ℤ)) :=
    (LaurentSeries.valuation_le_iff_coeff_lt_eq_zero K).2 hcoef

  by_cases hz0 : z = 0
  · exact (sub_eq_zero.mp hz0)
  · exfalso
    have h2 := valuation_le_one_of_isAlgebraic hzalg.inv
    have hprod : Valued.v z * Valued.v z⁻¹ = (1 : WithZero (Multiplicative ℤ)) := by
      rw [← map_mul, mul_inv_cancel₀ hz0, map_one]
    have hlt : Valued.v z < (1 : WithZero (Multiplicative ℤ)) :=
      lt_of_le_of_lt hzval (by
        rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
    have := mul_lt_one_of_lt_of_le hlt h2
    rw [hprod] at this
    exact lt_irrefl _ this

theorem transcendental_of_coeff_ne_zero {y : LaurentSeries K} {n : ℤ} (hn : n ≠ 0)
    (hy : y.coeff n ≠ 0) : Transcendental K y := by
  intro halg
  obtain ⟨c, hc⟩ := eq_C_of_isAlgebraic halg
  apply hy
  rw [hc, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn]

end A1

section A2

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem linearIndependent_map {ι : Type*} {v : ι → LaurentSeries K} (hv : LinearIndependent K v) :
    LinearIndependent L (fun i => HahnSeries.map (v i) (algebraMap K L)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hsum i hi

  let W : Submodule K L := Submodule.span K (Set.range fun j : s => c j)
  have : Module.Finite K W := Module.Finite.span_of_finite K (Set.finite_range _)
  let b := Module.finBasis K W

  have hcW : ∀ j : s, c j ∈ W := fun j => Submodule.subset_span ⟨j, rfl⟩
  let a : s → Fin (Module.finrank K W) → K := fun j l => b.repr ⟨c j, hcW j⟩ l
  have hca : ∀ j : s, c j = ∑ l, a j l • (b l : L) := by
    intro j
    have h1 := b.sum_repr ⟨c j, hcW j⟩
    have h2 := congrArg (Submodule.subtype W) h1
    rw [map_sum] at h2
    simp only [Submodule.subtype_apply, Submodule.coe_smul] at h2
    exact h2.symm

  have hcoeff : ∀ n : ℤ, ∑ j ∈ s, c j * algebraMap K L ((v j).coeff n) = 0 := by
    intro n
    have := congrArg (fun x : LaurentSeries L => x.coeff n) hsum
    simpa [HahnSeries.coeff_sum] using this

  have hbi : LinearIndependent K (fun l' => (b l' : L)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv' : LinearIndependent K (fun j : s => v j) := hv.comp _ Subtype.val_injective

  have hrel : ∀ l, ∑ j : s, a j l • v j = 0 := by
    intro l
    ext n
    have h1 : ∑ l', (∑ j : s, a j l' * (v j).coeff n) • (b l' : L) = 0 := by
      have h0 := hcoeff n
      rw [← Finset.sum_coe_sort] at h0
      simp_rw [hca, Finset.sum_mul] at h0
      rw [Finset.sum_comm] at h0
      rw [← h0]
      refine Finset.sum_congr rfl fun l' _ => ?_
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul]; ring
    have := Fintype.linearIndependent_iff.mp hbi (fun l' => ∑ j : s, a j l' * (v j).coeff n) h1 l
    rw [HahnSeries.coeff_sum]
    simpa [HahnSeries.coeff_smul] using this

  have ha : ∀ (j : s) l, a j l = 0 := fun j l =>
    Fintype.linearIndependent_iff.mp hv' (fun j => a j l) (hrel l) j
  rw [show c i = c (⟨i, hi⟩ : s) from rfl, hca]
  simp [ha]

end A2

section A3

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

theorem finiteDimensional_of_forall_aeval_eq_zero [PerfectField K] (D : ℕ)
    (h : ∀ y : F, ∃ p : K[X], p ≠ 0 ∧ p.natDegree ≤ D ∧ aeval y p = 0) :
    FiniteDimensional K F := by
  have : Algebra.IsAlgebraic K F := ⟨fun y => by
    obtain ⟨p, hp0, -, hpy⟩ := h y
    exact ⟨p, hp0, hpy⟩⟩
  have : Algebra.IsSeparable K F := Algebra.IsAlgebraic.isSeparable_of_perfectField
  by_contra hinf
  obtain ⟨L, hLfd, hlt⟩ := IntermediateField.exists_lt_finrank_of_infinite_dimensional hinf D
  have := hLfd
  have : Algebra.IsSeparable K L := Algebra.isSeparable_tower_bot_of_isSeparable K L F
  obtain ⟨α, hα⟩ := Field.exists_primitive_element K L
  have hdeg : (minpoly K α).natDegree = Module.finrank K L :=
    (Field.primitive_element_iff_minpoly_natDegree_eq K α).mp hα
  obtain ⟨p, hp0, hpD, hpy⟩ := h (α : F)
  have hmin : minpoly K α = minpoly K (α : F) := IntermediateField.minpoly_eq α
  have hle : (minpoly K (α : F)).natDegree ≤ p.natDegree :=
    Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ hpy) hp0
  have : Module.finrank K L ≤ D := by
    rw [← hdeg, hmin]
    exact hle.trans hpD
  exact absurd hlt (not_lt.mpr this)

end A3

end JOneESAlg

end IntervalsTuran.OriginalProof.Section2.QExpansionFieldFinite
