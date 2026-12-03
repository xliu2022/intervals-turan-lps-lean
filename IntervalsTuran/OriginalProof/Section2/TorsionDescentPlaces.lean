/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact source retained under verification/torsion-work/root/upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.TorsionDescentLocalCalculus
public import IntervalsTuran.OriginalProof.Section2.ConstantFieldConstants

/-! # New places in the torsion descent argument

A target place not lying over an original place is trivial on the original
function field. Its residue of a transcendental original parameter is a new
constant, transcendental over the original algebraically closed constants.
The argument uses genuine valuation rings and their actual residue fields.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.TorsionDescentDeriv

section Extension

variable {K F K' F' : Type*} [Field K] [Field F] [Field K'] [Field F'] [Algebra K F] [Algebra K' F']
  [Algebra F F']

def LiesOver (w' : Place K' F') (v : Place K F) : Prop :=
  w'.toValuationSubring.comap (algebraMap F F') = v.toValuationSubring

def IsGeneric (K F : Type*) [Field K] [Field F] [Algebra K F] [Algebra F F']
    (w' : Place K' F') : Prop :=
  ∀ v : Place K F, ¬ LiesOver w' v

section Tower

variable [Algebra K K'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']

theorem IsGeneric.comap_eq_top [CharZero K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') :
    w'.toValuationSubring.comap (algebraMap F F') = ⊤ := by
  by_contra hne
  obtain ⟨v, hv⟩ := IntervalsTuran.OriginalProof.Section2.ConstantFieldValuationConstruction.exists_of_valuationSubring (K := K) x
    (w'.toValuationSubring.comap (algebraMap F F')) (fun a => by
      rw [ValuationSubring.mem_comap, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply K K' F']
      exact w'.algebraMap_mem' _) hne
  exact hw v hv.symm

theorem IsGeneric.algebraMap_mem [CharZero K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') (y : F) :
    algebraMap F F' y ∈ w'.toValuationSubring := by
  rw [← ValuationSubring.mem_comap, hw.comap_eq_top x]
  exact ValuationSubring.mem_top _

theorem IsGeneric.ord_algebraMap [CharZero K] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') (y : F) :
    w'.ord (algebraMap F F' y) = 0 := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : algebraMap F F' y ≠ 0 := by simpa using hy
  have hyi' : algebraMap F F' y⁻¹ ≠ 0 := by simpa using hy
  have h1 := (Place.mem_iff_ord_nonneg w' hy').mp (hw.algebraMap_mem x y)
  have h2 := (Place.mem_iff_ord_nonneg w' hyi').mp (hw.algebraMap_mem x y⁻¹)
  rw [map_inv₀, Place.ord_inv] at h2
  linarith

end Tower

def InMax (w : Place K' F') (y : F') : Prop := y = 0 ∨ 0 < w.ord y

section Tower

variable [Algebra K K'] [Algebra K F'] [IsScalarTower K K' F'] [IsScalarTower K F F']

theorem IsGeneric.exists_inMax_sub [CharZero K] [IsAlgClosed K'] [IsCurveOver K' F'] (x : F)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') :
    ∃ t : K', InMax w' (algebraMap F F' x - algebraMap K' F' t) := by
  have : Module.Finite K' w'.ResidueField := IsCurveOver.finiteResidue w'
  have : Algebra.IsIntegral K' w'.ResidueField := Algebra.IsIntegral.of_finite K' w'.ResidueField
  have hsurj : Function.Surjective (algebraMap K' w'.ResidueField) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral.2
  have hxmem : algebraMap F F' x ∈ w'.toValuationSubring := hw.algebraMap_mem x x
  obtain ⟨t, ht⟩ := hsurj (IsLocalRing.residue _ ⟨algebraMap F F' x, hxmem⟩)
  have htmem : algebraMap K' F' t ∈ w'.toValuationSubring := w'.algebraMap_mem' t
  refine ⟨t, (Place.mk_mem_maximalIdeal_iff_ord w' (sub_mem hxmem htmem)).mp ?_⟩
  rw [← IsLocalRing.residue_eq_zero_iff]
  have hsub : (⟨algebraMap F F' x - algebraMap K' F' t, sub_mem hxmem htmem⟩ :
      w'.toValuationSubring) =
      ⟨algebraMap F F' x, hxmem⟩ - algebraMap K' w'.toValuationSubring t := by
    ext; simp [Place.coe_algebraMap]
  rw [hsub, map_sub, ← ht, sub_eq_zero, IsScalarTower.algebraMap_apply K' w'.toValuationSubring
    w'.ResidueField]
  rfl

theorem IsGeneric.not_mem_range [CharZero K] (x : F) (hx : Transcendental K x)
    [FiniteDimensional (IntermediateField.adjoin K ({x} : Set F)) F]
    {w' : Place K' F'} (hw : IsGeneric K F w') {t : K'}
    (ht : InMax w' (algebraMap F F' x - algebraMap K' F' t)) :
    t ∉ Set.range (algebraMap K K') := by
  rintro ⟨c, rfl⟩
  have heq : algebraMap F F' x - algebraMap K' F' (algebraMap K K' c) =
      algebraMap F F' (x - algebraMap K F c) := by
    rw [map_sub, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  rw [heq] at ht
  have hne : x - algebraMap K F c ≠ 0 := by
    intro h
    rw [sub_eq_zero] at h
    exact hx (h ▸ isAlgebraic_algebraMap c)
  rcases ht with h | h
  · exact hne ((map_eq_zero_iff _ (algebraMap F F').injective).mp h)
  · rw [hw.ord_algebraMap x] at h
    exact lt_irrefl _ h

end Tower

theorem transcendental_of_not_mem_range [Algebra K K'] [IsAlgClosed K] {t : K'}
    (ht : t ∉ Set.range (algebraMap K K')) : Transcendental K t := by
  intro halg
  have hint : IsIntegral K t := halg.isIntegral
  have hdeg := IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hint)
  exact ht (minpoly.mem_range_of_degree_eq_one K t hdeg)

end Extension


end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve.TorsionDescentDeriv
