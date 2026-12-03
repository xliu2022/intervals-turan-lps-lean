/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.CompletionLocalResidue
public import IntervalsTuran.OriginalProof.Section2.TateCommutatorFinite
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Constant sections in a completion over an algebraically closed field

Finite residue fields equal the constant field. Thus constants themselves give
a coefficient field in each actual completion, and the native local residue
is linear over it. No choice of a Cohen coefficient field is needed here.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open AlgebraicCurve AlgebraicCurve.Place LinearMap Submodule
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing WithZero
open ModularCurve.KwF4gRRTate ModularCurve.KwF4R1V410a

namespace ModularCurve.ClosedCompletion

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

section Uniformizer
variable (u : Place K L)

abbrev uniformizerHat : u.adicCompletion := algebraMap L u.adicCompletion u.uniformizer

theorem uniformizerHat_ne_zero : uniformizerHat u ≠ 0 :=
  fun h => u.uniformizer_ne_zero ((algebraMap L u.adicCompletion).injective (by simpa using h))

theorem uniformizerHat_mem_integers : uniformizerHat u ∈ u.adicCompletionIntegers :=
  (kwHgfV352_algebraMap_mem_adicCompletionIntegers_iff u _).mpr u.uniformizer_mem

theorem valued_algebraMap_uniformizer :
    Valued.v (uniformizerHat u) = WithZero.exp (-1 : ℤ) := by
  rw [kwHgfV352_valued_algebraMap_adicCompletion]
  change u.adicValuation u.uniformizer = _
  rw [show u.adicValuation u.uniformizer = WithZero.exp (-(u.ord u.uniformizer)) from by
    rw [Place.ord, neg_neg, WithZero.exp_log (u.adicValuation_ne_zero u.uniformizer_ne_zero)],
    u.ord_uniformizer]

theorem irreducible_uniformizerHat :
    Irreducible (⟨uniformizerHat u, uniformizerHat_mem_integers u⟩ : u.adicCompletionIntegers) := by
  refine (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
    (adicCompletion.maximalIdeal_eq_span_uniformizer L u.heightOneSpectrum ?_)
  rw [valued_algebraMap_uniformizer u, WithZero.exp_eq_coe_ofAdd]

end Uniformizer

variable [IsAlgClosed K] (u : Place K L) [u.FiniteResidue]

theorem constants_bijective : Function.Bijective (algebraMap K u.ResidueField) := by
  haveI : FiniteDimensional K u.ResidueField := Place.FiniteResidue.finite
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

def residueConstantsEquiv : K ≃ₐ[K] u.ResidueField :=
  AlgEquiv.ofBijective (Algebra.ofId K u.ResidueField) (constants_bijective u)

@[simp] theorem residueConstantsEquiv_apply (c : K) :
    residueConstantsEquiv u c = algebraMap K u.ResidueField c := rfl

def coefficientSection : u.ResidueField →ₐ[K] u.adicCompletion :=
  (Algebra.ofId K u.adicCompletion).comp (residueConstantsEquiv u).symm.toAlgHom

@[simp] theorem coefficientSection_algebraMap (c : K) :
    coefficientSection u (algebraMap K u.ResidueField c) = algebraMap K u.adicCompletion c := by
  change algebraMap K u.adicCompletion ((residueConstantsEquiv u).symm (residueConstantsEquiv u c)) = _
  rw [AlgEquiv.symm_apply_apply]

theorem coefficientSection_injective : Function.Injective (coefficientSection u) :=
  (coefficientSection u).injective

theorem coefficientSection_mem_integers (c : u.ResidueField) :
    coefficientSection u c ∈ u.adicCompletionIntegers := by
  obtain ⟨c, rfl⟩ := (constants_bijective u).surjective c
  rw [coefficientSection_algebraMap]
  exact algebraMap_K_mem_adicCompletionIntegers u c

theorem coefficientSection_mem_adicIntegersKSubmod (c : u.ResidueField) :
    coefficientSection u c ∈ adicIntegersKSubmod u := coefficientSection_mem_integers u c

theorem valued_coefficientSection_of_ne_zero {c : u.ResidueField} (hc : c ≠ 0) :
    Valued.v (coefficientSection u c) = 1 := by
  refine le_antisymm (coefficientSection_mem_integers u c) ?_
  have hprod : Valued.v (coefficientSection u c) * Valued.v (coefficientSection u c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  calc (1 : ℤᵐ⁰) = Valued.v (coefficientSection u c) * Valued.v (coefficientSection u c⁻¹) := hprod.symm
    _ ≤ Valued.v (coefficientSection u c) * 1 :=
      mul_le_mul_right (coefficientSection_mem_integers u c⁻¹) _
    _ = Valued.v (coefficientSection u c) := mul_one _

theorem uniformizerHat_inv_mul_mem_integers_of_valued_le
    {y : u.adicCompletion} (hy : Valued.v y ≤ WithZero.exp (-1 : ℤ)) :
    (uniformizerHat u)⁻¹ * y ∈ u.adicCompletionIntegers := by
  show Valued.v ((uniformizerHat u)⁻¹ * y) ≤ 1
  rw [map_mul, map_inv₀, valued_algebraMap_uniformizer u, ← WithZero.exp_neg, neg_neg]
  calc WithZero.exp (1 : ℤ) * Valued.v y
      ≤ WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := mul_le_mul_right hy _
    _ = 1 := by rw [← WithZero.exp_add, add_neg_cancel, WithZero.exp_zero]

theorem valued_le_of_mem_completionIdeal {y : u.adicCompletionIntegers}
    (hy : y ∈ u.heightOneSpectrum.completionIdeal L) :
    Valued.v (y : u.adicCompletion) ≤ WithZero.exp (-1 : ℤ) := by
  have := (adicCompletion.mem_completionIdeal_pow L u.heightOneSpectrum y).mp
    (by rw [pow_one]; exact hy)
  rwa [← WithZero.exp_eq_coe_ofAdd, show (-((1 : ℕ) : ℤ)) = (-1 : ℤ) by norm_num] at this

theorem exists_residue_peel (y : u.adicCompletionIntegers) :
    ∃ c : u.ResidueField,
      (uniformizerHat u)⁻¹ * ((y : u.adicCompletion) - coefficientSection u c)
        ∈ u.adicCompletionIntegers := by
  obtain ⟨l, hl⟩ := kwF4R1V410a_exists_sub_mem_completionIdeal_pow u 1 y
  obtain ⟨c, hc⟩ := (constants_bijective u).surjective (IsLocalRing.residue _ l)
  refine ⟨algebraMap K u.ResidueField c, ?_⟩
  rw [coefficientSection_algebraMap]
  apply uniformizerHat_inv_mul_mem_integers_of_valued_le u
  have hlc : l - algebraMap K u.toValuationSubring c ∈ maximalIdeal u.toValuationSubring := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub]
    have hmap : IsLocalRing.residue u.toValuationSubring
        (algebraMap K u.toValuationSubring c) = algebraMap K u.ResidueField c :=
      (IsScalarTower.algebraMap_apply K u.toValuationSubring u.ResidueField c).symm
    rw [hmap, hc, sub_self]
  have hcomp : algebraMap u.toValuationSubring u.adicCompletionIntegers
      (l - algebraMap K u.toValuationSubring c) ∈ u.heightOneSpectrum.completionIdeal L := by
    rw [← pow_one (u.heightOneSpectrum.completionIdeal L),
      kwF4R1V410a_algebraMap_mem_completionIdeal_pow_iff, pow_one]
    exact hlc
  have hfirst : Valued.v ((y - algebraMap u.toValuationSubring u.adicCompletionIntegers l
      : u.adicCompletionIntegers) : u.adicCompletion) ≤ WithZero.exp (-1 : ℤ) :=
    valued_le_of_mem_completionIdeal u (by simpa only [pow_one] using hl)
  have hsecond := valued_le_of_mem_completionIdeal u hcomp
  have heq : (y : u.adicCompletion) - algebraMap K u.adicCompletion c =
      ((y - algebraMap u.toValuationSubring u.adicCompletionIntegers l
        : u.adicCompletionIntegers) : u.adicCompletion) +
      ((algebraMap u.toValuationSubring u.adicCompletionIntegers
        (l - algebraMap K u.toValuationSubring c) : u.adicCompletionIntegers) : u.adicCompletion) := by
    simp only [map_sub, AddSubgroupClass.coe_sub]
    rw [IsScalarTower.algebraMap_apply K u.toValuationSubring u.adicCompletion c]
    change (y : u.adicCompletion) - algebraMap u.toValuationSubring u.adicCompletion
        (algebraMap K u.toValuationSubring c) =
      ((y : u.adicCompletion) - algebraMap u.toValuationSubring u.adicCompletion l) +
      (algebraMap u.toValuationSubring u.adicCompletion l -
        algebraMap u.toValuationSubring u.adicCompletion (algebraMap K u.toValuationSubring c))
    ring
  rw [heq]
  exact (Valued.v.map_add _ _).trans (max_le hfirst hsecond)

variable [HasCanonicalLocalResidueKStar K L]

theorem localResidueCompletion_mul_coefficientSection (f : u.adicCompletion) (c : u.ResidueField) :
    kwHgfV352_localResidueCompletion u (f * coefficientSection u c)
      = kwHgfV352_localResidueCompletion u f * c := by
  obtain ⟨c, rfl⟩ := (constants_bijective u).surjective c
  rw [coefficientSection_algebraMap, mul_comm f, ← Algebra.smul_def,
    kwF4R1V394a_localResidueCompletion_smul, Algebra.smul_def, mul_comm]

theorem locResCompl_uniformizerHat_inv :
    kwHgfV352_localResidueCompletion u ((uniformizerHat u)⁻¹) = 1 := by
  rw [show (uniformizerHat u)⁻¹ = algebraMap L u.adicCompletion u.uniformizer⁻¹ from
      (map_inv₀ (algebraMap L u.adicCompletion) _).symm,
    kwHgfV352_localResidueCompletion_algebraMap, u.gate_localResidue_uniformizer_inv]

theorem locResCompl_uniformizerHat_inv_pow_succ {j : ℕ} (hj : 1 ≤ j) :
    kwHgfV352_localResidueCompletion u ((uniformizerHat u)⁻¹ ^ (j + 1)) = 0 := by
  rw [show (uniformizerHat u)⁻¹ ^ (j + 1)
        = algebraMap L u.adicCompletion (u.uniformizer ^ (j + 1))⁻¹ by
      rw [map_inv₀, map_pow, inv_pow],
    kwHgfV352_localResidueCompletion_algebraMap, u.localResidue_higherPoleMonomial j hj]

end ModularCurve.ClosedCompletion
end IntervalsTuran.OriginalProof.Section2
