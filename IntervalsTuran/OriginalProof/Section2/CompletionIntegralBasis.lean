/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
From S_AlgebraicCurve_tateTraceCompat_of_isSeparable at
9e5f05a13048588eeef806e16f4cb2161801bc8a (Git blob 7015bbcb...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.CompletionIntegralExtension

/-! # An actual integral basis for a finite separable place completion -/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open AlgebraicCurve AlgebraicCurve.Place LinearMap Submodule
open ModularCurve.KwF4gRRTate
namespace ModularCurve.KwF4gRRTate

section Freeness

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

theorem kwF4gRRTate_free_adicCompletionIntegers (w : Place K F) [FiniteDimensional E F]
    [Algebra.IsSeparable (w.restrict E).adicCompletion w.adicCompletion] :
    Module.Free (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers := by
  haveI : Algebra.IsAlgebraic (w.restrict E).adicCompletion w.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI : IsIntegralClosure w.adicCompletionIntegers (w.restrict E).adicCompletionIntegers
      w.adicCompletion := kw_ffgc_isIntegralClosure_adicCompletionIntegers E w
  haveI : IsNoetherian (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    IsIntegralClosure.isNoetherian (w.restrict E).adicCompletionIntegers
      (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers
  haveI : Module.Finite (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    Module.IsNoetherian.finite _ _
  exact Module.free_of_finite_type_torsion_free'

end Freeness

section IntegralBasisMint

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

structure IntegralBasisData (w : Place K F) [FiniteDimensional E F] where

  basis : Module.Basis
    (Fin (Module.finrank (w.restrict E).adicCompletion w.adicCompletion))
    (w.restrict E).adicCompletion w.adicCompletion

  basis_mem : ∀ i, basis i ∈ w.adicCompletionIntegers

  mem_integers_iff : ∀ y, y ∈ w.adicCompletionIntegers
    ↔ ∀ i, basis.repr y i ∈ (w.restrict E).adicCompletionIntegers

variable (K F E) in

def KwF4gRRTateIntegralBasisCompat : Prop :=
  ∀ [HasPrincipalDivisors K E] [HasPrincipalDivisors K F] [FiniteDimensional E F]
    (w : Place K F), Nonempty (IntegralBasisData (E := E) w)

end IntegralBasisMint

section Construct

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]
variable (w : Place K F) [FiniteDimensional E F]
variable [Algebra.IsSeparable (w.restrict E).adicCompletion w.adicCompletion]
variable [Module.IsTorsionFree (w.restrict E).adicCompletionIntegers w.adicCompletion]

scoped instance instIsLocalizationAlgebraMapSubmonoid :
    haveI : Algebra.IsAlgebraic (w.restrict E).adicCompletion w.adicCompletion :=
      Algebra.IsAlgebraic.of_finite _ _
    haveI := kw_ffgc_isIntegralClosure_adicCompletionIntegers E w
    IsLocalization (Algebra.algebraMapSubmonoid w.adicCompletionIntegers
      (nonZeroDivisors (w.restrict E).adicCompletionIntegers)) w.adicCompletion := by
  haveI : Algebra.IsAlgebraic (w.restrict E).adicCompletion w.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI := kw_ffgc_isIntegralClosure_adicCompletionIntegers E w
  exact IsIntegralClosure.isLocalization (w.restrict E).adicCompletionIntegers
    (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers

def integralBasisDataOf : IntegralBasisData (E := E) w := by
  haveI : Algebra.IsAlgebraic (w.restrict E).adicCompletion w.adicCompletion :=
    Algebra.IsAlgebraic.of_finite _ _
  haveI hIC := kw_ffgc_isIntegralClosure_adicCompletionIntegers E w
  haveI hFree := kwF4gRRTate_free_adicCompletionIntegers (E := E) w
  haveI : IsNoetherian (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers :=
    IsIntegralClosure.isNoetherian (w.restrict E).adicCompletionIntegers
      (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers

  let c := Module.Free.chooseBasis (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers

  let c' := c.localizationLocalization (w.restrict E).adicCompletion
    (nonZeroDivisors (w.restrict E).adicCompletionIntegers) w.adicCompletion

  have hrank : Module.finrank (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers
      = Module.finrank (w.restrict E).adicCompletion w.adicCompletion :=
    IsIntegralClosure.rank (w.restrict E).adicCompletionIntegers
      (w.restrict E).adicCompletion w.adicCompletion w.adicCompletionIntegers
  let e : Module.Free.ChooseBasisIndex (w.restrict E).adicCompletionIntegers
        w.adicCompletionIntegers
      ≃ Fin (Module.finrank (w.restrict E).adicCompletion w.adicCompletion) :=
    (Fintype.equivFinOfCardEq (by
      rw [← hrank, Module.finrank_eq_card_chooseBasisIndex]))
  let c'' := c'.reindex e
  refine { basis := c'', basis_mem := ?_, mem_integers_iff := ?_ }
  ·
    intro i
    rw [show c'' i = c' (e.symm i) from Module.Basis.reindex_apply c' e i,
      Module.Basis.localizationLocalization_apply]
    exact (c (e.symm i)).2
  ·
    intro y
    constructor
    ·
      intro hy i
      obtain ⟨z, hz⟩ : ∃ z : w.adicCompletionIntegers,
          algebraMap w.adicCompletionIntegers w.adicCompletion z = y := ⟨⟨y, hy⟩, rfl⟩
      rw [← hz, Module.Basis.repr_reindex_apply,
        Module.Basis.localizationLocalization_repr_algebraMap]
      exact (c.repr z (e.symm i)).2
    ·
      intro hrepr
      have hsum : y = ∑ i, c''.repr y i • c'' i := (c''.sum_repr y).symm
      rw [hsum]
      refine sum_mem fun i _ => ?_
      have hci : c'' i ∈ w.adicCompletionIntegers := by
        rw [show c'' i = c' (e.symm i) from Module.Basis.reindex_apply c' e i,
          Module.Basis.localizationLocalization_apply]
        exact (c (e.symm i)).2
      rw [show c''.repr y i • c'' i
        = algebraMap (w.restrict E).adicCompletion w.adicCompletion (c''.repr y i) * c'' i
        from Algebra.smul_def _ _]
      refine mul_mem ?_ hci

      obtain ⟨a, ha⟩ : ∃ a : (w.restrict E).adicCompletionIntegers,
          (a : (w.restrict E).adicCompletion) = c''.repr y i := ⟨⟨_, hrepr i⟩, rfl⟩
      rw [← ha]
      exact (algebraMap (w.restrict E).adicCompletionIntegers w.adicCompletionIntegers a).2

end Construct

section Headline

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {E : Type*} [Field E] [Algebra K E] [Algebra E F] [IsScalarTower K E F]
variable [Algebra.IsIntegral E F]

theorem kwTateRR3_integralBasisCompat_of_isSeparable_global [Algebra.IsSeparable E F] :
    KwF4gRRTateIntegralBasisCompat K F E := by
  intro _ _ _ w
  haveI := kwTateRR3_isSeparable_completion_of_global (K := K) (E := E) w
  haveI := kwTateRR3_isTorsionFree_integersCompletion (K := K) (E := E) w
  exact ⟨integralBasisDataOf w⟩

end Headline

end ModularCurve.KwF4gRRTate
end IntervalsTuran.OriginalProof.Section2
