/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.CompletionParameterSplitting
public import IntervalsTuran.OriginalProof.Section2.TateResidueAgreement
public import IntervalsTuran.OriginalProof.Section2.TateResidueDerivation

/-! # Higher local parameter poles have zero differential residue

For any local parameter, a concrete Laurent projection makes the relevant Tate
commutator map into the constant subspace and kill that subspace. Its finite
trace is therefore zero. This proves the higher-pole part of change of
coordinates in arbitrary characteristic, without division by the pole order.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6400000
set_option synthInstance.maxHeartbeats 1600000
set_option linter.unusedSectionVars false
open AlgebraicCurve AlgebraicCurve.Place LinearMap Submodule
open ModularCurve.KwF4gRRTate

namespace ModularCurve.CompletionParameters
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed K]
  (u : Place K L) [u.FiniteResidue] (T : Parameter u)

def parameterProjection : u.adicCompletion →ₗ[K] u.adicCompletion :=
  ClosedCompletion.integralProj u (principalPartSpace u T) (isCompl_integral_principalParts u T)

theorem parameterProjection_mem (f : u.adicCompletion) :
    parameterProjection u T f ∈ u.adicCompletionIntegers :=
  ClosedCompletion.integralProj_mem_integers u _ _ f

theorem parameterProjection_of_mem {f : u.adicCompletion} (hf : f ∈ u.adicCompletionIntegers) :
    parameterProjection u T f = f := ClosedCompletion.integralProj_of_mem u _ _ hf

theorem parameterProjection_of_principalPart {f : u.adicCompletion}
    (hf : f ∈ principalPartSpace u T) : parameterProjection u T f = 0 :=
  ClosedCompletion.integralProj_of_mem_B u _ _ hf

theorem range_parameterProjection :
    LinearMap.range (parameterProjection u T) = adicIntegersKSubmod u :=
  ClosedCompletion.range_integralProj u _ _

theorem sameRange_parameterProjection :
    SameRangeIdemProjectors (tateProj u) (parameterProjection u T) where
  idem_pA x := congrFun (congrArg DFunLike.coe (tateProj_idem u)) x
  idem_pA' := ClosedCompletion.integralProj_idem u _ _
  range_eq := (range_tateProj u).trans (range_parameterProjection u T).symm

theorem sub_parameterProjection_mem (f : u.adicCompletion) :
    f - parameterProjection u T f ∈ principalPartSpace u T :=
  ClosedCompletion.sub_integralProj_mem_B u _ _ f

theorem parameterProjection_shift (δ : ℕ →₀ u.ResidueField) :
    parameterProjection u T (T.val * principalPartMap u T δ) =
      ClosedCompletion.coefficientSection u (δ 0) := by
  have hsplit : T.val * principalPartMap u T δ =
      ClosedCompletion.coefficientSection u (δ 0) +
        (T.val * principalPartMap u T δ - ClosedCompletion.coefficientSection u (δ 0)) :=
    (add_sub_cancel _ _).symm
  rw [hsplit, map_add,
    parameterProjection_of_mem u T (ClosedCompletion.coefficientSection_mem_integers u _),
    parameterProjection_of_principalPart u T (uniformizerHat_mul_principalPartMap_sub_mem u T δ),
    add_zero]

def parameterConstantLift : u.ResidueField →ₗ[K] LinearMap.range (parameterProjection u T) where
  toFun c := ⟨ClosedCompletion.coefficientSection u c,
    (range_parameterProjection u T).symm ▸ ClosedCompletion.coefficientSection_mem_adicIntegersKSubmod u c⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' r a := Subtype.ext ((ClosedCompletion.coefficientSection u).toLinearMap.map_smul r a)

theorem parameterConstantLift_coe (c : u.ResidueField) :
    (parameterConstantLift u T c : u.adicCompletion) = ClosedCompletion.coefficientSection u c := rfl

theorem parameter_comm_single_term (f : u.adicCompletion)
    (a : LinearMap.range (parameterProjection u T)) :
    (tateCommRestrict (parameterProjection u T) (lmulK u f) (lmulK u T.val) a : u.adicCompletion) =
      parameterProjection u T (T.val * (f * (a : u.adicCompletion) -
        parameterProjection u T (f * (a : u.adicCompletion)))) := by
  have haInt : (a : u.adicCompletion) ∈ u.adicCompletionIntegers :=
    (range_parameterProjection u T ▸ a.2 : (a : u.adicCompletion) ∈ adicIntegersKSubmod u)
  have hcomm : lmulK u f ∘ₗ lmulK u T.val = lmulK u T.val ∘ₗ lmulK u f := by
    apply LinearMap.ext; intro x
    show f * (T.val * x) = T.val * (f * x)
    ring
  rw [tateCommRestrict_apply, tateComm_eq_of_commute hcomm]
  show parameterProjection u T (T.val * (f * ↑a - parameterProjection u T (f * ↑a))) -
      parameterProjection u T (f * (T.val * ↑a - parameterProjection u T (T.val * ↑a))) = _
  rw [parameterProjection_of_mem u T (mul_mem T.mem_integers haInt), sub_self,
    mul_zero, _root_.map_zero, sub_zero]

theorem range_parameter_comm_le_constants (f : u.adicCompletion) :
    LinearMap.range (tateCommRestrict (parameterProjection u T) (lmulK u f) (lmulK u T.val)) ≤
      LinearMap.range (parameterConstantLift u T) := by
  rintro y ⟨a, rfl⟩
  obtain ⟨δ, hδ⟩ := sub_parameterProjection_mem u T (f * (a : u.adicCompletion))
  refine ⟨δ 0, ?_⟩
  apply Subtype.ext
  rw [parameterConstantLift_coe, parameter_comm_single_term, ← hδ, parameterProjection_shift]

theorem parameter_comm_higherPole_constant (n : ℕ) (hn : 1 ≤ n) (c : u.ResidueField) :
    tateCommRestrict (parameterProjection u T) (lmulK u (T.val⁻¹ ^ (n + 1)))
      (lmulK u T.val) (parameterConstantLift u T c) = 0 := by
  apply Subtype.ext
  rw [parameter_comm_single_term, parameterConstantLift_coe,
    parameterProjection_of_principalPart u T (monomial_mem_principalPartSpace u T n c), sub_zero]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have heq : T.val * (T.val⁻¹ ^ ((m + 1) + 1) * ClosedCompletion.coefficientSection u c) =
      T.val⁻¹ ^ (m + 1) * ClosedCompletion.coefficientSection u c := by
    rw [pow_succ', ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ T.ne_zero, one_mul]
  rw [heq, parameterProjection_of_principalPart u T (monomial_mem_principalPartSpace u T m c)]
  rfl

theorem parameter_comm_higherPole_trace_zero (n : ℕ) (hn : 1 ≤ n)
    [FiniteDimensional K (LinearMap.range (tateCommRestrict (parameterProjection u T)
      (lmulK u (T.val⁻¹ ^ (n + 1))) (lmulK u T.val)))] :
    tateCommTrace (parameterProjection u T) (lmulK u (T.val⁻¹ ^ (n + 1))) (lmulK u T.val) = 0 := by
  haveI : FiniteDimensional K u.ResidueField := Place.FiniteResidue.finite
  let A := LinearMap.range (parameterProjection u T)
  let C : Submodule K A := LinearMap.range (parameterConstantLift u T)
  let Q : A →ₗ[K] A := tateCommRestrict (parameterProjection u T)
    (lmulK u (T.val⁻¹ ^ (n + 1))) (lmulK u T.val)
  haveI : FiniteDimensional K C := LinearMap.finiteDimensional_range _
  have hrange : LinearMap.range Q ≤ C := range_parameter_comm_le_constants u T _
  have hstab : ∀ a ∈ C, Q a ∈ C := fun a _ => hrange (LinearMap.mem_range_self Q a)
  have hzero : Q.restrict hstab = 0 := by
    apply LinearMap.ext; intro a
    obtain ⟨c, hc⟩ := a.2
    apply Subtype.ext
    change Q (a : A) = 0
    rw [← hc]
    exact parameter_comm_higherPole_constant u T n hn c
  change finrankTrace Q = 0
  rw [finrankTrace_eq_trace_on_superspace Q C hrange hstab, hzero, map_zero]

variable [∀ v : Place K L, v.FiniteResidue]

theorem tateRes_higherParameterPole (n : ℕ) (hn : 1 ≤ n)
    (hfin : KwF4gRRTateCommFinite K L) :
    haveI := hfin u (T.val⁻¹ ^ (n + 1)) T.val
    tateRes u (T.val⁻¹ ^ (n + 1)) T.val = 0 := by
  haveI := hfin u (T.val⁻¹ ^ (n + 1)) T.val
  haveI := kwF4gRRTate_commFiniteGen u (parameterProjection u T)
    (sameRange_parameterProjection u T) (T.val⁻¹ ^ (n + 1)) T.val
  unfold tateRes
  rw [kwF4gRRTate_projectorIndep u (parameterProjection u T)
    (sameRange_parameterProjection u T) _ T.val T.mem_integers]
  exact parameter_comm_higherPole_trace_zero u T n hn

end ModularCurve.CompletionParameters
end IntervalsTuran.OriginalProof.Section2
