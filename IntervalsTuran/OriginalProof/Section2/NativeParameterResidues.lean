/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.CompletionParameterResidues

/-! # Native differential residues in every local parameter

Finite-rank commutators compute both the simple pole and all higher poles in
any order-one parameter. Native Tate agreement and the Kähler chain rule then
identify these values with the original local residue. The argument works in
all characteristics.
-/
@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 800000
set_option linter.unusedSectionVars false
open AlgebraicCurve AlgebraicCurve.Place LinearMap Submodule
open ModularCurve.KwF4gRRTate
namespace ModularCurve.CompletionParameters
variable {K L : Type*} [Field K] [Field L] [Algebra K L] [IsAlgClosed K]
  (u : Place K L) [u.FiniteResidue] (T : Parameter u)

theorem parameterConstantLift_injective : Function.Injective (parameterConstantLift u T) := by
  intro a b h
  exact ClosedCompletion.coefficientSection_injective u (congrArg Subtype.val h)

theorem parameter_comm_simplePole_constant (c : u.ResidueField) :
    tateCommRestrict (parameterProjection u T) (lmulK u T.val⁻¹)
      (lmulK u T.val) (parameterConstantLift u T c) = parameterConstantLift u T c := by
  apply Subtype.ext
  rw [parameter_comm_single_term, parameterConstantLift_coe]
  have hin : T.val⁻¹ * ClosedCompletion.coefficientSection u c ∈ principalPartSpace u T := by
    simpa only [zero_add, pow_one] using monomial_mem_principalPartSpace u T 0 c
  rw [parameterProjection_of_principalPart u T hin, sub_zero,
    ← mul_assoc, mul_inv_cancel₀ T.ne_zero, one_mul,
    parameterProjection_of_mem u T (ClosedCompletion.coefficientSection_mem_integers u c)]

theorem parameter_comm_simplePole_trace_one
    [FiniteDimensional K (LinearMap.range (tateCommRestrict (parameterProjection u T)
      (lmulK u T.val⁻¹) (lmulK u T.val)))] :
    tateCommTrace (parameterProjection u T) (lmulK u T.val⁻¹) (lmulK u T.val) = 1 := by
  haveI : FiniteDimensional K u.ResidueField := Place.FiniteResidue.finite
  let A := LinearMap.range (parameterProjection u T)
  let C : Submodule K A := LinearMap.range (parameterConstantLift u T)
  let Q : A →ₗ[K] A := tateCommRestrict (parameterProjection u T)
    (lmulK u T.val⁻¹) (lmulK u T.val)
  haveI : FiniteDimensional K C := LinearMap.finiteDimensional_range _
  have hrange : LinearMap.range Q ≤ C := range_parameter_comm_le_constants u T _
  have hstab : ∀ a ∈ C, Q a ∈ C := fun a _ => hrange (LinearMap.mem_range_self Q a)
  have hid : Q.restrict hstab = LinearMap.id := by
    apply LinearMap.ext; intro a
    obtain ⟨c, hc⟩ := a.2
    apply Subtype.ext
    change Q (a : A) = (a : A)
    rw [← hc]
    exact parameter_comm_simplePole_constant u T c
  let e : u.ResidueField ≃ₗ[K] C :=
    LinearEquiv.ofInjective (parameterConstantLift u T) (parameterConstantLift_injective u T)
  have hdim : Module.finrank K C = 1 := by
    rw [← e.finrank_eq, ← (ClosedCompletion.residueConstantsEquiv u).toLinearEquiv.finrank_eq]
    exact Module.finrank_self K
  haveI : Module.Free K C := Module.Free.of_divisionRing K C
  change finrankTrace Q = 1
  rw [finrankTrace_eq_trace_on_superspace Q C hrange hstab, hid]
  simpa only [hdim, Nat.cast_one] using (LinearMap.trace_id K C)

variable [∀ v : Place K L, v.FiniteResidue]

theorem tateRes_simpleParameterPole (hfin : KwF4gRRTateCommFinite K L) :
    haveI := hfin u T.val⁻¹ T.val
    tateRes u T.val⁻¹ T.val = 1 := by
  haveI := hfin u T.val⁻¹ T.val
  haveI := kwF4gRRTate_commFiniteGen u (parameterProjection u T)
    (sameRange_parameterProjection u T) T.val⁻¹ T.val
  unfold tateRes
  rw [kwF4gRRTate_projectorIndep u (parameterProjection u T)
    (sameRange_parameterProjection u T) _ T.val T.mem_integers]
  exact parameter_comm_simplePole_trace_one u T

variable [HasCanonicalLocalResidueKStar K L] [HasPrincipalDivisors K L]
  [Nontrivial Ω[L⁄K]] [u.DCoordGenerates]

theorem trace_localResidue_parameter_inv (t : L) (ht : u.ord t = 1) :
    Algebra.trace K u.ResidueField
      (u.localResidue (t⁻¹ * u.differentialCoeff (KaehlerDifferential.D K L t))) = 1 := by
  let hfin := kwF4gRRTate_commFinite (K := K) (L := L)
  let T := parameterOfOrdOne u t ht
  have htate := tateRes_simpleParameterPole u T hfin
  haveI := hfin u (algebraMap L u.adicCompletion t⁻¹) (algebraMap L u.adicCompletion t)
  haveI := hfin u (algebraMap L u.adicCompletion t⁻¹ *
    algebraMap L u.adicCompletion (u.differentialCoeff (KaehlerDifferential.D K L t)))
    (algebraMap L u.adicCompletion u.uniformizer)
  have hchain := kwTateRR2_derivationFactorSnd hfin u (algebraMap L u.adicCompletion t⁻¹) t
  have hagree := agreement_of_isAlgClosed hfin u
    (algebraMap L u.adicCompletion t⁻¹ *
      algebraMap L u.adicCompletion (u.differentialCoeff (KaehlerDifferential.D K L t)))
  rw [← map_mul, kwHgfV352_localResidueCompletion_algebraMap] at hagree
  rw [← hagree, map_mul, ← hchain]
  simpa only [T, parameterOfOrdOne, map_inv₀] using htate

theorem trace_localResidue_parameter_higherPole (t : L) (ht : u.ord t = 1)
    (n : ℕ) (hn : 1 ≤ n) :
    Algebra.trace K u.ResidueField
      (u.localResidue ((t ^ (n + 1))⁻¹ *
        u.differentialCoeff (KaehlerDifferential.D K L t))) = 0 := by
  let hfin := kwF4gRRTate_commFinite (K := K) (L := L)
  let T := parameterOfOrdOne u t ht
  have htate := tateRes_higherParameterPole u T n hn hfin
  haveI := hfin u (algebraMap L u.adicCompletion (t ^ (n + 1))⁻¹)
    (algebraMap L u.adicCompletion t)
  haveI := hfin u (algebraMap L u.adicCompletion (t ^ (n + 1))⁻¹ *
    algebraMap L u.adicCompletion (u.differentialCoeff (KaehlerDifferential.D K L t)))
    (algebraMap L u.adicCompletion u.uniformizer)
  have hchain := kwTateRR2_derivationFactorSnd hfin u
    (algebraMap L u.adicCompletion (t ^ (n + 1))⁻¹) t
  have hagree := agreement_of_isAlgClosed hfin u
    (algebraMap L u.adicCompletion (t ^ (n + 1))⁻¹ *
      algebraMap L u.adicCompletion (u.differentialCoeff (KaehlerDifferential.D K L t)))
  rw [← map_mul, kwHgfV352_localResidueCompletion_algebraMap] at hagree
  rw [← hagree, map_mul, ← hchain]
  simpa only [T, parameterOfOrdOne, map_inv₀, map_pow, inv_pow] using htate

end ModularCurve.CompletionParameters
end IntervalsTuran.OriginalProof.Section2
