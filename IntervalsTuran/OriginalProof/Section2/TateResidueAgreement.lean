/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Adapted from S_AlgebraicCurve_tateAgreement at
9e5f05a13048588eeef806e16f4cb2161801bc8a (Git blob 0cdb5dfb...).
-/
module
public import IntervalsTuran.OriginalProof.Section2.ClosedCompletionLaurentSplitting
public import IntervalsTuran.OriginalProof.Section2.TateProjectorIndependence

/-! # The Tate trace equals the original local residue

For algebraically closed constants, the finite Laurent principal part provides
an explicit projection. Its commutator with the uniformizer has image in the
constant field and acts there by multiplication by the native residue. Taking
the actual finite-rank trace and using projector independence proves equality.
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

namespace ModularCurve.KwF4gRRTate

section CohenKernelData

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]

structure TateCohenKernelData (u : Place K L) [u.FiniteResidue] where

  pC : u.adicCompletion →ₗ[K] u.adicCompletion

  pC_idem : ∀ x, pC (pC x) = pC x

  range_pC : LinearMap.range (tateProj u) = LinearMap.range pC

  liftκ : u.ResidueField →ₗ[K] LinearMap.range pC

  liftκ_inj : Function.Injective liftκ

  tateComm_mem_range_liftκ : ∀ (fh : u.adicCompletion) (a : LinearMap.range pC),
    tateCommRestrict pC (lmulK u fh)
      (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) a ∈ LinearMap.range liftκ

  tateComm_liftκ : ∀ (fh : u.adicCompletion) (c : u.ResidueField),
    tateCommRestrict pC (lmulK u fh)
      (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) (liftκ c)
      = liftκ (kwHgfV352_localResidueCompletion u fh * c)

variable {u : Place K L} [u.FiniteResidue]

theorem sameRangeIdemProjectors_of_kernelData (D : TateCohenKernelData u) :
    SameRangeIdemProjectors (tateProj u) D.pC where
  idem_pA x := congrFun (congrArg DFunLike.coe (tateProj_idem u)) x
  idem_pA' := D.pC_idem
  range_eq := D.range_pC

end CohenKernelData

section TraceComputation

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [HasCanonicalLocalResidueKStar K L]
variable {u : Place K L} [u.FiniteResidue]

theorem tateCommTrace_of_kernelData (D : TateCohenKernelData u) (fh : u.adicCompletion)
    [FiniteDimensional K (LinearMap.range
      (tateCommRestrict D.pC (lmulK u fh)
        (lmulK u (algebraMap L u.adicCompletion u.uniformizer))))] :
    tateCommTrace D.pC (lmulK u fh)
        (lmulK u (algebraMap L u.adicCompletion u.uniformizer))
      = Algebra.trace K u.ResidueField (kwHgfV352_localResidueCompletion u fh) := by
  haveI : FiniteDimensional K u.ResidueField := Place.FiniteResidue.finite
  set T := tateCommRestrict D.pC (lmulK u fh)
    (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) with hT
  set W : Submodule K (LinearMap.range D.pC) := LinearMap.range D.liftκ with hW
  haveI hWfin : FiniteDimensional K W := LinearMap.finiteDimensional_range D.liftκ

  have hrange : LinearMap.range T ≤ W := by
    rintro x ⟨a, rfl⟩; exact D.tateComm_mem_range_liftκ fh a

  have hstab : ∀ x ∈ W, T x ∈ W := by
    rintro x ⟨c, rfl⟩
    exact ⟨kwHgfV352_localResidueCompletion u fh * c, (D.tateComm_liftκ fh c).symm⟩

  let e : u.ResidueField ≃ₗ[K] W := LinearEquiv.ofInjective D.liftκ D.liftκ_inj
  have he_apply : ∀ c, ((e c : W) : LinearMap.range D.pC) = D.liftκ c := fun c => rfl

  have hconj : T.restrict hstab
      = e.conj (Algebra.lmul K u.ResidueField
          (kwHgfV352_localResidueCompletion u fh)) := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨c, rfl⟩ := e.surjective w
    apply Subtype.ext
    calc ((T.restrict hstab) (e c) : LinearMap.range D.pC)
        = T ((e c : W) : LinearMap.range D.pC) := rfl
      _ = T (D.liftκ c) := by rw [he_apply]
      _ = D.liftκ (kwHgfV352_localResidueCompletion u fh * c) := D.tateComm_liftκ fh c
      _ = ((e (kwHgfV352_localResidueCompletion u fh * c) : W) : LinearMap.range D.pC) :=
            (he_apply _).symm
      _ = (((e.conj (Algebra.lmul K u.ResidueField
              (kwHgfV352_localResidueCompletion u fh))) (e c) : W)
              : LinearMap.range D.pC) := by
            congr 1
            rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply,
              LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
            rfl

  calc tateCommTrace D.pC (lmulK u fh)
        (lmulK u (algebraMap L u.adicCompletion u.uniformizer))
      = finrankTrace T := rfl
    _ = LinearMap.trace K W (T.restrict hstab) :=
          finrankTrace_eq_trace_on_superspace T W hrange hstab
    _ = LinearMap.trace K W (e.conj (Algebra.lmul K u.ResidueField
          (kwHgfV352_localResidueCompletion u fh))) := by rw [hconj]
    _ = LinearMap.trace K u.ResidueField (Algebra.lmul K u.ResidueField
          (kwHgfV352_localResidueCompletion u fh)) :=
          LinearMap.trace_conj' (N := ↥W) (Algebra.lmul K u.ResidueField (kwHgfV352_localResidueCompletion u fh)) e
    _ = Algebra.trace K u.ResidueField (kwHgfV352_localResidueCompletion u fh) := rfl

end TraceComputation
end ModularCurve.KwF4gRRTate

open ModularCurve.KwF4gRRTate
namespace ModularCurve.ClosedCompletion
section CohenProjC

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

def integralProj (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) :
    u.adicCompletion →ₗ[K] u.adicCompletion :=
  (adicIntegersKSubmod u).subtype ∘ₗ Submodule.projectionOnto (adicIntegersKSubmod u) B hcompl

theorem integralProj_mem_integers (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) (x : u.adicCompletion) :
    integralProj u B hcompl x ∈ u.adicCompletionIntegers :=
  (Submodule.projectionOnto (adicIntegersKSubmod u) B hcompl x).2

theorem integralProj_of_mem (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) {x : u.adicCompletion}
    (hx : x ∈ u.adicCompletionIntegers) :
    integralProj u B hcompl x = x :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_left hcompl ⟨x, hx⟩)

theorem integralProj_of_mem_B (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) {x : u.adicCompletion}
    (hx : x ∈ B) :
    integralProj u B hcompl x = 0 :=
  congrArg Subtype.val (Submodule.projectionOnto_apply_right hcompl ⟨x, hx⟩)

theorem integralProj_idem (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) (x : u.adicCompletion) :
    integralProj u B hcompl (integralProj u B hcompl x) = integralProj u B hcompl x :=
  integralProj_of_mem u B hcompl (integralProj_mem_integers u B hcompl x)

theorem range_integralProj (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) :
    LinearMap.range (integralProj u B hcompl) = adicIntegersKSubmod u :=
  le_antisymm (fun x ⟨y, hy⟩ => hy ▸ integralProj_mem_integers u B hcompl y)
    (fun x hx => ⟨x, integralProj_of_mem u B hcompl hx⟩)

theorem sub_integralProj_mem_B (B : Submodule K u.adicCompletion)
    (hcompl : IsCompl (adicIntegersKSubmod u) B) (x : u.adicCompletion) :
    x - integralProj u B hcompl x ∈ B := by
  have htop : x ∈ adicIntegersKSubmod u ⊔ B := by
    rw [hcompl.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp htop
  subst hab
  rw [map_add, integralProj_of_mem u B hcompl ha,
    integralProj_of_mem_B u B hcompl hb, add_zero, add_sub_cancel_left]
  exact hb

end CohenProjC

section SingleTerm

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (B : Submodule K u.adicCompletion) (hcompl : IsCompl (adicIntegersKSubmod u) B)

theorem integralTateCommRestrict_single_term (fh : u.adicCompletion)
    (a : LinearMap.range (integralProj u B hcompl)) :
    (tateCommRestrict (integralProj u B hcompl) (lmulK u fh)
        (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) a
      : u.adicCompletion)
    = integralProj u B hcompl
        (algebraMap L u.adicCompletion u.uniformizer
          * (fh * (a : u.adicCompletion)
              - integralProj u B hcompl (fh * (a : u.adicCompletion)))) := by
  have haInt : (a : u.adicCompletion) ∈ u.adicCompletionIntegers :=
    (range_integralProj u B hcompl ▸ a.2 :
      (a : u.adicCompletion) ∈ adicIntegersKSubmod u)
  have hπ : algebraMap L u.adicCompletion u.uniformizer ∈ u.adicCompletionIntegers :=
    (kwHgfV352_algebraMap_mem_adicCompletionIntegers_iff u _).mpr u.uniformizer_mem
  have hcomm : lmulK u fh ∘ₗ lmulK u (algebraMap L u.adicCompletion u.uniformizer)
      = lmulK u (algebraMap L u.adicCompletion u.uniformizer) ∘ₗ lmulK u fh := by
    refine LinearMap.ext fun x => ?_
    show fh * (algebraMap L u.adicCompletion u.uniformizer * x) =
      algebraMap L u.adicCompletion u.uniformizer * (fh * x)
    ring
  rw [tateCommRestrict_apply, tateComm_eq_of_commute hcomm]

  show integralProj u B hcompl (_ * (fh * ↑a - integralProj u B hcompl (fh * ↑a)))
      - integralProj u B hcompl (fh * (_ * ↑a - integralProj u B hcompl (_ * ↑a)))
    = integralProj u B hcompl (_ * (fh * ↑a - integralProj u B hcompl (fh * ↑a)))
  rw [integralProj_of_mem u B hcompl (mul_mem hπ haInt), sub_self, mul_zero, _root_.map_zero, sub_zero]

end SingleTerm

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
  [IsAlgClosed K] [HasCanonicalLocalResidueKStar K L] (u : Place K L) [u.FiniteResidue]

def laurentIntegralProj : u.adicCompletion →ₗ[K] u.adicCompletion :=
  integralProj u (principalPartSpace u) (isCompl_integral_principalParts u)

theorem laurentIntegralProj_mem (x : u.adicCompletion) :
    laurentIntegralProj u x ∈ u.adicCompletionIntegers :=
  integralProj_mem_integers u _ _ x

theorem range_laurentIntegralProj :
    LinearMap.range (laurentIntegralProj u) = adicIntegersKSubmod u :=
  range_integralProj u _ _

theorem sub_laurentIntegralProj_mem (x : u.adicCompletion) :
    x - laurentIntegralProj u x ∈ principalPartSpace u :=
  sub_integralProj_mem_B u _ _ x

theorem laurentIntegralProj_uniformizer_mul_of_mem
    {z : u.adicCompletion} (hz : z ∈ principalPartSpace u) :
    laurentIntegralProj u (uniformizerHat u * z) =
      coefficientSection u (kwHgfV352_localResidueCompletion u z) := by
  obtain ⟨δ, rfl⟩ := hz
  have hshift := uniformizerHat_mul_principalPartMap_sub_mem u δ
  have hsplit : uniformizerHat u * principalPartMap u δ =
      coefficientSection u (δ 0) +
        (uniformizerHat u * principalPartMap u δ - coefficientSection u (δ 0)) :=
    (add_sub_cancel _ _).symm
  rw [locResCompl_principalPartMap, hsplit, map_add]
  change integralProj u _ _ _ + integralProj u _ _ _ = _
  rw [integralProj_of_mem u _ _ (coefficientSection_mem_integers u _),
    integralProj_of_mem_B u _ _ hshift, add_zero]

def residueLift : u.ResidueField →ₗ[K] LinearMap.range (laurentIntegralProj u) where
  toFun c := ⟨coefficientSection u c,
    (range_laurentIntegralProj u).symm ▸ coefficientSection_mem_adicIntegersKSubmod u c⟩
  map_add' a b := Subtype.ext (map_add _ a b)
  map_smul' r a := Subtype.ext ((coefficientSection u).toLinearMap.map_smul r a)

theorem residueLift_coe (c : u.ResidueField) :
    (residueLift u c : u.adicCompletion) = coefficientSection u c := rfl

theorem laurentTateCommRestrict_single_term (fh : u.adicCompletion)
    (a : LinearMap.range (laurentIntegralProj u)) :
    (tateCommRestrict (laurentIntegralProj u) (lmulK u fh)
      (lmulK u (algebraMap L u.adicCompletion u.uniformizer)) a : u.adicCompletion) =
    laurentIntegralProj u (algebraMap L u.adicCompletion u.uniformizer *
      (fh * (a : u.adicCompletion) - laurentIntegralProj u (fh * (a : u.adicCompletion)))) :=
  integralTateCommRestrict_single_term u (principalPartSpace u)
    (isCompl_integral_principalParts u) fh a


def residueKernelData : TateCohenKernelData u where
  pC := laurentIntegralProj u
  pC_idem := integralProj_idem u _ _
  range_pC := (range_tateProj u).trans (range_laurentIntegralProj u).symm
  liftκ := residueLift u
  liftκ_inj := fun a b h => (coefficientSection u).injective (congrArg Subtype.val h)
  tateComm_mem_range_liftκ fh a := by
    have hz := sub_laurentIntegralProj_mem u (fh * (a : u.adicCompletion))
    refine ⟨kwHgfV352_localResidueCompletion u
      (fh * (a : u.adicCompletion) - laurentIntegralProj u (fh * (a : u.adicCompletion))), ?_⟩
    apply Subtype.ext
    rw [residueLift_coe, laurentTateCommRestrict_single_term u fh a]
    exact (laurentIntegralProj_uniformizer_mul_of_mem u hz).symm
  tateComm_liftκ fh c := by
    apply Subtype.ext
    rw [residueLift_coe, laurentTateCommRestrict_single_term u fh (residueLift u c),
      residueLift_coe, laurentIntegralProj_uniformizer_mul_of_mem u
        (sub_laurentIntegralProj_mem u (fh * coefficientSection u c))]
    congr 1
    rw [kwHgfV352_localResidueCompletion_sub,
      kwHgfV352_localResidueCompletion_eq_zero_of_mem_integers u (laurentIntegralProj_mem u _),
      sub_zero, localResidueCompletion_mul_coefficientSection]

end ModularCurve.ClosedCompletion

namespace ModularCurve.KwF4gRRTate

theorem agreement_of_isAlgClosed {K L : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed K] [HasCanonicalLocalResidueKStar K L]
    [∀ u : Place K L, u.FiniteResidue]
    (hfin : KwF4gRRTateCommFinite K L) : KwF4gRRTateAgreement K L hfin := by
  intro u _ fh
  let D := ClosedCompletion.residueKernelData u
  have hp := sameRangeIdemProjectors_of_kernelData D
  haveI := hfin u fh (algebraMap L u.adicCompletion u.uniformizer)
  haveI := kwF4gRRTate_commFiniteGen u D.pC hp fh
    (algebraMap L u.adicCompletion u.uniformizer)
  unfold tateRes
  rw [kwF4gRRTate_projectorIndep u D.pC hp fh _
    (ClosedCompletion.uniformizerHat_mem_integers u)]
  exact tateCommTrace_of_kernelData D fh

end ModularCurve.KwF4gRRTate
end IntervalsTuran.OriginalProof.Section2
