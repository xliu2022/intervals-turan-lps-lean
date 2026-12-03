/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
From TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_AlgebraicCurve_tateTraceCompat_of_isSeparable (Git blob 7015bbcb...).
-/
module

public import IntervalsTuran.OriginalProof.Section2.TateCommutatorFinite

/-! # Independence of the Tate residue from the integral projection

Two idempotent projections onto the same ring of completed integers give the
same commutator trace against an integral multiplier. The proof factors the
projection difference through finite spaces of principal parts and uses
cyclicity of the actual finite-rank trace.
-/

@[expose] public section
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option synthInstance.maxHeartbeats 6400000
set_option linter.unusedSectionVars false

open AlgebraicCurve AlgebraicCurve.Place LinearMap Submodule

namespace ModularCurve.KwF4gRRTate

section AgreementReduce

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

theorem principalPart_mul_zero_of_mem_integers
    {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers)
    {a : u.adicCompletion} (ha : a ∈ u.adicCompletionIntegers) :
    gh * a - tateProj u (gh * a) = 0 := by
  rw [tateProj_of_mem u (mul_mem hgh ha), sub_self]

theorem tateCommRestrict_single_term
    {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers)
    (fh : u.adicCompletion) (a : LinearMap.range (tateProj u)) :
    (tateCommRestrict (tateProj u) (lmulK u fh) (lmulK u gh) a : u.adicCompletion)
      = tateProj u (gh * (fh * (a : u.adicCompletion)
          - tateProj u (fh * (a : u.adicCompletion)))) := by
  have haInt : (a : u.adicCompletion) ∈ u.adicCompletionIntegers :=
    (range_tateProj u ▸ a.2 : (a : u.adicCompletion) ∈ adicIntegersKSubmod u)
  have hcomm : lmulK u fh ∘ₗ lmulK u gh = lmulK u gh ∘ₗ lmulK u fh := by
    refine LinearMap.ext fun x => ?_; show fh * (gh * x) = gh * (fh * x); ring
  rw [tateCommRestrict_apply, tateComm_eq_of_commute hcomm]
  show tateProj u (gh * (fh * ↑a - tateProj u (fh * ↑a)))
      - tateProj u (fh * (gh * ↑a - tateProj u (gh * ↑a)))
    = tateProj u (gh * (fh * ↑a - tateProj u (fh * ↑a)))
  rw [principalPart_mul_zero_of_mem_integers u hgh haInt, mul_zero, _root_.map_zero, sub_zero]

end AgreementReduce

section DeltaLemmas

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (pA pA' : V →ₗ[K] V)

structure SameRangeIdemProjectors : Prop where
  idem_pA : ∀ x, pA (pA x) = pA x
  idem_pA' : ∀ x, pA' (pA' x) = pA' x
  range_eq : LinearMap.range pA = LinearMap.range pA'

variable {pA pA'}

theorem pA_fixes_range (h : SameRangeIdemProjectors pA pA') :
    ∀ x ∈ LinearMap.range pA, pA x = x := by
  rintro x ⟨y, rfl⟩; exact h.idem_pA y

theorem pA'_fixes_range (h : SameRangeIdemProjectors pA pA') :
    ∀ x ∈ LinearMap.range pA, pA' x = x := by
  rintro x hx
  rw [h.range_eq] at hx
  obtain ⟨y, rfl⟩ := hx
  exact h.idem_pA' y

theorem delta_zero_on_range (h : SameRangeIdemProjectors pA pA')
    {x : V} (hx : x ∈ LinearMap.range pA) :
    (pA - pA') x = 0 := by
  simp only [LinearMap.sub_apply, pA_fixes_range h x hx, pA'_fixes_range h x hx, sub_self]

theorem delta_range_subset (h : SameRangeIdemProjectors pA pA')
    (x : V) : (pA - pA') x ∈ LinearMap.range pA := by
  simp only [LinearMap.sub_apply]
  refine sub_mem (LinearMap.mem_range_self pA x) ?_
  rw [h.range_eq]; exact LinearMap.mem_range_self pA' x

end DeltaLemmas

section Mint

variable (K L : Type*) [Field K] [Field L] [Algebra K L]

def KwF4gRRTateProjectorIndep : Prop :=
  ∀ (u : Place K L) (pA' : u.adicCompletion →ₗ[K] u.adicCompletion),
    SameRangeIdemProjectors (tateProj u) pA' →
    ∀ (fh gh : u.adicCompletion), gh ∈ u.adicCompletionIntegers →
    ∀ [FiniteDimensional K (LinearMap.range
        (tateCommRestrict (tateProj u) (lmulK u fh) (lmulK u gh)))]
      [FiniteDimensional K (LinearMap.range
        (tateCommRestrict pA' (lmulK u fh) (lmulK u gh)))],
    tateCommTrace (tateProj u) (lmulK u fh) (lmulK u gh)
      = tateCommTrace pA' (lmulK u fh) (lmulK u gh)

end Mint

section DiffComputation

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (pA' : u.adicCompletion →ₗ[K] u.adicCompletion)

theorem tateCommRestrict_diff
    (h : SameRangeIdemProjectors (tateProj u) pA')
    {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers)
    (fh : u.adicCompletion) (a : LinearMap.range (tateProj u)) :
    (tateCommRestrict (tateProj u) (lmulK u fh) (lmulK u gh) a : u.adicCompletion)
      - tateComm pA' (lmulK u fh) (lmulK u gh) (a : u.adicCompletion)
      = (tateProj u - pA') (gh * fh * (a : u.adicCompletion))
        - gh * (tateProj u - pA') (fh * (a : u.adicCompletion)) := by

  have haO : (a : u.adicCompletion) ∈ u.adicCompletionIntegers :=
    (range_tateProj u ▸ a.2 : (a : u.adicCompletion) ∈ adicIntegersKSubmod u)

  have hmemO_of_rangeP : ∀ {x : u.adicCompletion},
      x ∈ LinearMap.range (tateProj u) → x ∈ u.adicCompletionIntegers := fun {x} hx =>
    (range_tateProj u ▸ hx : x ∈ adicIntegersKSubmod u)
  have hmemP_of_O : ∀ {x : u.adicCompletion},
      x ∈ u.adicCompletionIntegers → x ∈ LinearMap.range (tateProj u) := fun {x} hx => by
    rw [range_tateProj u]; exact hx

  rw [tateCommRestrict_single_term u hgh fh a]

  have hcomm : lmulK u fh ∘ₗ lmulK u gh = lmulK u gh ∘ₗ lmulK u fh := by
    refine LinearMap.ext fun x => ?_; show fh * (gh * x) = gh * (fh * x); ring
  have hghaP : gh * (a : u.adicCompletion) ∈ LinearMap.range (tateProj u) :=
    hmemP_of_O (mul_mem hgh haO)
  have hpA'_gha : pA' (gh * (a : u.adicCompletion)) = gh * (a : u.adicCompletion) :=
    pA'_fixes_range h _ hghaP
  have hpA'_single :
      tateComm pA' (lmulK u fh) (lmulK u gh) (a : u.adicCompletion)
      = pA' (gh * (fh * (a : u.adicCompletion)
          - pA' (fh * (a : u.adicCompletion)))) := by
    rw [tateComm_eq_of_commute hcomm]
    show pA' (gh * (fh * ↑a - pA' (fh * ↑a)))
        - pA' (fh * (gh * ↑a - pA' (gh * ↑a)))
      = pA' (gh * (fh * ↑a - pA' (fh * ↑a)))
    rw [hpA'_gha, sub_self, mul_zero, _root_.map_zero, sub_zero]
  rw [hpA'_single]

  set fa := fh * (a : u.adicCompletion)

  have hPfaO : tateProj u fa ∈ u.adicCompletionIntegers :=
    hmemO_of_rangeP (LinearMap.mem_range_self (tateProj u) fa)
  have hPfaO' : pA' fa ∈ u.adicCompletionIntegers :=
    hmemO_of_rangeP (h.range_eq ▸ LinearMap.mem_range_self pA' fa)

  have hghPfa : tateProj u (gh * tateProj u fa) = gh * tateProj u fa :=
    tateProj_of_mem u (mul_mem hgh hPfaO)
  have hghPfa' : pA' (gh * pA' fa) = gh * pA' fa :=
    pA'_fixes_range h _ (hmemP_of_O (mul_mem hgh hPfaO'))

  rw [mul_sub, map_sub, mul_sub, map_sub, hghPfa, hghPfa']
  simp only [LinearMap.sub_apply]
  rw [show gh * fh * (a : u.adicCompletion) = gh * fa from (mul_assoc gh fh _).symm ▸ rfl]
  ring

end DiffComputation

section DeltaQuotFactor

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {pA pA' : V →ₗ[K] V}

def deltaQuotFactor (h : SameRangeIdemProjectors pA pA') :
    (V ⧸ LinearMap.range pA) →ₗ[K] LinearMap.range pA :=
  (LinearMap.range pA).liftQ
    (LinearMap.codRestrict (LinearMap.range pA) (pA - pA') (delta_range_subset h))
    (fun x hx => by
      apply Subtype.ext
      exact delta_zero_on_range h hx)

theorem deltaQuotFactor_apply (h : SameRangeIdemProjectors pA pA') (x : V) :
    (deltaQuotFactor h (Submodule.Quotient.mk x) : V) = (pA - pA') x := rfl

end DeltaQuotFactor

section DiffTraceZero

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (pA' : u.adicCompletion →ₗ[K] u.adicCompletion)

def KwF4gRRTateCommFiniteGen : Prop :=
  ∀ (h : SameRangeIdemProjectors (tateProj u) pA') (fh gh : u.adicCompletion),
    FiniteDimensional K
      (LinearMap.range (tateCommRestrict pA' (lmulK u fh) (lmulK u gh)))

end DiffTraceZero

section KerInf

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (pA' : u.adicCompletion →ₗ[K] u.adicCompletion)

theorem ker_pA'_inf_integers (h : SameRangeIdemProjectors (tateProj u) pA') :
    LinearMap.ker pA' ⊓ adicIntegersKSubmod u = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨hker, hint⟩ := Submodule.mem_inf.mp hx
  have h0 : pA' x = 0 := LinearMap.mem_ker.mp hker

  have hxR : x ∈ LinearMap.range (tateProj u) := by rw [range_tateProj u]; exact hint

  have hpAx : pA' x = x := pA'_fixes_range h x hxR
  rw [Submodule.mem_bot, ← hpAx, h0]

theorem finiteDimensional_ker_pA'_inf_poleWindow
    (h : SameRangeIdemProjectors (tateProj u) pA')
    [u.FiniteResidue] (πh : u.adicCompletionIntegers) (hπh : Irreducible πh) (M : ℕ) :
    FiniteDimensional K
      ((LinearMap.ker pA' ⊓ poleWindowKSubmod u πh M : Submodule K _)) := by
  haveI := kwF4gRRTate_poleWindowFinite (K := K) (L := L) u πh hπh M
  set A := adicIntegersKSubmod u
  set P := poleWindowKSubmod u πh M
  let A' : Submodule K P := A.comap P.subtype
  let ι : (LinearMap.ker pA' ⊓ P : Submodule K _) →ₗ[K] P ⧸ A' :=
    (A'.mkQ).comp (Submodule.inclusion inf_le_right)
  refine FiniteDimensional.of_injective ι ?_
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro xh hxker
  obtain ⟨x, hxkp⟩ := xh
  obtain ⟨hxk, hxp⟩ := Submodule.mem_inf.mp hxkp
  simp only [ι, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero, Submodule.inclusion_apply] at hxker
  have hxA : x ∈ A := hxker
  have hx0 : x = 0 := by
    have hbot : x ∈ (⊥ : Submodule K u.adicCompletion) := by
      rw [← ker_pA'_inf_integers u pA' h]; exact Submodule.mem_inf.mpr ⟨hxk, hxA⟩
    exact (Submodule.mem_bot K).mp hbot
  exact Subtype.ext hx0

end KerInf

section Discharge

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable (pA' : u.adicCompletion →ₗ[K] u.adicCompletion)
variable [∀ u : Place K L, u.FiniteResidue]

theorem finiteDimensional_principalPart_pA'_range
    (h : SameRangeIdemProjectors (tateProj u) pA') (fh : u.adicCompletion) :
    FiniteDimensional K
      (LinearMap.range
        ((LinearMap.id - pA') ∘ₗ lmulK u fh ∘ₗ (adicIntegersKSubmod u).subtype)) := by
  obtain ⟨πh, hπh⟩ := IsDiscreteValuationRing.exists_irreducible u.adicCompletionIntegers
  obtain ⟨M, hfhM⟩ := kwF4gRRTate_clearPole u πh hπh fh
  haveI := finiteDimensional_ker_pA'_inf_poleWindow u pA' h πh hπh M
  apply Submodule.finiteDimensional_of_le
    (S₂ := LinearMap.ker pA' ⊓ poleWindowKSubmod u πh M)
  rintro x ⟨a, rfl⟩
  refine Submodule.mem_inf.mpr ⟨?_, ?_⟩
  ·
    rw [LinearMap.mem_ker]
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Submodule.subtype_apply, map_sub]
    exact sub_eq_zero.mpr (h.idem_pA' _).symm
  ·
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      Submodule.subtype_apply]
    refine sub_mem ?_ ?_
    · exact lmul_adicIntegers_subset_poleWindow u fh πh M hfhM ⟨a, a.2, rfl⟩
    · refine adicIntegersKSubmod_le_poleWindowKSubmod u πh M ?_
      have heq : LinearMap.range pA' = adicIntegersKSubmod u := by
        rw [← h.range_eq, range_tateProj u]
      exact heq.le (LinearMap.mem_range_self pA' _)

theorem kwF4gRRTate_commFiniteGen :
    KwF4gRRTateCommFiniteGen u pA' := by
  intro h fh gh

  haveI h3f := finiteDimensional_principalPart_pA'_range u pA' h fh
  haveI h3g := finiteDimensional_principalPart_pA'_range u pA' h gh
  set qf := (LinearMap.id - pA') ∘ₗ lmulK u fh ∘ₗ (adicIntegersKSubmod u).subtype
  set qg := (LinearMap.id - pA') ∘ₗ lmulK u gh ∘ₗ (adicIntegersKSubmod u).subtype
  set Wf := LinearMap.range qf
  set Wg := LinearMap.range qg

  set S₂ : Submodule K u.adicCompletion :=
    Submodule.map (pA' ∘ₗ lmulK u gh) Wf ⊔ Submodule.map (pA' ∘ₗ lmulK u fh) Wg with hS₂
  haveI : FiniteDimensional K S₂ := by
    haveI : FiniteDimensional K (Submodule.map (pA' ∘ₗ lmulK u gh) Wf : Submodule K _) :=
      inferInstance
    haveI : FiniteDimensional K (Submodule.map (pA' ∘ₗ lmulK u fh) Wg : Submodule K _) :=
      inferInstance
    exact Submodule.finiteDimensional_sup _ _

  set R := LinearMap.range (tateCommRestrict pA' (lmulK u fh) (lmulK u gh))
  suffices himg : Submodule.map (LinearMap.range pA').subtype R ≤ S₂ by
    haveI : FiniteDimensional K (Submodule.map (LinearMap.range pA').subtype R) :=
      Submodule.finiteDimensional_of_le himg
    exact (Submodule.equivMapOfInjective (LinearMap.range pA').subtype
        (LinearMap.range pA').injective_subtype R).symm.finiteDimensional

  rintro x ⟨y, hyR, rfl⟩
  obtain ⟨a, rfl⟩ := hyR

  have heq : LinearMap.range pA' = adicIntegersKSubmod u := by
    rw [← h.range_eq, range_tateProj u]
  have haO : (a : u.adicCompletion) ∈ adicIntegersKSubmod u := heq.le a.2
  set aO : adicIntegersKSubmod u := ⟨(a : u.adicCompletion), haO⟩
  have hcomm : lmulK u fh ∘ₗ lmulK u gh = lmulK u gh ∘ₗ lmulK u fh := by
    refine LinearMap.ext fun y' => ?_; show fh * (gh * y') = gh * (fh * y'); ring

  show (tateCommRestrict pA' (lmulK u fh) (lmulK u gh) a : u.adicCompletion) ∈ S₂
  rw [show (tateCommRestrict pA' (lmulK u fh) (lmulK u gh) a : u.adicCompletion)
      = tateComm pA' (lmulK u fh) (lmulK u gh) (a : u.adicCompletion) from rfl,
    tateComm_eq_of_commute hcomm]

  refine sub_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · exact ⟨qf aO, ⟨aO, rfl⟩, rfl⟩
  · exact ⟨qg aO, ⟨aO, rfl⟩, rfl⟩

end Discharge

section TermMaps

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)

def alphaMap (c : u.adicCompletion) :
    LinearMap.range (tateProj u) →ₗ[K] (u.adicCompletion ⧸ LinearMap.range (tateProj u)) :=
  (LinearMap.range (tateProj u)).mkQ ∘ₗ lmulK u c ∘ₗ (LinearMap.range (tateProj u)).subtype

theorem alphaMap_apply (c : u.adicCompletion) (a : LinearMap.range (tateProj u)) :
    alphaMap u c a = Submodule.Quotient.mk (c * (a : u.adicCompletion)) := rfl

def mulOnRange {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers) :
    LinearMap.range (tateProj u) →ₗ[K] LinearMap.range (tateProj u) :=
  (lmulK u gh).restrict (fun x hx => by
    have hxO : x ∈ u.adicCompletionIntegers :=
      (range_tateProj u ▸ hx : x ∈ adicIntegersKSubmod u)
    have hghx : gh * x ∈ u.adicCompletionIntegers := mul_mem hgh hxO
    rw [range_tateProj u]
    exact (show gh * x ∈ adicIntegersKSubmod u from hghx))

theorem mulOnRange_apply {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers)
    (a : LinearMap.range (tateProj u)) :
    (mulOnRange u hgh a : u.adicCompletion) = gh * (a : u.adicCompletion) := rfl

variable [u.FiniteResidue]

theorem finiteDimensional_range_alphaMap (c : u.adicCompletion) :
    FiniteDimensional K (LinearMap.range (alphaMap u c)) := by

  haveI hF21 := kwF4gRRTate_poleWindowImageFinite u c
  set Q1 := u.adicCompletion ⧸ LinearMap.range (tateProj u)
  set Q2 := u.adicCompletion ⧸ adicIntegersKSubmod u
  let eQ : Q1 ≃ₗ[K] Q2 := Submodule.quotEquivOfEq _ _ (range_tateProj u)

  have hmap : (LinearMap.range (alphaMap u c)).map (eQ : Q1 →ₗ[K] Q2)
      = Submodule.map (adicIntegersKSubmod u).mkQ
          (Submodule.map (lmulK u c) (adicIntegersKSubmod u)) := by
    apply le_antisymm
    · rintro x ⟨y, hy, rfl⟩
      obtain ⟨a, rfl⟩ := hy
      refine ⟨c * (a : u.adicCompletion), ⟨(a : u.adicCompletion), ?_, rfl⟩, ?_⟩
      · exact (range_tateProj u) ▸ a.2
      · rfl
    · rintro x ⟨y, ⟨av, hav, rfl⟩, rfl⟩
      refine ⟨alphaMap u c ⟨av, (range_tateProj u).symm ▸ hav⟩, ⟨_, rfl⟩, ?_⟩
      rfl
  have : FiniteDimensional K
      ((LinearMap.range (alphaMap u c)).map (eQ : Q1 →ₗ[K] Q2)) := by
    rw [hmap]; exact hF21
  exact (Submodule.equivMapOfInjective (eQ : Q1 →ₗ[K] Q2) eQ.injective
    (LinearMap.range (alphaMap u c))).symm.finiteDimensional

end TermMaps

section Cyclicity

variable {K L : Type*} [Field K] [Field L] [Algebra K L] (u : Place K L)
variable [u.FiniteResidue]
variable {pA' : u.adicCompletion →ₗ[K] u.adicCompletion}

scoped instance instFinDimRangeDeltaAlpha (h : SameRangeIdemProjectors (tateProj u) pA')
    (c : u.adicCompletion) :
    FiniteDimensional K (LinearMap.range (deltaQuotFactor h ∘ₗ alphaMap u c)) := by
  haveI := finiteDimensional_range_alphaMap u c
  rw [LinearMap.range_comp]
  infer_instance

scoped instance instFinDimRangeMulDeltaAlpha (h : SameRangeIdemProjectors (tateProj u) pA')
    (c : u.adicCompletion) {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers) :
    FiniteDimensional K
      (LinearMap.range (mulOnRange u hgh ∘ₗ deltaQuotFactor h ∘ₗ alphaMap u c)) := by
  haveI := finiteDimensional_range_alphaMap u c
  rw [LinearMap.range_comp, LinearMap.range_comp]
  infer_instance

theorem finrankTrace_term_eq (h : SameRangeIdemProjectors (tateProj u) pA')
    (fh : u.adicCompletion) {gh : u.adicCompletion} (hgh : gh ∈ u.adicCompletionIntegers) :
    finrankTrace (deltaQuotFactor h ∘ₗ alphaMap u (gh * fh))
      = finrankTrace (mulOnRange u hgh ∘ₗ deltaQuotFactor h ∘ₗ alphaMap u fh) := by

  set dQ := deltaQuotFactor h
  set α₁ := alphaMap u (gh * fh)
  set α₂ := alphaMap u fh
  set β := mulOnRange u hgh

  haveI hFα₁ : FiniteDimensional K (LinearMap.range α₁) :=
    finiteDimensional_range_alphaMap u (gh * fh)
  haveI hFα₂ : FiniteDimensional K (LinearMap.range α₂) :=
    finiteDimensional_range_alphaMap u fh
  haveI hFS₁ : FiniteDimensional K (LinearMap.range (α₁ ∘ₗ dQ)) := by
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range α₁)
    exact LinearMap.range_comp_le_range _ _
  haveI hFS₂ : FiniteDimensional K (LinearMap.range (α₂ ∘ₗ (β ∘ₗ dQ))) := by
    apply Submodule.finiteDimensional_of_le (S₂ := LinearMap.range α₂)
    exact LinearMap.range_comp_le_range _ _

  haveI hFT₂' : FiniteDimensional K (LinearMap.range ((β ∘ₗ dQ) ∘ₗ α₂)) :=
    instFinDimRangeMulDeltaAlpha u h fh hgh

  have hcyc₁ : finrankTrace (dQ ∘ₗ α₁) = finrankTrace (α₁ ∘ₗ dQ) :=
    finrankTrace_comp_comm α₁ dQ
  have hcyc₂ : finrankTrace ((β ∘ₗ dQ) ∘ₗ α₂) = finrankTrace (α₂ ∘ₗ (β ∘ₗ dQ)) :=
    finrankTrace_comp_comm α₂ (β ∘ₗ dQ)

  have hSeq : α₁ ∘ₗ dQ = α₂ ∘ₗ (β ∘ₗ dQ) := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.comp_apply]
    rw [alphaMap_apply, alphaMap_apply, mulOnRange_apply]
    congr 1
    ring

  show finrankTrace (dQ ∘ₗ α₁) = finrankTrace ((β ∘ₗ dQ) ∘ₗ α₂)
  rw [hcyc₁, hcyc₂]
  exact finrankTrace_congr hSeq

end Cyclicity

section Headline

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable [∀ u : Place K L, u.FiniteResidue]

theorem kwF4gRRTate_projectorIndep : KwF4gRRTateProjectorIndep K L := by
  intro u pA' h fh gh hgh _ _

  set Φ := tateCommRestrict (tateProj u) (lmulK u fh) (lmulK u gh)
  set Ψ' := tateCommRestrict pA' (lmulK u fh) (lmulK u gh)

  let e : LinearMap.range pA' ≃ₗ[K] LinearMap.range (tateProj u) :=
    LinearEquiv.ofEq _ _ h.range_eq.symm
  set Ψ := e.conj Ψ' with hΨdef

  haveI hFΨ : FiniteDimensional K (LinearMap.range Ψ) := by
    rw [hΨdef, range_conj_eq_map]
    infer_instance

  have hΨeq : finrankTrace Ψ = finrankTrace Ψ' := finrankTrace_conj e Ψ'
  show finrankTrace Φ = finrankTrace Ψ'
  rw [← hΨeq]

  set dQ := deltaQuotFactor h
  set T₁ := dQ ∘ₗ alphaMap u (gh * fh) with hT₁def
  set T₂ := mulOnRange u hgh ∘ₗ dQ ∘ₗ alphaMap u fh with hT₂def

  have hΦΨ : Φ - Ψ = T₁ - T₂ := by
    apply LinearMap.ext; intro a
    apply Subtype.ext

    simp only [LinearMap.sub_apply, AddSubgroupClass.coe_sub]

    have hΦv : (Φ a : u.adicCompletion)
        = (tateCommRestrict (tateProj u) (lmulK u fh) (lmulK u gh) a : u.adicCompletion) :=
      rfl
    have hΨv : (Ψ a : u.adicCompletion) = tateComm pA' (lmulK u fh) (lmulK u gh)
        (a : u.adicCompletion) := by
      show ((e.conj Ψ') a : u.adicCompletion) = _
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]

      have he_coe : ∀ (x : LinearMap.range pA'), ((e x : LinearMap.range (tateProj u)) :
          u.adicCompletion) = (x : u.adicCompletion) := fun x => rfl
      have hesymm_coe : ∀ (x : LinearMap.range (tateProj u)),
          ((e.symm x : LinearMap.range pA') : u.adicCompletion)
          = (x : u.adicCompletion) := fun x => rfl
      rw [he_coe, tateCommRestrict_apply, hesymm_coe]
    rw [hΦv, hΨv]

    rw [tateCommRestrict_diff u pA' h hgh fh a]

    have hT₁v : (T₁ a : u.adicCompletion)
        = (tateProj u - pA') (gh * fh * (a : u.adicCompletion)) := by
      simp only [T₁, LinearMap.comp_apply, dQ]
      rw [alphaMap_apply, deltaQuotFactor_apply]
    have hT₂v : (T₂ a : u.adicCompletion)
        = gh * (tateProj u - pA') (fh * (a : u.adicCompletion)) := by
      simp only [T₂, LinearMap.comp_apply, dQ]
      rw [alphaMap_apply, mulOnRange_apply, deltaQuotFactor_apply]
    rw [hT₁v, hT₂v]

  haveI hFT₁ : FiniteDimensional K (LinearMap.range T₁) :=
    instFinDimRangeDeltaAlpha u h (gh * fh)
  haveI hFT₂ : FiniteDimensional K (LinearMap.range T₂) :=
    instFinDimRangeMulDeltaAlpha u h fh hgh

  have hchain : finrankTrace Φ - finrankTrace Ψ = finrankTrace T₁ - finrankTrace T₂ := by
    rw [finrankTrace_sub Φ Ψ, finrankTrace_sub T₁ T₂]
    exact finrankTrace_congr hΦΨ
  rw [← sub_eq_zero, hchain, finrankTrace_term_eq u h fh hgh, sub_self]

end Headline

end ModularCurve.KwF4gRRTate
end IntervalsTuran.OriginalProof.Section2
