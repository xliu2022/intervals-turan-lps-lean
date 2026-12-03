/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Adaptations and concrete inputs copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.

Native Picard quotient maps adapt Def_ModularCurve_QExpFrobeniusModL from
TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionFrobeniusGeometry

/-! # Frobenius on the original degree-zero Picard quotient

Finite transcendental generation supplies all inputs for the actual norm
and degree formulas. The final maps have no geometric compatibility or norm
formula assumption: they use the proved inputs on the original q-expansion
field and send the class of a divisor to its native pushforward or pullback.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace ModularCurve

variable (K : Type*) [Field K] (Γ : Subgroup SL(2, ℤ))
variable (p : ℕ) [Fact p.Prime] [CharP K p]

def QExpFrobeniusInputsModL : Prop :=
  ∃ (_ : HasPrincipalDivisors K (qExpFunctionFieldC K Γ))
    (hfin : FiniteAlong K (qExpFrobeniusModL K Γ p)),
    FundamentalIdentityAlong K (qExpFrobeniusModL K Γ p)
        (qExpFrobeniusModL_isIntegral K Γ p) ∧
      NormFormulaAlong K (qExpFrobeniusModL K Γ p) hfin

theorem qExpFrobeniusInputsModL_and_finrankAlong_of_transcendental [IsAlgClosed K]
    (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
      FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
        (qExpFunctionFieldC K Γ)) :
    QExpFrobeniusInputsModL K Γ p ∧ finrankAlong K (qExpFrobeniusModL K Γ p) = p := by
  have : IsCurveOver K (qExpFunctionFieldC K Γ) :=
    QExpWeilTorsion.qExpFunctionField_isCurveOver K Γ hfg
  exact ⟨⟨inferInstance, QExpWeilTorsion.finiteAlong_qExpFrobeniusModL K Γ p hfg,
      QExpWeilTorsion.fundamentalIdentityAlong_qExpFrobeniusModL K Γ p hfg,
      QExpWeilTorsion.normFormulaAlong_qExpFrobeniusModL K Γ p hfg⟩,
    QExpWeilTorsion.finrankAlong_qExpFrobeniusModL K Γ p hfg⟩

def qExpFrobeniusPic0PushforwardModL (hfin : FiniteAlong K (qExpFrobeniusModL K Γ p))
    (hN : NormFormulaAlong K (qExpFrobeniusModL K Γ p) hfin) :
    Pic0 K (qExpFunctionFieldC K Γ) →+ Pic0 K (qExpFunctionFieldC K Γ) :=
  QuotientAddGroup.map _ _ (qExpFrobeniusDegZeroPushforwardModL K Γ p) (by
    rintro ⟨D, hD0⟩ hD
    simp only [AddSubgroup.mem_addSubgroupOf] at hD ⊢
    exact Divisor.isPrincipal_pushforwardAlong (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p) hfin hN hD)

theorem qExpFrobeniusPic0PushforwardModL_mk
    (hfin : FiniteAlong K (qExpFrobeniusModL K Γ p))
    (hN : NormFormulaAlong K (qExpFrobeniusModL K Γ p) hfin)
    (D : Divisor.degZero (K := K) (F := qExpFunctionFieldC K Γ)) :
    qExpFrobeniusPic0PushforwardModL K Γ p hfin hN (Pic0.mk D) =
      Pic0.mk (qExpFrobeniusDegZeroPushforwardModL K Γ p D) := rfl

def qExpFrobeniusDivPullbackModL [HasPrincipalDivisors K (qExpFunctionFieldC K Γ)] :
    Divisor K (qExpFunctionFieldC K Γ) →+ Divisor K (qExpFunctionFieldC K Γ) :=
  Divisor.pullbackAlong (qExpFrobeniusModL K Γ p) (qExpFrobeniusModL_isIntegral K Γ p)

def qExpFrobeniusDegZeroPullbackModL [HasPrincipalDivisors K (qExpFunctionFieldC K Γ)]
    (hFI : FundamentalIdentityAlong K (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p)) :
    Divisor.degZero (K := K) (F := qExpFunctionFieldC K Γ) →+
      Divisor.degZero (K := K) (F := qExpFunctionFieldC K Γ) :=
  ((qExpFrobeniusDivPullbackModL K Γ p).domRestrict _).codRestrict _
    fun D => Divisor.pullbackAlong_mem_degZero (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p) hFI D.2

def qExpFrobeniusPic0PullbackModL [HasPrincipalDivisors K (qExpFunctionFieldC K Γ)]
    (hFI : FundamentalIdentityAlong K (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p)) :
    Pic0 K (qExpFunctionFieldC K Γ) →+ Pic0 K (qExpFunctionFieldC K Γ) :=
  QuotientAddGroup.map _ _ (qExpFrobeniusDegZeroPullbackModL K Γ p hFI) (by
    rintro ⟨D, hD0⟩ hD
    simp only [AddSubgroup.mem_addSubgroupOf] at hD ⊢
    exact Divisor.isPrincipal_pullbackAlong (qExpFrobeniusModL K Γ p)
      (qExpFrobeniusModL_isIntegral K Γ p) hD)

variable [IsAlgClosed K]

variable (hfg : ∃ x : qExpFunctionFieldC K Γ, Transcendental K x ∧
  FiniteDimensional (IntermediateField.adjoin K ({x} : Set (qExpFunctionFieldC K Γ)))
    (qExpFunctionFieldC K Γ))

/-- Actual Frobenius pushforward on the original Picard group, with its norm
formula proved from the finite transcendental function field. -/
def qExpFrobeniusPushforwardOfTranscendental :
    Pic0 K (qExpFunctionFieldC K Γ) →+ Pic0 K (qExpFunctionFieldC K Γ) :=
  haveI : IsCurveOver K (qExpFunctionFieldC K Γ) :=
    QExpWeilTorsion.qExpFunctionField_isCurveOver K Γ hfg
  qExpFrobeniusPic0PushforwardModL K Γ p
    (QExpWeilTorsion.finiteAlong_qExpFrobeniusModL K Γ p hfg)
    (QExpWeilTorsion.normFormulaAlong_qExpFrobeniusModL K Γ p hfg)

theorem qExpFrobeniusPushforwardOfTranscendental_mk
    (D : Divisor.degZero (K := K) (F := qExpFunctionFieldC K Γ)) :
    qExpFrobeniusPushforwardOfTranscendental K Γ p hfg (Pic0.mk D) =
      Pic0.mk (qExpFrobeniusDegZeroPushforwardModL K Γ p D) := rfl

/-- Actual Frobenius pullback on the original Picard group, with the degree
identity proved from singleton fibres and ramification p. -/
def qExpFrobeniusPullbackOfTranscendental :
    Pic0 K (qExpFunctionFieldC K Γ) →+ Pic0 K (qExpFunctionFieldC K Γ) :=
  haveI : IsCurveOver K (qExpFunctionFieldC K Γ) :=
    QExpWeilTorsion.qExpFunctionField_isCurveOver K Γ hfg
  qExpFrobeniusPic0PullbackModL K Γ p
    (QExpWeilTorsion.fundamentalIdentityAlong_qExpFrobeniusModL K Γ p hfg)

theorem qExpFrobeniusPullbackOfTranscendental_mk
    (D : Divisor.degZero (K := K) (F := qExpFunctionFieldC K Γ)) :
    haveI : IsCurveOver K (qExpFunctionFieldC K Γ) :=
      QExpWeilTorsion.qExpFunctionField_isCurveOver K Γ hfg
    qExpFrobeniusPullbackOfTranscendental K Γ p hfg (Pic0.mk D) =
      Pic0.mk (qExpFrobeniusDegZeroPullbackModL K Γ p
        (QExpWeilTorsion.fundamentalIdentityAlong_qExpFrobeniusModL K Γ p hfg) D) := rfl

end ModularCurve
