/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xizhi Liu
-/
module

public import IntervalsTuran.OriginalProof.Vendor.TianyiGammaH.HeckeOperatorFormsGammaH
public import IntervalsTuran.OriginalProof.Section2.HeckeNormalization
public import IntervalsTuran.OriginalProof.Section2.LPSHeckeCharacteristic
public import IntervalsTuran.OriginalProof.Vendor.QECertHeckeSpace.LPSCongruenceFiniteDimension
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix

@[expose] public section

/-!
# The actual GammaH Hecke operator at the top subgroup

The upstream subgroup and cusp-operator definitions retain their original
mathematical bodies. Equality `GammaH N ⊤ = Gamma0 N` gives an equivalence
of the genuine cusp spaces which preserves the underlying functions.

At weight two, the existing LPS cusp operator proves the actual `StableT`
condition. Thus the upstream operator takes its intended branch, and its
transport is the existing LPS operator. Their characteristic polynomials
are equal without a supplied operator-equality or stability assumption.
-/

set_option autoImplicit false

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.HeckeGammaZeroTransport

open QEC.Coding.TannerLiftedProduct
open scoped MatrixGroups ModularForm UpperHalfPlane

/-- Equality of the actual congruence subgroups transports their cusp spaces. -/
def cuspFormEquivOfEq {Γ Γ' : Subgroup SL(2, ℤ)} (h : Γ = Γ') (k : ℤ) :
    CuspForm Γ k ≃ₗ[ℂ] CuspForm Γ' k := by
  subst Γ'
  exact LinearEquiv.refl ℂ _

@[simp] theorem coe_cuspFormEquivOfEq {Γ Γ' : Subgroup SL(2, ℤ)}
    (h : Γ = Γ') (k : ℤ) (f : CuspForm Γ k) :
    ⇑(cuspFormEquivOfEq h k f) = ⇑f := by
  subst Γ'
  rfl

@[simp] theorem coe_cuspFormEquivOfEq_symm {Γ Γ' : Subgroup SL(2, ℤ)}
    (h : Γ = Γ') (k : ℤ) (f : CuspForm Γ' k) :
    ⇑((cuspFormEquivOfEq h k).symm f) = ⇑f := by
  subst Γ'
  rfl

/-- The canonical function-preserving equivalence at `H = ⊤`. -/
def gammaHTopEquivGamma0 (N : ℕ) (k : ℤ) :
    CuspForm (CohCarrier.GammaH N ⊤) k ≃ₗ[ℂ]
      CuspForm (CongruenceSubgroup.Gamma0 N) k :=
  cuspFormEquivOfEq CohCarrier.GammaH_top k

@[simp] theorem coe_gammaHTopEquivGamma0 (N : ℕ) (k : ℤ)
    (f : CuspForm (CohCarrier.GammaH N ⊤) k) :
    ⇑(gammaHTopEquivGamma0 N k f) = ⇑f :=
  coe_cuspFormEquivOfEq _ _ _

@[simp] theorem coe_gammaHTopEquivGamma0_symm (N : ℕ) (k : ℤ)
    (f : CuspForm (CongruenceSubgroup.Gamma0 N) k) :
    ⇑((gammaHTopEquivGamma0 N k).symm f) = ⇑f :=
  coe_cuspFormEquivOfEq_symm _ _ _

local instance gamma0CuspFiniteDimensional (N : ℕ) [NeZero N] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm (CongruenceSubgroup.Gamma0 N) k) :=
  lpsGamma0CuspFiniteDimensional N k

/-- Finite dimensionality is supplied by the existing congruence cusp theorem. -/
instance gammaHTopCuspFiniteDimensional (N : ℕ) [NeZero N] (k : ℤ) :
    FiniteDimensional ℂ (CuspForm (CohCarrier.GammaH N ⊤) k) :=
  LinearEquiv.finiteDimensional (gammaHTopEquivGamma0 N k).symm

/-- The genuine LPS cusp endomorphism proves the actual upstream stability
predicate at the top subgroup and weight two. -/
theorem stableT_top (N p : ℕ) [NeZero N] [Fact p.Prime] (hNp : p.Coprime N) :
    CuspForm.StableT N ⊤ 2 p := by
  rw [CuspForm.StableT, CohCarrier.GammaH_top]
  intro ρ _ f
  rw [← HeckeNormalization.coe_lpsCuspHeckeLinearMap_eq_heckeU_add_slash N p hNp ρ f]
  exact ⟨fun γ hγ => (lpsCuspHeckeLinearMap N p hNp f).slash_action_eq' γ hγ,
    (lpsCuspHeckeLinearMap N p hNp f).holo',
    fun _ hc => (lpsCuspHeckeLinearMap N p hNp f).zero_at_cusps' hc⟩

/-- Conjugating the actual upstream operator gives the actual LPS operator. -/
theorem conj_heckeTLinH_top (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hNp : p.Coprime N) :
    (gammaHTopEquivGamma0 N 2).conj
      (CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
        ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp)) =
      lpsCuspHeckeLinearMap N p hNp := by
  apply LinearMap.ext
  intro f
  apply DFunLike.coe_injective
  rw [LinearEquiv.conj_apply_apply, coe_gammaHTopEquivGamma0,
    CuspForm.coe_heckeTLinH_apply 2 (Fact.out : p.Prime)
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp)
      (stableT_top N p hNp), coe_gammaHTopEquivGamma0_symm,
    HeckeNormalization.coe_lpsCuspHeckeLinearMap_eq_heckeU_add_slash N p hNp
      (CuspForm.gammaLift N
        (CuspForm.unitOfPrimeNotDvd (Fact.out : p.Prime)
          ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp)))]

/-- The characteristic polynomial in the upstream GammaH comparison, at
`H = ⊤`, is exactly the characteristic polynomial used by the LPS bridge. -/
theorem charpoly_heckeTLinH_top (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hNp : p.Coprime N) :
    (CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp)).charpoly =
      (lpsCuspHeckeLinearMap N p hNp).charpoly := by
  rw [← LinearEquiv.charpoly_conj (gammaHTopEquivGamma0 N 2), conj_heckeTLinH_top]

/-- The actual top-subgroup operator supplies the reality premise of the
upstream common-integer-polynomial comparison. -/
theorem charpoly_heckeTLinH_top_map_conj (N p : ℕ) [NeZero N] [Fact p.Prime]
    (hNp : p.Coprime N) :
    (CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
      ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp)).charpoly.map
        (starRingEnd ℂ) =
      (CuspForm.heckeTLinH (M := N) (H := ⊤) 2 (Fact.out : p.Prime)
        ((Nat.Prime.coprime_iff_not_dvd (Fact.out : p.Prime)).mp hNp)).charpoly := by
  rw [charpoly_heckeTLinH_top]
  exact LPS.cuspHecke_charpoly_map_conj N p hNp

end IntervalsTuran.OriginalProof.Section2.HeckeGammaZeroTransport
