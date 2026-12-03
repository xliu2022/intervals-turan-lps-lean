/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Exact original retained in verification/resume-work/hecke/upstream/.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import IntervalsTuran.OriginalProof.Section2.QExpansionDegeneracy
public import IntervalsTuran.OriginalProof.Section2.HeckeOrbitMultiplicity

@[expose] public section

/-! # Explicit cosets for the actual Hecke point correspondence

The representatives cover the actual upper congruence subgroup quotient and
are pairwise disjoint. Integral matrix conjugation identifies that subgroup
with the auxiliary level and preserves stabilizer cardinalities.
-/

set_option autoImplicit false
noncomputable section
open Matrix CongruenceSubgroup Matrix.SpecialLinearGroup ModularForm UpperHalfPlane
open scoped MatrixGroups

namespace CohCarrier

def Gamma0Upper (ℓ : ℕ) : Subgroup SL(2, ℤ) where
  carrier := { g | (g 0 1 : ZMod ℓ) = 0 }
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    change ((a 0 1 : ℤ) : ZMod ℓ) = 0 at ha
    change ((b 0 1 : ℤ) : ZMod ℓ) = 0 at hb
    change (((a * b) 0 1 : ℤ) : ZMod ℓ) = 0
    have h : (a * b) 0 1 = a 0 0 * b 0 1 + a 0 1 * b 1 1 := by
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    rw [h]
    push_cast
    rw [ha, hb]
    ring
  inv_mem' := by
    intro a ha
    simp only [Set.mem_setOf_eq] at *
    rw [SL2_inv_expl a]
    simp only [cons_val_zero, cons_val_one, Int.cast_neg, neg_eq_zero] at *
    exact ha

@[simp]
theorem mem_Gamma0Upper {ℓ : ℕ} {A : SL(2, ℤ)} : A ∈ Gamma0Upper ℓ ↔ (A 0 1 : ZMod ℓ) = 0 :=
  Iff.rfl


variable (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ)

def conjUpperMat (A : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ A 0 1) : SL(2, ℤ) :=
  ⟨!![A 0 0, A 0 1 / ℓ; A 1 0 * ℓ, A 1 1], by
    rw [Matrix.det_fin_two_of]
    have hdet := Matrix.SpecialLinearGroup.det_coe A
    rw [Matrix.det_fin_two] at hdet
    have hbc : A 0 1 / ℓ * (A 1 0 * ℓ) = A 0 1 * A 1 0 := by
      rw [mul_comm (A 1 0) _, ← mul_assoc, Int.ediv_mul_cancel h]
    rw [hbc]
    exact hdet⟩

@[simp] theorem conjUpperMat_apply_11 (A : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ A 0 1) :
    (conjUpperMat ℓ A h) 1 1 = A 1 1 := by
  simp [conjUpperMat]

@[simp] theorem conjUpperMat_apply_10 (A : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ A 0 1) :
    (conjUpperMat ℓ A h) 1 0 = A 1 0 * ℓ := by
  simp [conjUpperMat]

abbrev GammaHUpper : Subgroup ↥(GammaH M H) := (Gamma0Upper ℓ).subgroupOf (GammaH M H)

theorem dvd_of_mem_GammaHUpper (γ : ↥(GammaHUpper M H ℓ)) : (ℓ : ℤ) ∣ (γ : SL(2, ℤ)) 0 1 := by
  have h : ((γ : ↥(GammaH M H)) : SL(2, ℤ)) ∈ Gamma0Upper ℓ := Subgroup.mem_subgroupOf.mp γ.2
  rw [mem_Gamma0Upper] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h

theorem conjUpperMat_mem (γ : ↥(GammaHUpper M H ℓ)) :
    conjUpperMat ℓ (γ : SL(2, ℤ)) (dvd_of_mem_GammaHUpper M H ℓ γ) ∈ GammaH M H := by
  obtain ⟨hγ0, hγH⟩ := mem_GammaH_iff.mp (γ : ↥(GammaH M H)).2
  rw [mem_GammaH_iff]
  refine ⟨?_, ?_⟩
  · rw [Gamma0_mem, conjUpperMat_apply_10, Int.cast_mul, Gamma0_mem.mp hγ0, zero_mul]
  ·
    convert hγH using 1
    ext
    simp only [val_gamma0Units, Gamma0Map, MonoidHom.coe_mk, OneHom.coe_mk, conjUpperMat_apply_11]


end CohCarrier

namespace CohCarrier

theorem gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap (M ℓ : ℕ) [NeZero M] [NeZero ℓ]
    (H : Subgroup (ZMod M)ˣ) :
    CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ) =
      CohCarrier.GammaH (M * ℓ) (H.comap (ZMod.unitsMap (dvd_mul_right M ℓ))) := by
  ext A
  rw [Subgroup.mem_inf, CohCarrier.mem_GammaH_iff, CohCarrier.mem_GammaH_iff]
  constructor
  · rintro ⟨⟨hA0, hH⟩, hA0'⟩
    refine ⟨hA0', ?_⟩
    rw [Subgroup.mem_comap]
    convert hH using 1
    rw [Units.ext_iff, ZMod.unitsMap_val, CohCarrier.val_gamma0Units, CohCarrier.val_gamma0Units]
    show ZMod.cast (((A 1 1 : ℤ) : ZMod (M * ℓ))) = ((A 1 1 : ℤ) : ZMod M)
    rw [ZMod.cast_intCast (dvd_mul_right M ℓ)]
  · rintro ⟨hA0', hH⟩
    have hA0 : A ∈ CongruenceSubgroup.Gamma0 M := by
      have h := CongruenceSubgroup.Gamma0_mem.mp hA0'
      rw [CongruenceSubgroup.Gamma0_mem]
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h ⊢
      exact (Int.natCast_dvd_natCast.mpr (dvd_mul_right M ℓ)).trans h
    refine ⟨⟨hA0, ?_⟩, hA0'⟩
    rw [Subgroup.mem_comap] at hH
    convert hH using 1
    rw [Units.ext_iff, ZMod.unitsMap_val, CohCarrier.val_gamma0Units, CohCarrier.val_gamma0Units]
    show ((A 1 1 : ℤ) : ZMod M) = ZMod.cast (((A 1 1 : ℤ) : ZMod (M * ℓ)))
    rw [ZMod.cast_intCast (dvd_mul_right M ℓ)]

end CohCarrier

namespace ModularCurve

theorem xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap (M ℓ : ℕ) [NeZero M] [NeZero ℓ]
    (H : Subgroup (ZMod M)ˣ) :
    ModularCurve.xHTopFunctionFieldC ℚ M H (M * ℓ) =
      ModularCurve.xHFunctionField (M * ℓ) (H.comap (ZMod.unitsMap (dvd_mul_right M ℓ))) := by
  show ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ)) =
    ModularCurve.qExpFunctionFieldC ℚ (CohCarrier.GammaH (M * ℓ) (H.comap (ZMod.unitsMap (dvd_mul_right M ℓ))))
  rw [CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap]

namespace HeckePointCosets

section Cosets

variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Γ" => CohCarrier.GammaH M H
local notation "U" => CohCarrier.GammaHUpper M H ℓ

theorem hℓ0 : ℓ ≠ 0 := (Fact.out : ℓ.Prime).ne_zero
theorem hℓ0' : (ℓ : ℤ) ≠ 0 := by exact_mod_cast hℓ0 ℓ

omit [NeZero M] in

theorem mem_GammaH_of_apply_11_eq_one {A : SL(2, ℤ)} (h0 : A ∈ CongruenceSubgroup.Gamma0 M) (h11 : ((A 1 1 : ℤ) : ZMod M) = 1) :
    A ∈ Γ := by
  rw [CohCarrier.mem_GammaH_iff]
  refine ⟨h0, ?_⟩
  have : CohCarrier.gamma0Units M ⟨A, h0⟩ = 1 := Units.ext (by rw [CohCarrier.val_gamma0Units]; exact h11)
  rw [this]; exact one_mem H

def Tpow (j : ℤ) : Γ :=
  ⟨ModularGroup.T ^ j, mem_GammaH_of_apply_11_eq_one M H
    (by rw [CongruenceSubgroup.Gamma0_mem, ModularGroup.coe_T_zpow]; simp)
    (by rw [ModularGroup.coe_T_zpow]; simp)⟩

@[scoped simp] theorem coe_Tpow (j : ℤ) : ((Tpow M H j : Γ) : SL(2, ℤ)) = ModularGroup.T ^ j := rfl

theorem exists_bezout (h : ¬ ℓ ∣ M) : ∃ ab : ℤ × ℤ, (ℓ : ℤ) * ab.1 - ab.2 * M = 1 := by
  have hcop : Nat.Coprime ℓ M := (Nat.Prime.coprime_iff_not_dvd Fact.out).mpr h
  obtain ⟨u, v, huv⟩ := (Nat.isCoprime_iff_coprime.mpr hcop)
  exact ⟨(u, -v), by linarith [huv, mul_comm u (ℓ : ℤ)]⟩

def bez : ℤ × ℤ :=
  if h : ¬ ℓ ∣ M then (exists_bezout M ℓ h).choose else (0, 0)

theorem bez_spec (h : ¬ ℓ ∣ M) : (ℓ : ℤ) * (bez M ℓ).1 - (bez M ℓ).2 * M = 1 := by
  rw [bez, dif_pos h]
  exact (exists_bezout M ℓ h).choose_spec

def gInfMat : Matrix (Fin 2) (Fin 2) ℤ :=
  !![ℓ * (bez M ℓ).1, (bez M ℓ).2; M, 1]

theorem det_gInfMat (h : ¬ ℓ ∣ M) : (gInfMat M ℓ).det = 1 := by
  rw [gInfMat, Matrix.det_fin_two_of]
  linarith [bez_spec M ℓ h]

def gInf : Γ :=
  if h : ¬ ℓ ∣ M then
    ⟨(⟨gInfMat M ℓ, det_gInfMat M ℓ h⟩ : SL(2, ℤ)),
      mem_GammaH_of_apply_11_eq_one M H
        (CongruenceSubgroup.Gamma0_mem.mpr (by
          change ((M : ℤ) : ZMod M) = 0
          simp))
        (by change ((1 : ℤ) : ZMod M) = 1; simp)⟩
  else 1

theorem coe_gInf (h : ¬ ℓ ∣ M) :
    (((gInf M H ℓ : Γ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = gInfMat M ℓ := by
  rw [gInf, dif_pos h]

def gPrimeMat : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(bez M ℓ).1, (bez M ℓ).2; M, ℓ]

theorem det_gPrimeMat (h : ¬ ℓ ∣ M) : (gPrimeMat M ℓ).det = 1 := by
  rw [gPrimeMat, Matrix.det_fin_two_of]
  linarith [bez_spec M ℓ h]

def gPrime : CongruenceSubgroup.Gamma0 M :=
  if h : ¬ ℓ ∣ M then
    ⟨(⟨gPrimeMat M ℓ, det_gPrimeMat M ℓ h⟩ : SL(2, ℤ)),
      CongruenceSubgroup.Gamma0_mem.mpr (by
        change ((M : ℤ) : ZMod M) = 0
        simp)⟩
  else 1

theorem coe_gPrime (h : ¬ ℓ ∣ M) :
    (((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      gPrimeMat M ℓ := by
  rw [gPrime, dif_pos h]

def rep : Option (Fin ℓ) → Γ
  | some j => Tpow M H (j : ℕ)
  | none => gInf M H ℓ

def idxSet : Finset (Option (Fin ℓ)) :=
  Finset.univ.filter fun i => i.isSome ∨ ¬ ℓ ∣ M

omit [NeZero M] [Fact ℓ.Prime] in
@[scoped simp] theorem some_mem_idxSet (j : Fin ℓ) : some j ∈ idxSet M ℓ := by
  simp [idxSet]

omit [NeZero M] [Fact ℓ.Prime] in
@[scoped simp] theorem none_mem_idxSet : none ∈ idxSet M ℓ ↔ ¬ ℓ ∣ M := by
  simp [idxSet]

omit [NeZero M] [Fact ℓ.Prime] in
theorem mem_idxSet_iff (i : Option (Fin ℓ)) : i ∈ idxSet M ℓ ↔ (i.isSome ∨ ¬ ℓ ∣ M) := by
  simp [idxSet]

omit [NeZero M] in

theorem mem_upper_iff (γ : Γ) :
    γ ∈ U ↔ (((γ : SL(2, ℤ)) 0 1 : ℤ) : ZMod ℓ) = 0 := by
  rw [Subgroup.mem_subgroupOf, CohCarrier.mem_Gamma0Upper]

omit [NeZero M] [Fact ℓ.Prime] in
theorem SL_mul_apply01 (A B : SL(2, ℤ)) :
    (A * B) 0 1 = A 0 0 * B 0 1 + A 0 1 * B 1 1 := by
  simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]

omit [NeZero M] [Fact ℓ.Prime] in
theorem SL_inv_apply (A : SL(2, ℤ)) :
    (A⁻¹) 0 0 = A 1 1 ∧ (A⁻¹) 0 1 = -A 0 1 ∧ (A⁻¹) 1 0 = -A 1 0 ∧ (A⁻¹) 1 1 = A 0 0 := by
  simp [Matrix.SpecialLinearGroup.SL2_inv_expl]

omit [NeZero M] [Fact ℓ.Prime] in
theorem T_zpow_apply (j : ℤ) :
    (ModularGroup.T ^ j) 0 0 = 1 ∧ (ModularGroup.T ^ j) 0 1 = j ∧ (ModularGroup.T ^ j) 1 0 = 0 ∧
      (ModularGroup.T ^ j) 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [ModularGroup.coe_T_zpow]

theorem gInf_apply (h : ¬ ℓ ∣ M) :
    ((gInf M H ℓ : Γ) : SL(2, ℤ)) 0 0 = ℓ * (bez M ℓ).1 ∧
    ((gInf M H ℓ : Γ) : SL(2, ℤ)) 0 1 = (bez M ℓ).2 ∧
    ((gInf M H ℓ : Γ) : SL(2, ℤ)) 1 0 = M ∧
    ((gInf M H ℓ : Γ) : SL(2, ℤ)) 1 1 = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · show (((gInf M H ℓ : Γ) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) _ _ = _
    rw [coe_gInf M H ℓ h]; simp [gInfMat]

theorem gPrime_apply (h : ¬ ℓ ∣ M) :
    ((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) 0 0 = (bez M ℓ).1 ∧
    ((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) 0 1 = (bez M ℓ).2 ∧
    ((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) 1 0 = M ∧
    ((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) 1 1 = ℓ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · show (((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) _ _ = _
    rw [coe_gPrime M ℓ h]; simp [gPrimeMat]

theorem gPrime_apply_11_mod (h : ¬ ℓ ∣ M) :
    ((((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) 1 1 : ℤ) : ZMod M) = ℓ := by
  rw [(gPrime_apply M ℓ h).2.2.2, Int.cast_natCast]

theorem not_dvd_apply00 (h : ℓ ∣ M) (γ : Γ) :
    (((γ : SL(2, ℤ)) 0 0 : ℤ) : ZMod ℓ) ≠ 0 := by
  intro h0
  have hdet := Matrix.det_fin_two (((γ : SL(2, ℤ))) : Matrix (Fin 2) (Fin 2) ℤ)
  rw [Matrix.SpecialLinearGroup.det_coe] at hdet
  have h10 : (((γ : SL(2, ℤ)) 1 0 : ℤ) : ZMod ℓ) = 0 := by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := CongruenceSubgroup.Gamma0_mem.mp (CohCarrier.GammaH_le_Gamma0 H γ.2)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact (Int.natCast_dvd_natCast.mpr h).trans this
  have := congrArg (fun z : ℤ => (z : ZMod ℓ)) hdet
  simp only [Int.cast_one, Int.cast_sub, Int.cast_mul] at this
  rw [show (((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) = (γ : SL(2, ℤ)) 0 0 from rfl,
    show (((γ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℤ) = (γ : SL(2, ℤ)) 1 0 from rfl,
    h0, h10] at this
  simp at this

theorem bez2_ne_zero (h : ¬ ℓ ∣ M) : (((bez M ℓ).2 : ℤ) : ZMod ℓ) ≠ 0 := by
  intro h0
  have := congrArg (fun z : ℤ => (z : ZMod ℓ)) (bez_spec M ℓ h)
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, h0,
    Int.cast_one, zero_sub] at this
  simp at this

theorem cover (g : Γ) :
    ∃ i ∈ idxSet M ℓ, g * (rep M H ℓ i)⁻¹ ∈ U := by
  by_cases h00 : (((g : SL(2, ℤ)) 0 0 : ℤ) : ZMod ℓ) = 0
  · have hN : ¬ ℓ ∣ M := fun hd => not_dvd_apply00 M H ℓ hd g h00
    refine ⟨none, (none_mem_idxSet M ℓ).mpr hN, ?_⟩
    rw [mem_upper_iff]
    simp only [rep, Subgroup.coe_mul, InvMemClass.coe_inv, SL_mul_apply01,
      (SL_inv_apply _).2.1, (SL_inv_apply _).2.2.2, (gInf_apply M H ℓ hN).1,
      (gInf_apply M H ℓ hN).2.1]
    push_cast
    rw [h00]; simp
  · obtain ⟨z, hz⟩ : ∃ z : ZMod ℓ, z * (((g : SL(2, ℤ)) 0 0 : ℤ) : ZMod ℓ) =
        (((g : SL(2, ℤ)) 0 1 : ℤ) : ZMod ℓ) := by
      refine ⟨(((g : SL(2, ℤ)) 0 1 : ℤ) : ZMod ℓ) *
        (((g : SL(2, ℤ)) 0 0 : ℤ) : ZMod ℓ)⁻¹, ?_⟩
      exact inv_mul_cancel_right₀ (G₀ := ZMod ℓ) h00 _
    refine ⟨some ⟨z.val, z.val_lt⟩, some_mem_idxSet M ℓ _, ?_⟩
    rw [mem_upper_iff]
    simp only [rep, Subgroup.coe_mul, InvMemClass.coe_inv, SL_mul_apply01, coe_Tpow,
      ← zpow_neg, (T_zpow_apply _).2.1, (T_zpow_apply _).2.2.2]
    push_cast
    rw [ZMod.natCast_val, ZMod.cast_id', id, ← hz]; ring

theorem disjoint (i : Option (Fin ℓ)) (hi : i ∈ idxSet M ℓ) (j : Option (Fin ℓ))
    (hj : j ∈ idxSet M ℓ) (hij : rep M H ℓ i * (rep M H ℓ j)⁻¹ ∈ U) :
    i = j := by
  rw [mem_upper_iff] at hij
  simp only [Subgroup.coe_mul, InvMemClass.coe_inv, SL_mul_apply01, (SL_inv_apply _).2.1,
    (SL_inv_apply _).2.2.2] at hij
  cases i with
  | none =>
    have hN := (none_mem_idxSet M ℓ).mp hi
    cases j with
    | none => rfl
    | some j =>
      exfalso
      simp only [rep, coe_Tpow, (T_zpow_apply _).1, (T_zpow_apply _).2.1,
        (gInf_apply M H ℓ hN).1, (gInf_apply M H ℓ hN).2.1] at hij
      push_cast at hij
      apply bez2_ne_zero M ℓ hN
      simpa using hij
  | some i =>
    cases j with
    | none =>
      have hN := (none_mem_idxSet M ℓ).mp hj
      exfalso
      simp only [rep, coe_Tpow, (T_zpow_apply _).1, (T_zpow_apply _).2.1,
        (gInf_apply M H ℓ hN).1, (gInf_apply M H ℓ hN).2.1] at hij
      push_cast at hij
      apply bez2_ne_zero M ℓ hN
      simpa using hij
    | some j =>
      simp only [rep, coe_Tpow, (T_zpow_apply _).1, (T_zpow_apply _).2.1] at hij
      push_cast at hij
      have : ((i : ℕ) : ZMod ℓ) = ((j : ℕ) : ZMod ℓ) := by linear_combination hij
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at this
      exact congrArg some (Fin.ext this)

end Cosets

section Up

variable (M : ℕ) (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [NeZero ℓ]

local notation "Γ" => CohCarrier.GammaH M H
local notation "U" => CohCarrier.GammaHUpper M H ℓ
local notation "Γ'" => (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ))

theorem conjUpperMat_mem_top (h : U) :
    CohCarrier.conjUpperMat ℓ (h : SL(2, ℤ)) (CohCarrier.dvd_of_mem_GammaHUpper M H ℓ h) ∈ Γ' := by
  refine Subgroup.mem_inf.mpr ⟨CohCarrier.conjUpperMat_mem M H ℓ h, ?_⟩
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, CohCarrier.conjUpperMat_apply_10]
  have := CongruenceSubgroup.Gamma0_mem.mp (CohCarrier.GammaH_le_Gamma0 H (h : Γ).2)
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  push_cast
  exact mul_dvd_mul this dvd_rfl

def up (h : U) : ↥Γ' :=
  ⟨CohCarrier.conjUpperMat ℓ (h : SL(2, ℤ)) (CohCarrier.dvd_of_mem_GammaHUpper M H ℓ h), conjUpperMat_mem_top M H ℓ h⟩

@[scoped simp] theorem coe_up (h : U) :
    ((up M H ℓ h : ↥Γ') : SL(2, ℤ)) =
      CohCarrier.conjUpperMat ℓ (h : SL(2, ℤ)) (CohCarrier.dvd_of_mem_GammaHUpper M H ℓ h) := rfl

theorem conjUpperMat_apply (A : SL(2, ℤ)) (h : (ℓ : ℤ) ∣ A 0 1) :
    (CohCarrier.conjUpperMat ℓ A h) 0 0 = A 0 0 ∧ (CohCarrier.conjUpperMat ℓ A h) 0 1 = A 0 1 / ℓ ∧
    (CohCarrier.conjUpperMat ℓ A h) 1 0 = A 1 0 * ℓ ∧ (CohCarrier.conjUpperMat ℓ A h) 1 1 = A 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [CohCarrier.conjUpperMat]

theorem up_bijective : Function.Bijective (up M H ℓ) := by
  have hℓ : (ℓ : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne ℓ
  constructor
  · intro h₁ h₂ h12
    have h := congrArg (fun g : ↥Γ' => (g : SL(2, ℤ))) h12
    simp only [coe_up] at h
    apply Subtype.ext; apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    have hd₁ := CohCarrier.dvd_of_mem_GammaHUpper M H ℓ h₁
    have hd₂ := CohCarrier.dvd_of_mem_GammaHUpper M H ℓ h₂
    have e00 := congrArg (fun g : SL(2, ℤ) => g 0 0) h
    have e01 := congrArg (fun g : SL(2, ℤ) => g 0 1) h
    have e10 := congrArg (fun g : SL(2, ℤ) => g 1 0) h
    have e11 := congrArg (fun g : SL(2, ℤ) => g 1 1) h
    simp only [(conjUpperMat_apply ℓ _ _).1, (conjUpperMat_apply ℓ _ _).2.1, (conjUpperMat_apply ℓ _ _).2.2.1,
      (conjUpperMat_apply ℓ _ _).2.2.2] at e00 e01 e10 e11
    fin_cases i <;> fin_cases j
    · exact e00
    · have := congrArg (· * (ℓ : ℤ)) e01
      simp only [Int.ediv_mul_cancel hd₁, Int.ediv_mul_cancel hd₂] at this
      exact this
    · exact mul_right_cancel₀ hℓ e10
    · exact e11
  · rintro ⟨E, hE⟩
    obtain ⟨hEH, hE0⟩ := Subgroup.mem_inf.mp hE
    have hc : ((M : ℤ) * ℓ) ∣ E 1 0 := by
      have := CongruenceSubgroup.Gamma0_mem.mp hE0
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at this
      exact_mod_cast this
    have hℓc : (ℓ : ℤ) ∣ E 1 0 := (Dvd.intro_left _ rfl).trans hc
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![E 0 0, E 0 1 * ℓ; E 1 0 / ℓ, E 1 1]
    have hdet : A.det = 1 := by
      rw [Matrix.det_fin_two_of]
      have h1 : E 0 0 * E 1 1 - E 0 1 * E 1 0 = 1 := by
        have := Matrix.det_fin_two (E : Matrix (Fin 2) (Fin 2) ℤ)
        rw [Matrix.SpecialLinearGroup.det_coe] at this
        linarith
      calc E 0 0 * E 1 1 - E 0 1 * ℓ * (E 1 0 / ℓ)
          = E 0 0 * E 1 1 - E 0 1 * (ℓ * (E 1 0 / ℓ)) := by ring
        _ = 1 := by rw [Int.mul_ediv_cancel' hℓc, h1]
    have hA0 : (⟨A, hdet⟩ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 M := by
      refine CongruenceSubgroup.Gamma0_mem.mpr ?_
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      show (M : ℤ) ∣ E 1 0 / ℓ
      obtain ⟨t, ht⟩ := hc
      rw [ht, show (M : ℤ) * ℓ * t = ℓ * (M * t) by ring, Int.mul_ediv_cancel_left _ hℓ]
      exact Dvd.intro t rfl
    have hAH : (⟨A, hdet⟩ : SL(2, ℤ)) ∈ Γ := by
      refine CohCarrier.mem_GammaH_iff.mpr ⟨hA0, ?_⟩

      obtain ⟨hE0', hEu⟩ := CohCarrier.mem_GammaH_iff.mp hEH
      have : CohCarrier.gamma0Units M ⟨⟨A, hdet⟩, hA0⟩ = CohCarrier.gamma0Units M ⟨E, hE0'⟩ := by
        apply Units.ext
        rw [CohCarrier.val_gamma0Units, CohCarrier.val_gamma0Units]
        rfl
      rw [this]; exact hEu
    have hAU : (⟨_, hAH⟩ : Γ) ∈ U := by
      rw [Subgroup.mem_subgroupOf, CohCarrier.mem_Gamma0Upper, ZMod.intCast_zmod_eq_zero_iff_dvd]
      show (ℓ : ℤ) ∣ E 0 1 * ℓ
      exact Dvd.intro_left _ rfl
    refine ⟨⟨_, hAU⟩, ?_⟩
    apply Subtype.ext
    apply Matrix.SpecialLinearGroup.ext
    intro i j
    simp only [coe_up]
    fin_cases i <;> fin_cases j
    · simp [CohCarrier.conjUpperMat, A]
    · simp [CohCarrier.conjUpperMat, A, Int.mul_ediv_cancel _ hℓ]
    · simp [CohCarrier.conjUpperMat, A, Int.ediv_mul_cancel hℓc]
    · simp [CohCarrier.conjUpperMat, A]

end Up

section Moebius

variable {M : ℕ} {H : Subgroup (ZMod M)ˣ} (ℓ : ℕ) [Fact ℓ.Prime]

theorem heckeDiag_smul_heckeMatrix_zero (u : ℍ) :
    ModularForm.heckeDiagMatrix ℓ • (ModularForm.heckeMatrix ℓ 0 • u) = u := by
  apply UpperHalfPlane.ext
  rw [ModularForm.coe_heckeDiagMatrix_smul (hℓ0 ℓ), ModularForm.coe_heckeMatrix_smul (hℓ0 ℓ)]
  have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0 ℓ
  field_simp
  push_cast
  ring

theorem heckeMatrix_zero_smul_heckeDiag (u : ℍ) :
    ModularForm.heckeMatrix ℓ 0 • (ModularForm.heckeDiagMatrix ℓ • u) = u := by
  apply UpperHalfPlane.ext
  rw [ModularForm.coe_heckeMatrix_smul (hℓ0 ℓ), ModularForm.coe_heckeDiagMatrix_smul (hℓ0 ℓ)]
  have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0 ℓ
  field_simp
  push_cast
  ring

theorem heckeDiag_smul_heckeMatrix (j : ℕ) (τ : ℍ) :
    ModularForm.heckeDiagMatrix ℓ • (ModularForm.heckeMatrix ℓ j • τ) =
      (ModularGroup.T ^ (j : ℤ)) • τ := by
  apply UpperHalfPlane.ext
  rw [ModularForm.coe_heckeDiagMatrix_smul (hℓ0 ℓ), ModularForm.coe_heckeMatrix_smul (hℓ0 ℓ),
    UpperHalfPlane.modular_T_zpow_smul, UpperHalfPlane.coe_vadd]
  have : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0 ℓ
  field_simp
  push_cast
  ring

omit [Fact ℓ.Prime] in

theorem coe_sl_smul (g : SL(2, ℤ)) (z : ℍ) :
    ((g • z : ℍ) : ℂ) =
      ((g 0 0 : ℤ) * (z : ℂ) + (g 0 1 : ℤ)) / ((g 1 0 : ℤ) * (z : ℂ) + (g 1 1 : ℤ)) := by
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp

omit [Fact ℓ.Prime] in
theorem sl_denom_ne_zero (g : SL(2, ℤ)) (z : ℍ) :
    ((g 1 0 : ℤ) : ℂ) * (z : ℂ) + ((g 1 1 : ℤ) : ℂ) ≠ 0 := by
  have := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) z
  rw [UpperHalfPlane.denom] at this
  simpa using this

theorem conjUpperMat_smul (h : SL(2, ℤ)) (hdvd : (ℓ : ℤ) ∣ h 0 1) (v : ℍ) :
    (CohCarrier.conjUpperMat ℓ h hdvd) • v =
      ModularForm.heckeMatrix ℓ 0 • (h • (ModularForm.heckeDiagMatrix ℓ • v)) := by
  apply UpperHalfPlane.ext
  rw [ModularForm.coe_heckeMatrix_smul (hℓ0 ℓ), coe_sl_smul, coe_sl_smul,
    ModularForm.coe_heckeDiagMatrix_smul (hℓ0 ℓ)]
  simp only [(conjUpperMat_apply ℓ h hdvd).1, (conjUpperMat_apply ℓ h hdvd).2.1, (conjUpperMat_apply ℓ h hdvd).2.2.1,
    (conjUpperMat_apply ℓ h hdvd).2.2.2]
  obtain ⟨b', hb'⟩ := hdvd
  rw [hb', Int.mul_ediv_cancel_left _ (by exact_mod_cast hℓ0 ℓ : (ℓ : ℤ) ≠ 0)]
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0 ℓ
  have hden : ((h 1 0 : ℤ) : ℂ) * ((ℓ : ℂ) * (v : ℂ)) + ((h 1 1 : ℤ) : ℂ) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero (h : GL (Fin 2) ℝ) (ModularForm.heckeDiagMatrix ℓ • v)
    rw [UpperHalfPlane.denom, ModularForm.coe_heckeDiagMatrix_smul (hℓ0 ℓ)] at this
    simpa using this
  push_cast
  field_simp
  ring

theorem heckeDiag_smul_gPrime_smul [NeZero M] (hN : ¬ ℓ ∣ M) (τ : ℍ) :
    ModularForm.heckeDiagMatrix ℓ •
        (((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ)) •
          (ModularForm.heckeDiagMatrix ℓ • τ)) =
      ((gInf M H ℓ : CohCarrier.GammaH M H) : SL(2, ℤ)) • τ := by
  apply UpperHalfPlane.ext
  have hden1 := sl_denom_ne_zero ((gPrime M ℓ : CongruenceSubgroup.Gamma0 M) : SL(2, ℤ))
    (ModularForm.heckeDiagMatrix ℓ • τ)
  have hden2 := sl_denom_ne_zero ((gInf M H ℓ : CohCarrier.GammaH M H) : SL(2, ℤ)) τ
  rw [ModularForm.coe_heckeDiagMatrix_smul (hℓ0 ℓ)] at hden1
  rw [ModularForm.coe_heckeDiagMatrix_smul (hℓ0 ℓ), coe_sl_smul, coe_sl_smul,
    ModularForm.coe_heckeDiagMatrix_smul (hℓ0 ℓ)]
  rw [(gPrime_apply M ℓ hN).2.2.1, (gPrime_apply M ℓ hN).2.2.2] at hden1
  rw [(gInf_apply M H ℓ hN).2.2.1, (gInf_apply M H ℓ hN).2.2.2] at hden2
  simp only [(gPrime_apply M ℓ hN).1, (gPrime_apply M ℓ hN).2.1, (gPrime_apply M ℓ hN).2.2.1,
    (gPrime_apply M ℓ hN).2.2.2, (gInf_apply M H ℓ hN).1, (gInf_apply M H ℓ hN).2.1,
    (gInf_apply M H ℓ hN).2.2.1, (gInf_apply M H ℓ hN).2.2.2] at hden1 hden2 ⊢
  have hℓ : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ0 ℓ
  push_cast at hden1 hden2 ⊢
  have hden1' : (M : ℂ) * (τ : ℂ) + 1 ≠ 0 := by
    intro h0; apply hden1; linear_combination (ℓ : ℂ) * h0
  field_simp

end Moebius

section RamCount

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} (ℓ : ℕ) [Fact ℓ.Prime]

local notation "Γ" => CohCarrier.GammaH M H
local notation "U" => CohCarrier.GammaHUpper M H ℓ
local notation "Γ'" => (CohCarrier.GammaH M H ⊓ CongruenceSubgroup.Gamma0 (M * ℓ))

omit [NeZero M] [Fact ℓ.Prime] in

theorem upper_smul (h : U) (v : ℍ) : h • v = ((h : Γ) : SL(2, ℤ)) • v := rfl

omit [NeZero M] [Fact ℓ.Prime] in
theorem top_smul (g : ↥Γ') (v : ℍ) : g • v = (g : SL(2, ℤ)) • v := rfl

omit [NeZero M] in

theorem card_stabilizer_up (w : ℍ) :
    Nat.card (MulAction.stabilizer (↥Γ') w) =
      Nat.card (MulAction.stabilizer U (ModularForm.heckeDiagMatrix ℓ • w)) := by
  haveI : NeZero ℓ := ⟨hℓ0 ℓ⟩
  symm
  refine Nat.card_congr (Equiv.subtypeEquiv (Equiv.ofBijective (up M H ℓ) (up_bijective M H ℓ)) ?_)
  intro h
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, Equiv.ofBijective_apply,
    upper_smul, top_smul, coe_up, conjUpperMat_smul]
  conv_rhs => rw [← heckeMatrix_zero_smul_heckeDiag ℓ w]
  rw [smul_left_cancel_iff, heckeDiag_smul_heckeMatrix_zero]

end RamCount


end HeckePointCosets

end ModularCurve
