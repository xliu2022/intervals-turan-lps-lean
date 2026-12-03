/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
-/
module
public import IntervalsTuran.OriginalProof.Section2.GammaZeroGoodReductionGenus
public import IntervalsTuran.OriginalProof.Section2.QExpansionConstantReduction
public import IntervalsTuran.OriginalProof.Section2.ConstantReductionPrimeToCharacteristic

/-! # Prime-to-characteristic torsion specialization for the original Gamma-zero field

For levels divisible by four and residual primes at least five avoiding the
level, the actual coefficient reduction is injective on prime-to-characteristic
Picard torsion. The parameter-degree and genus equalities are proved for these
fields. The result applies to every choice of the original reduction inputs.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
set_option linter.style.haveILetI false

open IntervalsTuran.OriginalProof.Section2
open IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
open IntervalsTuran.OriginalProof.Section2.QExpDeuring
open scoped IntermediateField

namespace ModularCurve.GammaZeroGoodReduction

local notation "Qb" => AlgebraicClosure ℚ
variable (A : ValuationSubring Qb) (M : ℕ) [NeZero M]
local notation "Γ" => CongruenceSubgroup.Gamma0 M
local notation "kk" => IsLocalRing.ResidueField A
local notation "FF" => laurentBaseChange Qb (qExpFunctionFieldC ℚ Γ)
local notation "Fb" => qExpFunctionFieldC kk Γ

local instance originalTorsionAlgebra : Algebra Qb FF :=
  (laurentBaseChange Qb (qExpFunctionFieldC ℚ Γ)).toSubalgebra.algebra

theorem eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero
    (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M)
    (h : ReductionInputsQExpModL A Γ)
    (m : ℕ) (hm : (m : kk) ≠ 0)
    (z : Pic0 Qb FF) (hmz : m • z = 0)
    (hz : reductionQExpModL A Γ h z = 0) : z = 0 := by
  letI : IsAlgClosed kk := ValuationSubring.isAlgClosed_residueField A
  letI : Algebra Qb FF := (laurentBaseChange Qb (qExpFunctionFieldC ℚ Γ)).toSubalgebra.algebra
  letI : Algebra kk Fb := (qExpFunctionFieldC kk Γ).toSubalgebra.algebra
  letI : FiniteDimensional Qb⟮(jF Γ : FF)⟯ FF :=
    finite_adjoin_jF Qb Γ (GammaZeroReductionDegree.translation_mem M)
  obtain ⟨hfd, -⟩ := finiteDimensional_and_finrank_le A Γ
  letI : FiniteDimensional kk⟮(jbar Γ kk : Fb)⟯ Fb := hfd
  have hF : ∃ x : FF, Transcendental Qb x ∧ FiniteDimensional Qb⟮x⟯ FF :=
    ⟨jF Γ, transcendental_jF Γ, inferInstance⟩
  letI : IsCurveOver Qb FF := isCurveOver_of_perfectField_of_exists_transcendental hF
  letI : IsCurveOver kk Fb := isCurveOver_of_perfectField_of_exists_transcendental
    ⟨jbar Γ kk, transcendental_jbar Γ kk, hfd⟩
  obtain ⟨hc, hr, -⟩ := GammaZeroReductionDegree.degree_eq Qb A M p hpM
  have hfin : Module.finrank Qb⟮(jF Γ : FF)⟯ FF =
      Module.finrank kk⟮(jbar Γ kk : Fb)⟯ Fb := hc.trans hr.symm
  have hpos : 0 < Module.finrank kk⟮(jbar Γ kk : Fb)⟯ Fb := Module.finrank_pos
  have hgood := genusFF_eq A M p hp hpM h4M
  let hmem := resHom_mem A Γ hfin.le
  let R := constantReduction A Γ hmem hfin hpos hgood
  have hreg : ∃ x : R.integers, Transcendental kk (R.residue x) ∧
      0 < Module.finrank kk⟮R.residue x⟯ Fb ∧
      Module.finrank Qb⟮(x : FF)⟯ FF = Module.finrank kk⟮R.residue x⟯ Fb := by
    refine ⟨⟨jF Γ, jF_mem_gaussRing A Γ⟩, ?_⟩
    have hj : R.residue ⟨jF Γ, jF_mem_gaussRing A Γ⟩ = jbar Γ kk := resF_jF A Γ hmem
    rw [hj]
    exact ⟨transcendental_jbar Γ kk, hpos, hfin⟩
  have hm0 : m ≠ 0 := by intro h0; exact hm (h0 ▸ Nat.cast_zero)
  have hzR : R.pic0Map z = 0 := by
    rw [constantReduction_pic0Map_eq_of_torsion A Γ hmem hfin hpos hgood h z m hm0 hmz]
    exact hz
  exact ConstantReduction.eq_zero_of_nsmul_eq_zero_of_pic0Map_eq_zero_of_regular_parameter
    A FF hF Fb R hgood hreg m hm z hmz hzR

theorem reduction_injOn_torsion
    (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M)
    (h : ReductionInputsQExpModL A Γ) (m : ℕ) (hm : (m : kk) ≠ 0) :
    Set.InjOn (reductionQExpModL A Γ h) {z : Pic0 Qb FF | m • z = 0} := by
  intro x hx y hy hxy
  apply sub_eq_zero.mp
  exact eq_zero_of_nsmul_eq_zero_of_reduction_eq_zero A M p hp hpM h4M h m hm (x - y)
    (by rw [nsmul_sub, hx, hy, sub_self]) (by rw [map_sub, hxy, sub_self])

theorem canonical_reduction_injOn_torsion
    (p : ℕ) [Fact p.Prime] [CharP kk p]
    (hp : 5 ≤ p) (hpM : ¬ p ∣ M) (h4M : 4 ∣ M)
    (m : ℕ) (hm : (m : kk) ≠ 0) :
    Set.InjOn (reductionQExpModL A Γ (reductionInputs A M p hp hpM h4M))
      {z : Pic0 Qb FF | m • z = 0} :=
  reduction_injOn_torsion A M p hp hpM h4M (reductionInputs A M p hp hpM h4M) m hm

end ModularCurve.GammaZeroGoodReduction
