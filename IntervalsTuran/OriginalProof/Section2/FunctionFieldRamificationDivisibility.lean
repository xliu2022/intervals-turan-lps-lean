/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldStabilizer
public import IntervalsTuran.OriginalProof.Section2.LevelNEllipticActionOrders

/-! # Ramification divisibility at the actual elliptic points and cusp

The original S, ST and T fix the already-constructed places. Their proved
orders in the actual Galois group therefore divide the actual ramification
indices, using the established stabilizer-cardinality formula.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.FunctionFieldRamificationDivisibility

open AlgebraicCurve LevelNFunctionField FunctionFieldPlaces FunctionFieldRamification
open FunctionFieldStabilizer
open scoped MatrixGroups LevelNFunctionField LevelNFunctionAction LevelNFixedField
open scoped FunctionFieldRamification FunctionFieldStabilizer

variable (N : ℕ) [NeZero N]

theorem three_dvd_ramificationIndex_rho (hN : 2 ≤ N) :
    3 ∣ (pointPlace N AnalyticJBasic.rho).ramificationIndex (F := BaseField N) := by
  have hmem := galoisActionHom_mem_stabilizer N (pointPlace N AnalyticJBasic.rho)
    (ModularGroup.S * ModularGroup.T)
    (pointPlace_fixed N AnalyticJBasic.rho _ AnalyticJBasic.ST_smul_rho)
  have h := orderOf_dvd_ramificationIndex N _ _ hmem
  rwa [LevelNEllipticActionOrders.orderOf_galoisActionHom_ST N hN] at h

theorem two_dvd_ramificationIndex_I (hN : 2 ≤ N) :
    2 ∣ (pointPlace N UpperHalfPlane.I).ramificationIndex (F := BaseField N) := by
  have hmem := galoisActionHom_mem_stabilizer N (pointPlace N UpperHalfPlane.I)
    ModularGroup.S (pointPlace_fixed N UpperHalfPlane.I _ AnalyticJBasic.S_smul_I)
  have h := orderOf_dvd_ramificationIndex N _ _ hmem
  rwa [LevelNEllipticActionOrders.orderOf_galoisActionHom_S N hN] at h

theorem level_dvd_ramificationIndex_infty :
    N ∣ (cuspPlace N 1).ramificationIndex (F := BaseField N) := by
  have hmem := galoisActionHom_mem_stabilizer N (cuspPlace N 1)
    ModularGroup.T (cuspPlace_T_fixed N)
  have h := orderOf_dvd_ramificationIndex N _ _ hmem
  rwa [LevelNExactDegree.orderOf_galoisActionHom_T N] at h

end IntervalsTuran.OriginalProof.Section2.FunctionFieldRamificationDivisibility
