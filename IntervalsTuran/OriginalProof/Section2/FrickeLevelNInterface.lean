/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FunctionFieldCuspOrder
public import IntervalsTuran.OriginalProof.Section2.LevelNExactDegree

/-! # Original LevelN names for the same actual Fricke ring -/
@[expose] public section
noncomputable section
open IntervalsTuran.OriginalProof.Section2
namespace ModularCurve.LevelN
abbrev wp := LevelNFunctionRing.wp
abbrev fricke := LevelNFunctionRing.fricke
abbrev jAnalytic := AnalyticJBasic.j
abbrev generators := LevelNFunctionRing.generators
abbrev ring := LevelNFunctionRing.ring
abbrev jGen := LevelNFunctionRing.jGen
theorem jAnalytic_mem (N : ℕ) : jAnalytic ∈ ring N := LevelNFunctionRing.j_mem N
theorem fricke_mem (N : ℕ) {v : Fin 2 → ZMod N} (hv : v ≠ 0) : fricke N v ∈ ring N :=
  LevelNFunctionRing.fricke_mem N hv
theorem coe_jGen (N : ℕ) : ((jGen N : ring N) : UpperHalfPlane → ℂ) = jAnalytic := rfl
end ModularCurve.LevelN
