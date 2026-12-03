/-
Copyright 2026 Anthropic, PBC. See the accompanying upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected invariant-ring and invariant-fraction arguments from
TianyiPeng/fermats-last-theorem, commit
9e5f05a13048588eeef806e16f4cb2161801bc8a, assembled with the actual Fricke
function field and genuine analytic suppliers. Complete provenance:
external-audit/adapter-v0.14/leveln-fixed-field/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LevelNFunctionAction
public import IntervalsTuran.OriginalProof.Section2.FixedFraction

/-!
# The actual Fricke field is finite Galois over C(j)

The actual finite modular action has invariant ring C[j] and invariant field
C(j). Artin's fixed-field theorem gives a finite Galois extension and degree
equal to the index of its actual action kernel. Identifying that kernel with
±Gamma N, and hence the exact modular-curve degree, remains a separate task.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm IntermediateField
open scoped IntervalsTuran.OriginalProof.Section2.LevelNFunctionField
open scoped IntervalsTuran.OriginalProof.Section2.LevelNFunctionAction

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LevelNFixedField

open AnalyticJBasic LevelNFunctionRing LevelNFunctionField LevelNFunctionAction

lemma poleBounded_fricke {N : ℕ} [NeZero N] {a : Fin 2 → ZMod N} (ha : a ≠ 0) :
    HolomorphicModularFunctions.PoleBounded (fricke N a) := by
  refine ⟨FrickeHolomorphy.mdifferentiable_fricke ha, 1, ?_⟩
  simpa only [pow_one] using FrickeHolomorphy.isBoundedAtImInfty_fricke_mul_discriminant ha

lemma generators_poleBounded (N : ℕ) [NeZero N] :
    ∀ f ∈ generators N, HolomorphicModularFunctions.PoleBounded f := by
  rintro f (rfl | ⟨a, ha, rfl⟩)
  · exact HolomorphicModularFunctions.poleBounded_j
  · exact poleBounded_fricke ha

lemma ring_poleBounded (N : ℕ) [NeZero N] (a : ring N) :
    HolomorphicModularFunctions.PoleBounded (a : ℍ → ℂ) :=
  HolomorphicModularFunctions.poleBounded_of_mem_adjoin (generators_poleBounded N) a.2

theorem levelRing_fixed_eq_aeval_j {N : ℕ} [NeZero N] (a : ↥(ring N))
    (ha : ∀ γ : SL(2, ℤ), γ • a = a) : ∃ P : Polynomial ℂ, a = Polynomial.aeval (jGen N) P := by
  have ha' : ∀ γ : SL(2, ℤ), γ • (a : ℍ → ℂ) = a := fun γ ↦ congrArg Subtype.val (ha γ)
  have hinv : ∀ γ : SL(2, ℤ), (a : ℍ → ℂ) ∣[(0 : ℤ)] γ = a := by
    intro γ
    funext τ
    rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    exact (sl_smul_eq_self_iff _).mp ha' γ τ
  obtain ⟨P, hP⟩ := HolomorphicModularFunctions.eq_polynomial_j_of_invariant_of_mem_adjoin (generators_poleBounded N) a.2 hinv
  refine ⟨P, Subtype.ext ?_⟩
  funext τ
  rw [coe_aeval_jGen]
  exact congrFun hP τ

theorem levelRing_fixed_eq_aeval_j' {N : ℕ} [NeZero N] (a : ↥(ring N))
    (ha : ∀ g : LevelGrp N, g • a = a) : ∃ P : Polynomial ℂ, a = Polynomial.aeval (jGen N) P :=
  levelRing_fixed_eq_aeval_j a fun γ ↦ ha (QuotientGroup.mk γ)

lemma smul_jField {N : ℕ} [NeZero N] (g : LevelGrp N) : g • jField N = jField N := by
  rw [jField, levelGrp_smul_algebraMap]
  congr 1
  induction g using QuotientGroup.induction_on with
  | H γ => exact Subtype.ext (smul_j γ)

theorem fixedPoints_functionField_eq_adjoin_j (N : ℕ) [NeZero N] :
    (MulAction.fixedPoints (LevelGrp N) (FunctionField N) : Set (FunctionField N)) =
      (IntermediateField.adjoin ℂ {jField N} : Set (FunctionField N)) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [MulAction.mem_fixedPoints] at hx
    obtain ⟨a, b, ha, hb, hb0, hab⟩ :=
      FixedFraction.exists_fixed_div_of_fixed (A := ↥(ring N)) (K := FunctionField N) (G := LevelGrp N)
        levelGrp_smul_algebraMap x hx
    obtain ⟨P, rfl⟩ := levelRing_fixed_eq_aeval_j' a ha
    obtain ⟨Q, rfl⟩ := levelRing_fixed_eq_aeval_j' b hb
    rw [SetLike.mem_coe, IntermediateField.mem_adjoin_simple_iff]
    refine ⟨P, Q, ?_⟩
    rw [jField, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply,
      eq_div_iff hb0, hab]
  · change (IntermediateField.adjoin ℂ {jField N} : Set (FunctionField N)) ⊆
      (FixedPoints.intermediateField (F := ℂ) (LevelGrp N) : IntermediateField ℂ (FunctionField N))
    exact SetLike.coe_subset_coe.mpr (IntermediateField.adjoin_simple_le_iff.mpr fun g ↦ smul_jField g)

def fixedIF (N : ℕ) [NeZero N] : IntermediateField ℂ (FunctionField N) :=
  FixedPoints.intermediateField (F := ℂ) (LevelGrp N)

theorem fixedIF_eq_adjoin (N : ℕ) [NeZero N] :
    fixedIF N = IntermediateField.adjoin ℂ {jField N} :=
  SetLike.coe_injective (fixedPoints_functionField_eq_adjoin_j N)

theorem fixedSubfield_eq_adjoin (N : ℕ) [NeZero N] :
    FixedPoints.subfield (LevelGrp N) (FunctionField N) =
      (IntermediateField.adjoin ℂ {jField N}).toSubfield :=
  congrArg IntermediateField.toSubfield (fixedIF_eq_adjoin N)

scoped instance functionFieldFiniteDimensional (N : ℕ) [NeZero N] :
    FiniteDimensional (IntermediateField.adjoin ℂ {jField N}) (FunctionField N) := by
  change FiniteDimensional (IntermediateField.adjoin ℂ {jField N}).toSubfield (FunctionField N)
  rw [← fixedSubfield_eq_adjoin N]
  infer_instance

scoped instance functionFieldIsGalois (N : ℕ) [NeZero N] :
    IsGalois (IntermediateField.adjoin ℂ {jField N}) (FunctionField N) := by
  change IsGalois (IntermediateField.adjoin ℂ {jField N}).toSubfield (FunctionField N)
  rw [← fixedSubfield_eq_adjoin N]
  infer_instance

theorem finrank_adjoin_jField (N : ℕ) [NeZero N] :
    Module.finrank (IntermediateField.adjoin ℂ {jField N}) (FunctionField N) =
      (levelFixer N).index := by
  change Module.finrank (IntermediateField.adjoin ℂ {jField N}).toSubfield (FunctionField N) = _
  rw [← fixedSubfield_eq_adjoin N]
  exact finrank_levelField_fixed N

theorem fieldActionHom_jField (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) :
    fieldActionHom N γ (jField N) = jField N := by
  change fieldActionHom N γ (algebraMap (ring N) (FunctionField N) (jGen N)) = _
  rw [fieldActionHom_algebraMap]
  congr 1
  exact Subtype.ext (smul_j γ)

theorem mem_adjoin_jField_iff (N : ℕ) [NeZero N] (x : FunctionField N) :
    x ∈ IntermediateField.adjoin ℂ {jField N} ↔
      ∀ γ : SL(2, ℤ), fieldActionHom N γ x = x := by
  change x ∈ (IntermediateField.adjoin ℂ {jField N} : Set (FunctionField N)) ↔ _
  rw [← fixedPoints_functionField_eq_adjoin_j N, MulAction.mem_fixedPoints]
  constructor
  · intro hx γ
    rw [fieldActionHom_eq_quotient_smul]
    exact hx (QuotientGroup.mk γ)
  · intro hx g
    induction g using QuotientGroup.induction_on with
    | H γ => simpa only [fieldActionHom_eq_quotient_smul] using hx γ

theorem finrank_adjoin_jField_dvd_Gpm_index (N : ℕ) [NeZero N] :
    Module.finrank (IntermediateField.adjoin ℂ {jField N}) (FunctionField N) ∣
      (PrincipalCuspWidth.Gpm N).index := by
  rw [finrank_adjoin_jField]
  exact Subgroup.index_dvd_of_le (Gpm_le_levelFixer N)

theorem finrank_adjoin_jField_le_Gpm_index (N : ℕ) [NeZero N] :
    Module.finrank (IntermediateField.adjoin ℂ {jField N}) (FunctionField N) ≤
      (PrincipalCuspWidth.Gpm N).index := by
  rw [finrank_adjoin_jField]
  have := PrincipalCuspWidth.Gpm_finiteIndex N
  exact Subgroup.index_antitone (Gpm_le_levelFixer N)

end IntervalsTuran.OriginalProof.Section2.LevelNFixedField
