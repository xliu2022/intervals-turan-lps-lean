/-
Copyright 2026 Anthropic, PBC. See the accompanying upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected actual modular actions from TianyiPeng/fermats-last-theorem at
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a, connected to the shared
level-N Fricke ring and its canonical fraction field. Complete provenance:
external-audit/adapter-v0.14/leveln-function-action/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LevelNFunctionField
public import IntervalsTuran.OriginalProof.Section2.FrickeModularity
public import Mathlib.FieldTheory.Galois.Basic

/-!
# Actual modular actions on the Fricke function field

The inverse precomposition action of SL2(Z) restricts to the actual Fricke
function ring. Its kernel contains Gamma N, so the faithful quotient is finite.
The quotient acts compatibly and faithfully on the canonical fraction field.
No equality between the action kernel and ±Gamma N is used or claimed.
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane hiding I
open scoped MatrixGroups Manifold ModularForm
open scoped IntervalsTuran.OriginalProof.Section2.LevelNFunctionField

noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LevelNFunctionAction

open AnalyticJBasic LevelNFunctionRing LevelNFunctionField FrickeIndexAction

scoped instance slFnAction : MulSemiringAction SL(2, ℤ) (ℍ → ℂ) where
  smul γ f := fun τ ↦ f (γ⁻¹ • τ)
  one_smul f := by funext τ; show f ((1 : SL(2, ℤ))⁻¹ • τ) = f τ; rw [inv_one, one_smul]
  mul_smul γ δ f := by
    funext τ
    show f ((γ * δ)⁻¹ • τ) = f (δ⁻¹ • (γ⁻¹ • τ))
    rw [mul_inv_rev, mul_smul]
  smul_zero γ := rfl
  smul_add γ f g := rfl
  smul_one γ := rfl
  smul_mul γ f g := rfl

lemma sl_smul_apply (γ : SL(2, ℤ)) (f : ℍ → ℂ) (τ : ℍ) : (γ • f) τ = (f : ℍ → ℂ) (γ⁻¹ • τ) := rfl

lemma sl_smul_def (γ : SL(2, ℤ)) (f : ℍ → ℂ) : γ • f = fun τ ↦ f (γ⁻¹ • τ) := rfl

scoped instance slFn_smulCommClass : SMulCommClass SL(2, ℤ) ℂ (ℍ → ℂ) where
  smul_comm _ _ _ := rfl

lemma sl_smul_eq_self_iff (f : ℍ → ℂ) :
    (∀ γ : SL(2, ℤ), γ • f = f) ↔ ∀ (γ : SL(2, ℤ)) (τ : ℍ), f (γ • τ) = f τ := by
  constructor
  · intro h γ τ
    have := congrFun (h γ⁻¹) τ
    rwa [sl_smul_apply, inv_inv] at this
  · intro h γ
    funext τ
    rw [sl_smul_apply, h]

lemma smul_j (γ : SL(2, ℤ)) : γ • j = j := by
  funext τ; rw [sl_smul_apply, HolomorphicModularFunctions.j_smul_eq]

lemma smul_fricke {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) (a : Fin 2 → ZMod N) :
    γ • fricke N a = fricke N (vecMulSL N a γ⁻¹) := by
  funext τ; rw [sl_smul_apply, FrickeModularity.fricke_slash]

lemma smul_mem_generators {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) {f : ℍ → ℂ} (hf : f ∈ generators N) :
    γ • f ∈ generators N := by
  rcases hf with rfl | ⟨i, hi, rfl⟩
  · rw [smul_j]; exact Set.mem_insert _ _
  · rw [smul_fricke]
    exact Set.mem_insert_of_mem _ ⟨_, vecMulSL_ne_zero hi γ⁻¹, rfl⟩

theorem smul_mem_levelRing {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) {f : ℍ → ℂ}
    (hf : f ∈ ring N) : γ • f ∈ ring N := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (smul_mem_generators γ hx)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
                    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | add x y _ _ hx hy => rw [smul_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [smul_mul']; exact Subalgebra.mul_mem _ hx hy

scoped instance levelRingAction (N : ℕ) [NeZero N] : MulSemiringAction SL(2, ℤ) ↥(ring N) where
  smul γ f := ⟨γ • f.1, smul_mem_levelRing γ f.2⟩
  one_smul f := Subtype.ext (one_smul _ f.1)
  mul_smul γ δ f := Subtype.ext (mul_smul γ δ f.1)
  smul_zero γ := Subtype.ext (smul_zero γ)
  smul_add γ f g := Subtype.ext (smul_add γ f.1 g.1)
  smul_one γ := Subtype.ext (smul_one γ)
  smul_mul γ f g := Subtype.ext (smul_mul' γ f.1 g.1)

@[scoped simp] lemma levelRing_coe_smul {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) (f : ↥(ring N)) :
    ((γ • f : ↥(ring N)) : ℍ → ℂ) = γ • (f : ℍ → ℂ) := rfl

scoped instance levelRing_smulCommClass (N : ℕ) [NeZero N] :
    SMulCommClass SL(2, ℤ) ℂ ↥(ring N) where
  smul_comm _ _ _ := rfl

def levelFixer (N : ℕ) [NeZero N] : Subgroup SL(2, ℤ) :=
  (MulSemiringAction.toAlgAut SL(2, ℤ) ℂ ↥(ring N)).ker

scoped instance levelFixerNormal (N : ℕ) [NeZero N] : (levelFixer N).Normal := MonoidHom.normal_ker _

lemma mem_levelFixer_iff {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) :
    γ ∈ levelFixer N ↔ ∀ f : ↥(ring N), γ • f = f := by
  rw [levelFixer, MonoidHom.mem_ker, AlgEquiv.ext_iff]
  rfl

lemma mem_levelFixer_iff_fricke {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) :
    γ ∈ levelFixer N ↔ ∀ (i : FrickeIdx N) (τ : ℍ), fricke N i.1 (γ • τ) = fricke N i.1 τ := by
  rw [mem_levelFixer_iff]
  constructor
  · intro h i τ
    have e := congrArg Subtype.val (h (γ⁻¹ • ⟨fricke N i.1, fricke_mem N i.2⟩))
    rw [← mul_smul, mul_inv_cancel, one_smul, levelRing_coe_smul] at e
    have := congrFun e τ
    rw [sl_smul_apply, inv_inv] at this
    exact this.symm
  · intro h f
    obtain ⟨f, hf⟩ := f
    apply Subtype.ext
    show γ • f = f
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with rfl | ⟨v, hv, rfl⟩
      · exact smul_j γ
      · funext τ
        rw [sl_smul_apply]
        have := h ⟨v, hv⟩ (γ⁻¹ • τ)
        rw [← mul_smul, mul_inv_cancel, one_smul] at this
        exact this.symm
    | algebraMap c => rfl
    | add x y _ _ hx hy => rw [smul_add, hx, hy]
    | mul x y _ _ hx hy => rw [smul_mul', hx, hy]

lemma Gamma_le_levelFixer (N : ℕ) [NeZero N] : CongruenceSubgroup.Gamma N ≤ levelFixer N :=
  fun _ hγ ↦ (mem_levelFixer_iff_fricke _).mpr fun i τ ↦ FrickeModularity.fricke_invariant_Gamma i.1 hγ τ

scoped instance levelFixerFiniteIndex (N : ℕ) [NeZero N] : (levelFixer N).FiniteIndex :=
  Subgroup.finiteIndex_of_le (Gamma_le_levelFixer N)

abbrev LevelGrp (N : ℕ) [NeZero N] : Type := SL(2, ℤ) ⧸ levelFixer N

noncomputable scoped instance levelGrpFintype (N : ℕ) [NeZero N] : Fintype (LevelGrp N) := Fintype.ofFinite _

lemma card_LevelGrp (N : ℕ) [NeZero N] : Fintype.card (LevelGrp N) = (levelFixer N).index := by
  rw [Fintype.card_eq_nat_card]; rfl

noncomputable scoped instance levelGrpRingAction (N : ℕ) [NeZero N] :
    MulSemiringAction (LevelGrp N) ↥(ring N) :=
  MulSemiringAction.compHom _
    (QuotientGroup.kerLift (MulSemiringAction.toAlgAut SL(2, ℤ) ℂ ↥(ring N)))

@[scoped simp] lemma levelGrp_mk_smul {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) (f : ↥(ring N)) :
    (QuotientGroup.mk γ : LevelGrp N) • f = γ • f := rfl

scoped instance levelGrp_smulCommClass (N : ℕ) [NeZero N] :
    SMulCommClass (LevelGrp N) ℂ ↥(ring N) where
  smul_comm q c f := by
    induction q using QuotientGroup.induction_on with
    | H γ => simp only [levelGrp_mk_smul]; exact smul_comm γ c f

scoped instance levelGrp_faithful (N : ℕ) [NeZero N] : FaithfulSMul (LevelGrp N) ↥(ring N) where
  eq_of_smul_eq_smul {q₁ q₂} h := by
    apply QuotientGroup.kerLift_injective (MulSemiringAction.toAlgAut SL(2, ℤ) ℂ ↥(ring N))
    exact AlgEquiv.ext fun f ↦ h f

noncomputable scoped instance levelGrpFieldAction (N : ℕ) [NeZero N] :
    MulSemiringAction (LevelGrp N) (FunctionField N) :=
  IsFractionRing.mulSemiringAction (LevelGrp N) ↥(ring N) (FunctionField N)

scoped instance levelGrp_smulDistribClass (N : ℕ) [NeZero N] :
    SMulDistribClass (LevelGrp N) ↥(ring N) (FunctionField N) :=
  IsFractionRing.smulDistribClass (LevelGrp N) ↥(ring N) (FunctionField N)

lemma levelGrp_smul_algebraMap {N : ℕ} [NeZero N] (g : LevelGrp N) (a : ↥(ring N)) :
    g • algebraMap ↥(ring N) (FunctionField N) a = algebraMap ↥(ring N) (FunctionField N) (g • a) :=
  (algebraMap.coe_smul' g a (FunctionField N)).symm

scoped instance levelGrpField_faithful (N : ℕ) [NeZero N] : FaithfulSMul (LevelGrp N) (FunctionField N) :=
  IsFractionRing.faithfulSMul (LevelGrp N) ↥(ring N) (FunctionField N)

scoped instance levelGrpField_smulCommClass (N : ℕ) [NeZero N] :
    SMulCommClass (LevelGrp N) ℂ (FunctionField N) :=
  IsFractionRing.smulCommClass (LevelGrp N) ℂ ↥(ring N) ℂ (FunctionField N)

theorem finrank_levelField_fixed (N : ℕ) [NeZero N] :
    Module.finrank (FixedPoints.subfield (LevelGrp N) (FunctionField N)) (FunctionField N) =
      (levelFixer N).index := by
  rw [FixedPoints.finrank_eq_card, card_LevelGrp]

theorem Gpm_le_levelFixer (N : ℕ) [NeZero N] :
    PrincipalCuspWidth.Gpm N ≤ levelFixer N := by
  intro γ hγ
  obtain ⟨δ, hδ, rfl | rfl⟩ := PrincipalCuspWidth.exists_of_mem_Gpm N hγ
  · exact Gamma_le_levelFixer N hδ
  · apply (mem_levelFixer_iff_fricke _).mpr
    intro i τ
    rw [ModularGroup.SL_neg_smul]
    exact FrickeModularity.fricke_invariant_Gamma i.1 hδ τ

theorem levelRing_smul_apply (N : ℕ) [NeZero N] (γ : SL(2, ℤ))
    (f : ring N) (τ : ℍ) : ((γ • f : ring N) : ℍ → ℂ) τ = (f : ℍ → ℂ) (γ⁻¹ • τ) := rfl

def ringActionHom (N : ℕ) [NeZero N] : SL(2, ℤ) →* (ring N ≃ₐ[ℂ] ring N) :=
  MulSemiringAction.toAlgAut SL(2, ℤ) ℂ (ring N)

def fieldActionHom (N : ℕ) [NeZero N] : SL(2, ℤ) →*
    (FunctionField N ≃ₐ[ℂ] FunctionField N) :=
  (IsFractionRing.fieldEquivOfAlgEquivHom ℂ (FunctionField N)).comp (ringActionHom N)

theorem fieldActionHom_algebraMap (N : ℕ) [NeZero N] (γ : SL(2, ℤ)) (f : ring N) :
    fieldActionHom N γ (algebraMap (ring N) (FunctionField N) f) =
      algebraMap (ring N) (FunctionField N) (γ • f) :=
  IsFractionRing.fieldEquivOfAlgEquiv_algebraMap ℂ (FunctionField N) (FunctionField N)
    (ringActionHom N γ) f

theorem ker_fieldActionHom (N : ℕ) [NeZero N] :
    (fieldActionHom N).ker = levelFixer N := by
  exact MonoidHom.ker_comp_of_injective (ringActionHom N)
    (IsFractionRing.fieldEquivOfAlgEquivHom ℂ (FunctionField N))
    (IsFractionRing.fieldEquivOfAlgEquivHom_injective ℂ (ring N) ℂ (FunctionField N))

theorem fieldActionHom_eq_quotient_smul (N : ℕ) [NeZero N] (γ : SL(2, ℤ))
    (x : FunctionField N) :
    fieldActionHom N γ x = (QuotientGroup.mk γ : LevelGrp N) • x := by
  obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective (A := ring N) x
  rw [map_div₀, fieldActionHom_algebraMap, fieldActionHom_algebraMap,
    smul_div₀', levelGrp_smul_algebraMap, levelGrp_smul_algebraMap]
  rfl

end IntervalsTuran.OriginalProof.Section2.LevelNFunctionAction
