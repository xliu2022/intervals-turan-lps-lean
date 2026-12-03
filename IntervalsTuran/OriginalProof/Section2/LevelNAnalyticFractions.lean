/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The stable-family extension argument is adapted from the fixed upstream
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_WLight_exists_levelFraction_of_stable_family (originally Anthropic, PBC).
The exact source and adaptation checks are retained in verification/resume-work/abel.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LevelNExactDegree
public import IntervalsTuran.OriginalProof.Section2.FixedFraction

/-! # Analytic functions as fractions of the actual Fricke ring

A modularly stable family of holomorphic, pole-bounded level-N functions can
be adjoined to the genuine Fricke ring without enlarging its fraction field.
Both fields have the same fixed field C(j) and the same finite Galois degree.
This proves the reverse analytic representation directly; no field comparison
or rational q-expansion principle is assumed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LevelNAnalyticFractions

open AnalyticJBasic LevelNFunctionAction HolomorphicModularFunctions
open scoped LevelNFunctionField LevelNFunctionAction LevelNFixedField



open scoped UpperHalfPlane Manifold MatrixGroups ModularForm IntermediateField
open UpperHalfPlane hiding I

structure LevelGens (N : ℕ) [NeZero N] where
  S : Set (ℍ → ℂ)
  levelGen_subset : LevelNFunctionRing.generators N ⊆ S
  poleBounded : ∀ f ∈ S, PoleBounded f
  smul_mem : ∀ (γ : SL(2, ℤ)), ∀ f ∈ S, γ • f ∈ S
  invariant : ∀ f ∈ S, ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, f (γ • τ) = f τ

abbrev baseRatJ (N : ℕ) [NeZero N] :
    IntermediateField ℂ (LevelNFunctionField.FunctionField N) :=
  IntermediateField.adjoin ℂ {LevelNFunctionField.jField N}

private lemma mem_levelFixer_iff_pm {N : ℕ} [NeZero N] (γ : SL(2, ℤ)) :
    γ ∈ levelFixer N ↔ γ ∈ CongruenceSubgroup.Gamma N ∨ -γ ∈ CongruenceSubgroup.Gamma N := by
  rw [LevelNExactDegree.levelFixer_eq_Gpm]
  constructor
  · intro h
    obtain ⟨δ, hδ, rfl | rfl⟩ := PrincipalCuspWidth.exists_of_mem_Gpm N h
    · exact Or.inl hδ
    · exact Or.inr (by simpa using hδ)
  · rintro (h | h)
    · exact PrincipalCuspWidth.mem_Gpm_of_mem N h
    · simpa using PrincipalCuspWidth.neg_mem_Gpm N (PrincipalCuspWidth.mem_Gpm_of_mem N h)

namespace LevelGens

variable {N : ℕ} [NeZero N] (D : LevelGens N)

def std (N : ℕ) [NeZero N] : LevelGens N where
  S := LevelNFunctionRing.generators N
  levelGen_subset := subset_rfl
  poleBounded := LevelNFixedField.generators_poleBounded N
  smul_mem γ f hf := smul_mem_generators γ hf
  invariant := by
    rintro f (rfl | ⟨i, hi, rfl⟩) γ hγ τ
    · exact j_smul_eq γ τ
    · exact FrickeModularity.fricke_invariant_Gamma i hγ τ

def ring : Subalgebra ℂ (ℍ → ℂ) := Algebra.adjoin ℂ D.S

lemma ring_le_HolFn : D.ring ≤ HolFn :=
  Algebra.adjoin_le fun f hf ↦ (D.poleBounded f hf).1

lemma levelRing_le_ring : LevelNFunctionRing.ring N ≤ D.ring := Algebra.adjoin_mono D.levelGen_subset

scoped instance : IsDomain ↥D.ring := by
  have : NoZeroDivisors ↥D.ring := ⟨fun {f g} h ↦ by
    rcases HolFn.eq_zero_or_eq_zero_of_mul_eq_zero (D.ring_le_HolFn f.2)
      (D.ring_le_HolFn g.2) (congrArg Subtype.val h) with e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Subtype.ext e)⟩
  have : Nontrivial ↥D.ring :=
    ⟨⟨0, 1, fun h ↦ zero_ne_one (congrFun (congrArg Subtype.val h) UpperHalfPlane.I)⟩⟩
  exact NoZeroDivisors.to_isDomain _

theorem smul_mem_ring (γ : SL(2, ℤ)) {f : ℍ → ℂ} (hf : f ∈ D.ring) : γ • f ∈ D.ring := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx => exact Algebra.subset_adjoin (D.smul_mem γ x hx)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, smul_comm, smul_one]
                    exact Subalgebra.smul_mem _ (Subalgebra.one_mem _) _
  | add x y _ _ hx hy => rw [smul_add]; exact Subalgebra.add_mem _ hx hy
  | mul x y _ _ hx hy => rw [smul_mul']; exact Subalgebra.mul_mem _ hx hy

scoped instance ringAction : MulSemiringAction SL(2, ℤ) ↥D.ring where
  smul γ f := ⟨γ • f.1, D.smul_mem_ring γ f.2⟩
  one_smul f := Subtype.ext (one_smul _ f.1)
  mul_smul γ δ f := Subtype.ext (mul_smul γ δ f.1)
  smul_zero γ := Subtype.ext (smul_zero γ)
  smul_add γ f g := Subtype.ext (smul_add γ f.1 g.1)
  smul_one γ := Subtype.ext (smul_one γ)
  smul_mul γ f g := Subtype.ext (smul_mul' γ f.1 g.1)

@[scoped simp] lemma ring_coe_smul (γ : SL(2, ℤ)) (f : ↥D.ring) :
    ((γ • f : ↥D.ring) : ℍ → ℂ) = γ • (f : ℍ → ℂ) := rfl

scoped instance ring_smulCommClass : SMulCommClass SL(2, ℤ) ℂ ↥D.ring where
  smul_comm _ _ _ := rfl

lemma smul_eq_self_of_pm {γ : SL(2, ℤ)}
    (hγ : γ ∈ CongruenceSubgroup.Gamma N ∨ -γ ∈ CongruenceSubgroup.Gamma N)
    {f : ℍ → ℂ} (hf : f ∈ D.ring) : γ • f = f := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    funext τ
    rw [sl_smul_apply]
    rcases hγ with h | h
    · exact D.invariant x hx γ⁻¹ (inv_mem h) τ
    · have : γ⁻¹ = -(-γ)⁻¹ := by simp
      rw [this, ModularGroup.SL_neg_smul]
      exact D.invariant x hx (-γ)⁻¹ (inv_mem h) τ
  | algebraMap c => rfl
  | add x y _ _ hx hy => rw [smul_add, hx, hy]
  | mul x y _ _ hx hy => rw [smul_mul', hx, hy]

lemma levelFixer_le_ker :
    levelFixer N ≤ (MulSemiringAction.toAlgAut SL(2, ℤ) ℂ ↥D.ring).ker := by
  intro γ hγ
  rw [MonoidHom.mem_ker]
  ext f
  exact congrFun (D.smul_eq_self_of_pm ((mem_levelFixer_iff_pm γ).mp hγ) f.2) _

lemma ker_le_levelFixer :
    (MulSemiringAction.toAlgAut SL(2, ℤ) ℂ ↥D.ring).ker ≤ levelFixer N := by
  intro γ hγ
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff] at hγ
  have h' : ∀ a : ↥D.ring, γ • a = a := fun a ↦ hγ a
  rw [mem_levelFixer_iff_fricke]
  intro i τ
  set fa : ↥D.ring := ⟨LevelNFunctionRing.fricke N i.1, D.levelRing_le_ring (LevelNFunctionRing.fricke_mem N i.2)⟩
  have e : γ • (γ⁻¹ • LevelNFunctionRing.fricke N i.1) = γ⁻¹ • LevelNFunctionRing.fricke N i.1 :=
    congrArg Subtype.val (h' (γ⁻¹ • fa))
  rw [← mul_smul, mul_inv_cancel, one_smul] at e
  have := congrFun e τ
  rw [sl_smul_apply, inv_inv] at this
  exact this.symm

noncomputable scoped instance grpRingAction : MulSemiringAction (LevelGrp N) ↥D.ring :=
  MulSemiringAction.compHom _
    (QuotientGroup.lift (levelFixer N) (MulSemiringAction.toAlgAut SL(2, ℤ) ℂ ↥D.ring)
      D.levelFixer_le_ker)

@[scoped simp] lemma grp_mk_smul (γ : SL(2, ℤ)) (f : ↥D.ring) :
    (QuotientGroup.mk γ : LevelGrp N) • f = γ • f := rfl

scoped instance grp_smulCommClass : SMulCommClass (LevelGrp N) ℂ ↥D.ring where
  smul_comm q c f := by
    induction q using QuotientGroup.induction_on with
    | H γ => simp only [grp_mk_smul]; exact smul_comm γ c f

scoped instance grp_faithful : FaithfulSMul (LevelGrp N) ↥D.ring where
  eq_of_smul_eq_smul {q₁ q₂} h := by
    induction q₁ using QuotientGroup.induction_on with
    | H γ₁ =>
    induction q₂ using QuotientGroup.induction_on with
    | H γ₂ =>
    apply QuotientGroup.eq.mpr
    apply D.ker_le_levelFixer
    rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one]
    exact AlgEquiv.ext fun f ↦ h f

abbrev field : Type := FractionRing ↥D.ring

noncomputable scoped instance grpFieldAction : MulSemiringAction (LevelGrp N) D.field :=
  IsFractionRing.mulSemiringAction (LevelGrp N) ↥D.ring D.field

scoped instance grp_smulDistribClass : SMulDistribClass (LevelGrp N) ↥D.ring D.field :=
  IsFractionRing.smulDistribClass (LevelGrp N) ↥D.ring D.field

lemma grp_smul_algebraMap (g : LevelGrp N) (a : ↥D.ring) :
    g • algebraMap ↥D.ring D.field a = algebraMap ↥D.ring D.field (g • a) :=
  (algebraMap.coe_smul' g a D.field).symm

scoped instance grpField_faithful : FaithfulSMul (LevelGrp N) D.field :=
  IsFractionRing.faithfulSMul (LevelGrp N) ↥D.ring D.field

scoped instance grpField_smulCommClass : SMulCommClass (LevelGrp N) ℂ D.field :=
  IsFractionRing.smulCommClass (LevelGrp N) ℂ ↥D.ring ℂ D.field

theorem finrank_field_fixed :
    Module.finrank (FixedPoints.subfield (LevelGrp N) D.field) D.field = (levelFixer N).index := by
  rw [FixedPoints.finrank_eq_card, card_LevelGrp]

def jA : ↥D.ring := ⟨j, D.levelRing_le_ring (LevelNFunctionRing.j_mem N)⟩

def jK : D.field := algebraMap ↥D.ring D.field D.jA

lemma coe_aeval_jA (P : Polynomial ℂ) :
    ((Polynomial.aeval D.jA P : ↥D.ring) : ℍ → ℂ) = fun τ ↦ Polynomial.eval (j τ) P := by
  rw [Polynomial.aeval_subalgebra_coe]
  funext τ
  exact AnalyticJAlgebra.aeval_j_apply P τ

theorem ring_fixed_eq_aeval_j (a : ↥D.ring) (ha : ∀ g : LevelGrp N, g • a = a) :
    ∃ P : Polynomial ℂ, a = Polynomial.aeval D.jA P := by
  have ha' : ∀ γ : SL(2, ℤ), γ • (a : ℍ → ℂ) = a :=
    fun γ ↦ congrArg Subtype.val (ha (QuotientGroup.mk γ))
  have hinv : ∀ γ : SL(2, ℤ), (a : ℍ → ℂ) ∣[(0 : ℤ)] γ = a := by
    intro γ
    funext τ
    rw [ModularForm.SL_slash_apply, neg_zero, zpow_zero, mul_one]
    exact (sl_smul_eq_self_iff _).mp ha' γ τ
  obtain ⟨P, hP⟩ := eq_polynomial_j_of_invariant_of_mem_adjoin D.poleBounded a.2 hinv
  exact ⟨P, Subtype.ext (by rw [coe_aeval_jA]; exact hP)⟩

lemma smul_jK (g : LevelGrp N) : g • D.jK = D.jK := by
  rw [jK, grp_smul_algebraMap]
  congr 1
  induction g using QuotientGroup.induction_on with
  | H γ => exact Subtype.ext (smul_j γ)

theorem fixedPoints_field_eq_adjoin_j :
    (MulAction.fixedPoints (LevelGrp N) D.field : Set D.field) =
      (IntermediateField.adjoin ℂ {D.jK} : Set D.field) := by
  apply Set.Subset.antisymm
  · intro x hx
    rw [MulAction.mem_fixedPoints] at hx
    obtain ⟨a, b, ha, hb, hb0, hab⟩ :=
      FixedFraction.exists_fixed_div_of_fixed (A := ↥D.ring) (K := D.field) (G := LevelGrp N)
        D.grp_smul_algebraMap x hx
    obtain ⟨P, rfl⟩ := D.ring_fixed_eq_aeval_j a ha
    obtain ⟨Q, rfl⟩ := D.ring_fixed_eq_aeval_j b hb
    rw [SetLike.mem_coe, IntermediateField.mem_adjoin_simple_iff]
    refine ⟨P, Q, ?_⟩
    rw [jK, Polynomial.aeval_algebraMap_apply, Polynomial.aeval_algebraMap_apply,
      eq_div_iff hb0, hab]
  · change (IntermediateField.adjoin ℂ {D.jK} : Set D.field) ⊆
      (FixedPoints.intermediateField (F := ℂ) (LevelGrp N) : IntermediateField ℂ D.field)
    exact SetLike.coe_subset_coe.mpr
      (IntermediateField.adjoin_simple_le_iff.mpr fun g ↦ D.smul_jK g)

abbrev ratJ : IntermediateField ℂ D.field := ℂ⟮D.jK⟯

theorem finrank_ratJ : Module.finrank ↥D.ratJ D.field = (levelFixer N).index := by
  have h : (FixedPoints.intermediateField (F := ℂ) (LevelGrp N) : IntermediateField ℂ D.field) =
      D.ratJ := SetLike.coe_injective D.fixedPoints_field_eq_adjoin_j
  rw [← h]
  exact D.finrank_field_fixed

def incl : ↥(LevelNFunctionRing.ring N) →ₐ[ℂ] ↥D.ring := Subalgebra.inclusion D.levelRing_le_ring

lemma incl_injective : Function.Injective D.incl := Subalgebra.inclusion_injective _

@[scoped simp] lemma coe_incl (a : ↥(LevelNFunctionRing.ring N)) : ((D.incl a : ↥D.ring) : ℍ → ℂ) = a :=
  Subalgebra.coe_inclusion _ a

lemma toRingField_injective :
    Function.Injective ((IsScalarTower.toAlgHom ℂ ↥D.ring D.field).comp D.incl) :=
  (IsFractionRing.injective ↥D.ring D.field).comp D.incl_injective

noncomputable def toField : LevelNFunctionField.FunctionField N →ₐ[ℂ] D.field :=
  IsFractionRing.liftAlgHom D.toRingField_injective

lemma toField_algebraMap (a : ↥(LevelNFunctionRing.ring N)) :
    D.toField (algebraMap ↥(LevelNFunctionRing.ring N) (LevelNFunctionField.FunctionField N) a) = algebraMap ↥D.ring D.field (D.incl a) :=
  IsFractionRing.lift_algebraMap D.toRingField_injective a

lemma toField_jK : D.toField (LevelNFunctionField.jField N) = D.jK := D.toField_algebraMap (LevelNFunctionRing.jGen N)

noncomputable scoped instance (priority := 3000) algebraField : Algebra (LevelNFunctionField.FunctionField N) D.field :=
  D.toField.toRingHom.toAlgebra

noncomputable scoped instance (priority := 3000) moduleField : Module (LevelNFunctionField.FunctionField N) D.field :=
  Algebra.toModule

noncomputable scoped instance (priority := 3000) smulField : SMul (LevelNFunctionField.FunctionField N) D.field :=
  Algebra.toSMul

scoped instance : IsScalarTower ℂ (LevelNFunctionField.FunctionField N) D.field :=
  IsScalarTower.of_algebraMap_eq fun c ↦ (D.toField.commutes c).symm

noncomputable scoped instance (priority := 3000) algebraRatJ : Algebra ↥(baseRatJ N) D.field :=
  ((algebraMap (LevelNFunctionField.FunctionField N) D.field).comp (algebraMap ↥(baseRatJ N) (LevelNFunctionField.FunctionField N))).toAlgebra

noncomputable scoped instance (priority := 3000) moduleRatJ : Module ↥(baseRatJ N) D.field :=
  Algebra.toModule

noncomputable scoped instance (priority := 3000) smulRatJ : SMul ↥(baseRatJ N) D.field :=
  Algebra.toSMul

scoped instance : IsScalarTower ↥(baseRatJ N) (LevelNFunctionField.FunctionField N) D.field :=
  IsScalarTower.of_algebraMap_eq fun _ ↦ rfl

lemma ratJ_map_toField : (baseRatJ N).map D.toField = D.ratJ := by
  rw [IntermediateField.adjoin_map, Set.image_singleton, toField_jK]

noncomputable def ratJEquiv : ↥(baseRatJ N) ≃ₐ[ℂ] ↥D.ratJ :=
  ((baseRatJ N).equivMap D.toField).trans (IntermediateField.equivOfEq D.ratJ_map_toField)

theorem finrank_ratJN_field : Module.finrank ↥(baseRatJ N) D.field = (levelFixer N).index := by
  rw [← D.finrank_ratJ]
  refine Algebra.finrank_eq_of_equiv_equiv D.ratJEquiv.toRingEquiv (RingEquiv.refl D.field) ?_
  ext x
  rfl

theorem finrank_levelField_field : Module.finrank (LevelNFunctionField.FunctionField N) D.field = 1 := by
  haveI : Module.Free (LevelNFunctionField.FunctionField N) D.field := Module.Free.of_divisionRing _ _
  haveI : Module.Free ↥(baseRatJ N) (LevelNFunctionField.FunctionField N) := Module.Free.of_divisionRing _ _
  have h := Module.finrank_mul_finrank ↥(baseRatJ N) (LevelNFunctionField.FunctionField N) D.field
  rw [finrank_ratJN_field, LevelNFixedField.finrank_adjoin_jField] at h
  have hpos : 0 < (levelFixer N).index := Nat.pos_of_ne_zero Subgroup.FiniteIndex.index_ne_zero
  have : (levelFixer N).index * Module.finrank (LevelNFunctionField.FunctionField N) D.field = (levelFixer N).index * 1 := by
    rw [h, mul_one]
  exact Nat.eq_of_mul_eq_mul_left hpos this

theorem toField_surjective : Function.Surjective D.toField := by
  intro x
  haveI : Module.Free (LevelNFunctionField.FunctionField N) D.field := Module.Free.of_divisionRing _ _
  haveI : FiniteDimensional (LevelNFunctionField.FunctionField N) D.field :=
    Module.finite_of_finrank_pos (by rw [finrank_levelField_field]; exact one_pos)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : D.field) one_ne_zero).mp
    D.finrank_levelField_field x
  refine ⟨c, ?_⟩
  rw [← hc, Algebra.smul_def, mul_one]
  rfl

theorem exists_frac {F : ℍ → ℂ} (hF : F ∈ D.S) :
    ∃ a b : ↥(LevelNFunctionRing.ring N), b ≠ 0 ∧ F * b = a := by
  obtain ⟨y, hy⟩ := D.toField_surjective (algebraMap ↥D.ring D.field ⟨F, Algebra.subset_adjoin hF⟩)
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ↥(LevelNFunctionRing.ring N)) y
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨a, b, hb0, ?_⟩
  rw [map_div₀, toField_algebraMap, toField_algebraMap, div_eq_iff
    ((map_ne_zero_iff _ (IsFractionRing.injective ↥D.ring D.field)).mpr
      ((map_ne_zero_iff _ D.incl_injective).mpr hb0)), ← map_mul] at hy
  have := congrArg Subtype.val (IsFractionRing.injective ↥D.ring D.field hy)
  rw [Subalgebra.coe_mul, coe_incl, coe_incl] at this
  exact this.symm

end LevelGens

theorem exists_levelRing_frac {N : ℕ} [NeZero N] {S : Set (ℍ → ℂ)}
    (hpb : ∀ G ∈ S, PoleBounded G) (hst : ∀ (γ : SL(2, ℤ)), ∀ G ∈ S, γ • G ∈ S)
    (hinv : ∀ G ∈ S, ∀ γ ∈ CongruenceSubgroup.Gamma N, ∀ τ : ℍ, G (γ • τ) = G τ)
    {F : ℍ → ℂ} (hF : F ∈ S) : ∃ a b : ↥(LevelNFunctionRing.ring N), b ≠ 0 ∧ F * b = a := by
  let D : LevelGens N :=
    { S := LevelNFunctionRing.generators N ∪ S
      levelGen_subset := Set.subset_union_left
      poleBounded := fun f hf ↦ hf.elim (LevelNFixedField.generators_poleBounded N f) (hpb f)
      smul_mem := fun γ f hf ↦ hf.elim (fun h ↦ Or.inl (smul_mem_generators γ h))
        (fun h ↦ Or.inr (hst γ f h))
      invariant := fun f hf ↦ hf.elim ((LevelGens.std N).invariant f) (hinv f) }
  exact D.exists_frac (Or.inr hF)




end IntervalsTuran.OriginalProof.Section2.LevelNAnalyticFractions
