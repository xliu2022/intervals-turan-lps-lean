/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_ModularCurve_exists_algEquiv_laurentBaseChange_cover.
The coefficient independence and scalar-action comparison are proved explicitly.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LaurentCoefficientField
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic
public import Mathlib.RingTheory.Localization.FractionRing

/-! # Actual constant-extension lift of a rational Laurent field automorphism

A rational vector-space basis remains linearly independent after coefficient
extension. The induced multiplicative linear automorphism of the generated
algebra extends to its fraction field and gives the specified original
Laurent base-change automorphism on every rational element.
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.LaurentBaseChangeCover

namespace S4A

variable (L : Type*) [Field L] [Algebra ℚ L]

theorem coeffEmb_injective : Function.Injective (ModularCurve.coeffEmb L) := by
  intro x y hxy
  ext k
  have h := congrArg (fun z : LaurentSeries L => z.coeff k) hxy
  simp only [ModularCurve.coeffEmb_coeff] at h
  exact (algebraMap ℚ L).injective h

variable {L}

theorem sum_C_mul_coeffEmb_eq_zero {J : Type*} (b : Module.Basis J ℚ L)
    (g : J →₀ LaurentSeries ℚ)
    (hg : (g.sum fun j z => HahnSeries.C (b j) * ModularCurve.coeffEmb L z) = 0) : g = 0 := by

  have hn : ∀ n : ℤ, (∑ j ∈ g.support, (g j).coeff n • b j) = 0 := by
    intro n
    have h := congrArg (fun x : LaurentSeries L => x.coeff n) hg
    simp only [Finsupp.sum, HahnSeries.coeff_sum, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
      ModularCurve.coeffEmb_coeff, HahnSeries.coeff_zero] at h

    rw [← h]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, smul_eq_mul, mul_comm]

  have hcoeff : ∀ n : ℤ, ∀ j ∈ g.support, (g j).coeff n = 0 := fun n =>
    (linearIndependent_iff'.mp b.linearIndependent) g.support (fun j => (g j).coeff n) (hn n)
  ext j n
  by_cases hj : j ∈ g.support
  · simpa using hcoeff n j hj
  · rw [Finsupp.notMem_support_iff.mp hj]
    simp

theorem coeffEmb_rat_smul (c : ℚ) (z : LaurentSeries ℚ) :
    ModularCurve.coeffEmb L (c • z) = algebraMap ℚ L c • ModularCurve.coeffEmb L z := by
  ext n
  simp only [ModularCurve.coeffEmb_coeff, HahnSeries.coeff_smul, smul_eq_mul, map_mul]

theorem linearIndependent_coeffEmb {ι : Type*} {v : ι → LaurentSeries ℚ}
    (hv : LinearIndependent ℚ v) :
    LinearIndependent L (⇑(ModularCurve.coeffEmb L) ∘ v) := by
  rw [linearIndependent_iff']
  intro s l hl i hi
  set b := Module.Basis.ofVectorSpace ℚ L with hb

  set g : Module.Basis.ofVectorSpaceIndex ℚ L →₀ LaurentSeries ℚ :=
    ∑ i ∈ s, (b.repr (l i)).mapRange (fun c => c • v i) (zero_smul ℚ (v i)) with hg

  have hterm : ∀ i : ι,
      (((b.repr (l i)).mapRange (fun c => c • v i) (zero_smul ℚ (v i))).sum
          fun j z => HahnSeries.C (b j) * ModularCurve.coeffEmb L z) =
        l i • ModularCurve.coeffEmb L (v i) := by
    intro i
    rw [Finsupp.sum_mapRange_index (fun j => by simp)]
    have hrepr : ((b.repr (l i)).sum fun j c => c • b j) = l i := by
      simpa [Finsupp.linearCombination_apply] using b.linearCombination_repr (l i)
    conv_rhs => rw [← hrepr]
    simp only [Finsupp.sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [coeffEmb_rat_smul, HahnSeries.C_mul_eq_smul, smul_smul]
    congr 1
    rw [Algebra.smul_def, mul_comm]

  have hsum : (g.sum fun j z => HahnSeries.C (b j) * ModularCurve.coeffEmb L z) = 0 := by
    rw [hg, ← Finsupp.sum_finsetSum_index (fun j => by simp) (fun j z₁ z₂ => by simp [mul_add])]
    simp only [hterm] at hl ⊢
    exact hl
  have hg0 : g = 0 := sum_C_mul_coeffEmb_eq_zero b g hsum

  have hcoord : ∀ j, ∀ i' ∈ s, b.repr (l i') j = 0 := by
    intro j
    have hj : (∑ i' ∈ s, b.repr (l i') j • v i') = 0 := by
      have := DFunLike.congr_fun hg0 j
      simpa [hg, Finsupp.finsetSum_apply, Finsupp.mapRange_apply] using this
    exact (linearIndependent_iff'.mp hv) s (fun i' => b.repr (l i') j) hj

  have : b.repr (l i) = 0 := by
    ext j
    exact hcoord j i hi
  simpa using (b.repr.map_eq_zero_iff).mp this

end S4A

namespace S4C

open ModularCurve

variable (L : Type*) [Field L]

theorem smul_eq_smul (c : L) (x : LaurentSeries L) :
    (@HSMul.hSMul L (LaurentSeries L) (LaurentSeries L)
        (@instHSMul _ _ (Algebra.toModule (R := L) (A := LaurentSeries L)).toSMul) c x) =
      (@HSMul.hSMul L (LaurentSeries L) (LaurentSeries L)
        (@instHSMul _ _ HahnSeries.instModule.toSMul) c x) := by
  have alg : (@HSMul.hSMul L (LaurentSeries L) (LaurentSeries L)
      (@instHSMul _ _ (Algebra.toModule (R := L) (A := LaurentSeries L)).toSMul) c x) =
      algebraMap L (LaurentSeries L) c * x := Algebra.smul_def c x
  rw [alg, algebraMap_laurentSeries_eq_single, HahnSeries.single_zero_mul_eq_smul]

theorem module_eq :
    (Algebra.toModule : Module L (LaurentSeries L)) = HahnSeries.instModule := by
  apply Module.ext
  funext c x
  exact smul_eq_smul L c x

theorem linearIndependent_of_hahn {ι : Type*} {f : ι → LaurentSeries L}
    (hf : @LinearIndependent ι L (LaurentSeries L) f _ _ HahnSeries.instModule) :
    @LinearIndependent ι L (LaurentSeries L) f _ _ Algebra.toModule := by
  rw [module_eq L]
  exact hf

end S4C

local instance baseChangeAlgebra (L : Type*) [Field L] [Algebra ℚ L]
    (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) :
    Algebra L (ModularCurve.laurentBaseChange L F₀) :=
  (ModularCurve.laurentBaseChange L F₀).toSubalgebra.algebra

namespace S3d

universe u

theorem map_mul_of_span {K A : Type*} [Field K] [CommRing A] [Algebra K A] {T : Set A}
    (hT : Submodule.span K T = ⊤) (f : A →ₗ[K] A)
    (hmul : ∀ x ∈ T, ∀ y ∈ T, f (x * y) = f x * f y) (x y : A) : f (x * y) = f x * f y := by
  have step1 : ∀ y ∈ T, ∀ x, f (x * y) = f x * f y := by
    intro y hy
    have key : f ∘ₗ LinearMap.mulRight K y = LinearMap.mulRight K (f y) ∘ₗ f :=
      LinearMap.ext_on hT fun x hx => by simp [hmul x hx y hy]
    intro x
    simpa using LinearMap.congr_fun key x
  have step2 : f ∘ₗ LinearMap.mulLeft K x = LinearMap.mulLeft K (f x) ∘ₗ f :=
    LinearMap.ext_on hT fun y hy => by simp [step1 y hy x]
  simpa using LinearMap.congr_fun step2 y

section Abstract

variable (K : Type*) {E : Type*} {F : Type u} [Field K] [Field E] [Algebra K E] [Field F]
variable (φ : F →+* E)

abbrev Rg : Subalgebra K E := Algebra.adjoin K (Set.range φ)

theorem mem_Rg (y : F) : φ y ∈ Rg K φ := Algebra.subset_adjoin ⟨y, rfl⟩

def mk (y : F) : Rg K φ := ⟨φ y, mem_Rg K φ y⟩

@[scoped simp] theorem coe_mk (y : F) : (mk K φ y : E) = φ y := rfl

theorem mk_mul (y y' : F) : mk K φ (y * y') = mk K φ y * mk K φ y' :=
  Subtype.ext (by simp)

theorem mk_one : mk K φ 1 = 1 := Subtype.ext (by simp)

theorem closure_range : (Submonoid.closure (Set.range φ) : Set E) = Set.range φ := by
  have e : Set.range φ = (MonoidHom.mrange (φ : F →* E) : Set E) := by
    ext x
    simp
  rw [e, Submonoid.closure_eq]

theorem toSubmodule_Rg :
    Subalgebra.toSubmodule (Rg K φ) = Submodule.span K (Set.range φ) := by
  show Subalgebra.toSubmodule (Algebra.adjoin K (Set.range φ)) = _
  rw [Algebra.adjoin_eq_span, closure_range]

variable [Algebra ℚ F]

def LDabs : Prop :=
  ∀ (ι : Type u) (v : ι → F), LinearIndependent ℚ v → LinearIndependent K (⇑φ ∘ v)

section Sums

variable {ι : Type u} (b : Module.Basis ι ℚ F)

omit [Algebra K E] in
theorem eq_sum_repr (y : F) : y = ∑ i ∈ (b.repr y).support, ((b.repr y i : ℚ) : F) * b i := by
  conv_lhs => rw [← b.linearCombination_repr y, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, eq_ratCast]

theorem phi_eq_sum (y : F) :
    φ y = ∑ i ∈ (b.repr y).support, algebraMap K E ((b.repr y i : ℚ) : K) * φ (b i) := by
  conv_lhs => rw [eq_sum_repr b y, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_ratCast, map_ratCast]

theorem phi_sigma_eq_sum (σ : F ≃+* F) (y : F) :
    φ (σ y) = ∑ i ∈ (b.repr y).support, algebraMap K E ((b.repr y i : ℚ) : K) * φ (σ (b i)) := by
  conv_lhs => rw [eq_sum_repr b y, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_ratCast, map_ratCast, map_ratCast]

end Sums

section Bases

variable (hLD : LDabs K φ) {ι : Type u} (b : Module.Basis ι ℚ F)

def fam (i : ι) : Rg K φ := mk K φ (b i)

@[scoped simp] theorem coe_fam (i : ι) : (fam K φ b i : E) = φ (b i) := rfl

include hLD in
theorem linearIndependent_fam : LinearIndependent K (fam K φ b) :=
  LinearIndependent.of_comp (Rg K φ).val.toLinearMap (hLD ι b b.linearIndependent)

theorem mk_eq_sum (y : F) :
    mk K φ y = ∑ i ∈ (b.repr y).support, ((b.repr y i : ℚ) : K) • fam K φ b i := by
  apply Subtype.ext
  rw [coe_mk, phi_eq_sum K φ b y, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Subalgebra.coe_smul, coe_fam, Algebra.smul_def]

theorem span_fam_eq_top : Submodule.span K (Set.range (fam K φ b)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  have hx : (x : E) ∈ Submodule.span K (Set.range φ) := by
    rw [← toSubmodule_Rg K φ]
    exact x.2
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).mp hx
  have hx' : x = c.sum fun y a => a • mk K φ y := by
    apply Subtype.ext
    rw [← hc, Finsupp.sum, Finsupp.sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Subalgebra.coe_smul, coe_mk]
  rw [hx']
  refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
  rw [mk_eq_sum K φ b y]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

include hLD in

def basisR : Module.Basis ι K (Rg K φ) :=
  Module.Basis.mk (linearIndependent_fam K φ hLD b) (span_fam_eq_top K φ b).ge

@[scoped simp] theorem basisR_apply (i : ι) : basisR K φ hLD b i = fam K φ b i :=
  Module.Basis.mk_apply _ _ i

end Bases

section Rho

variable (hLD : LDabs K φ) {ι : Type u} (b : Module.Basis ι ℚ F) (σ : F ≃+* F)

omit [Algebra K E] in

def linQ : F ≃ₗ[ℚ] F :=
  { σ.toAddEquiv with map_smul' := fun q x => map_rat_smul σ q x }

omit [Algebra K E] in
@[scoped simp] theorem linQ_apply (y : F) : linQ σ y = σ y := rfl

def ρₗ : Rg K φ ≃ₗ[K] Rg K φ :=
  (basisR K φ hLD b).equiv (basisR K φ hLD (b.map (linQ σ))) (Equiv.refl ι)

theorem ρₗ_fam (i : ι) : ρₗ K φ hLD b σ (fam K φ b i) = mk K φ (σ (b i)) := by
  show (basisR K φ hLD b).equiv (basisR K φ hLD (b.map (linQ σ))) (Equiv.refl ι) (fam K φ b i) = _
  conv_lhs => rw [← basisR_apply K φ hLD b i]
  rw [Module.Basis.equiv_apply, basisR_apply, Equiv.refl_apply]
  simp only [fam, Module.Basis.map_apply, linQ_apply]

theorem ρₗ_mk (y : F) : ρₗ K φ hLD b σ (mk K φ y) = mk K φ (σ y) := by
  rw [mk_eq_sum K φ b y, map_sum]
  simp_rw [map_smul, ρₗ_fam]
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum, coe_mk, phi_sigma_eq_sum K φ b σ y]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Subalgebra.coe_smul, coe_mk, Algebra.smul_def]

theorem ρₗ_one : ρₗ K φ hLD b σ 1 = 1 := by
  rw [← mk_one K φ, ρₗ_mk, map_one]

theorem ρₗ_mul (x y : Rg K φ) :
    ρₗ K φ hLD b σ (x * y) = ρₗ K φ hLD b σ x * ρₗ K φ hLD b σ y := by
  refine map_mul_of_span (K := K) (T := Set.range (mk K φ)) ?_ (ρₗ K φ hLD b σ).toLinearMap ?_ x y
  · rw [eq_top_iff, ← span_fam_eq_top K φ b]
    apply Submodule.span_mono
    rintro _ ⟨i, rfl⟩
    exact ⟨b i, rfl⟩
  · rintro _ ⟨y₁, rfl⟩ _ ⟨y₂, rfl⟩
    show ρₗ K φ hLD b σ (mk K φ y₁ * mk K φ y₂) =
      ρₗ K φ hLD b σ (mk K φ y₁) * ρₗ K φ hLD b σ (mk K φ y₂)
    rw [← mk_mul, ρₗ_mk, ρₗ_mk, ρₗ_mk, map_mul, mk_mul]

def ρ : Rg K φ ≃ₐ[K] Rg K φ :=
  AlgEquiv.ofLinearEquiv (ρₗ K φ hLD b σ) (ρₗ_one K φ hLD b σ) (ρₗ_mul K φ hLD b σ)

theorem ρ_mk (y : F) : ρ K φ hLD b σ (mk K φ y) = mk K φ (σ y) := by
  rw [ρ, AlgEquiv.ofLinearEquiv_apply]
  exact ρₗ_mk K φ hLD b σ y

end Rho

section Tau

open scoped IntermediateField.algebraAdjoinAdjoin

variable (hLD : LDabs K φ) {ι : Type u} (b : Module.Basis ι ℚ F) (σ : F ≃+* F)

def τ : IntermediateField.adjoin K (Set.range φ) ≃ₐ[K] IntermediateField.adjoin K (Set.range φ) :=
  IsFractionRing.algEquivOfAlgEquiv (ρ K φ hLD b σ)

theorem coe_τ_mk (y : F) :
    ((τ K φ hLD b σ ⟨φ y, IntermediateField.subset_adjoin K _ ⟨y, rfl⟩⟩ :
        IntermediateField.adjoin K (Set.range φ)) : E) = φ (σ y) := by
  have e : (⟨φ y, IntermediateField.subset_adjoin K _ ⟨y, rfl⟩⟩ :
      IntermediateField.adjoin K (Set.range φ)) =
      algebraMap (Rg K φ) (IntermediateField.adjoin K (Set.range φ)) (mk K φ y) :=
    Subtype.ext rfl
  rw [e, τ, IsFractionRing.algEquivOfAlgEquiv_algebraMap, ρ_mk]
  rfl

end Tau

theorem exists_cover (hLD : LDabs K φ) (σ : F ≃+* F) (M : IntermediateField K E)
    (hM : M = IntermediateField.adjoin K (Set.range φ)) :
    ∃ τ : M ≃ₐ[K] M, ∀ y : F,
      ((τ ⟨φ y, hM ▸ IntermediateField.subset_adjoin K _ ⟨y, rfl⟩⟩ : M) : E) = φ (σ y) := by
  subst hM
  exact ⟨τ K φ hLD (Module.Basis.ofVectorSpace ℚ F) σ, coe_τ_mk K φ hLD _ σ⟩

end Abstract

section Concrete

open ModularCurve

variable (L : Type*) [Field L] [Algebra ℚ L] (F₀ : IntermediateField ℚ (LaurentSeries ℚ))

abbrev φ₀ : F₀ →+* LaurentSeries L := (coeffEmb L).comp (SubringClass.subtype F₀)

abbrev LD : Prop := LDabs L (φ₀ L F₀)

theorem range_φ₀ : Set.range (φ₀ L F₀) = ⇑(coeffEmb L) '' (F₀ : Set (LaurentSeries ℚ)) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.2, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, rfl⟩

theorem laurentBaseChange_eq_adjoin :
    laurentBaseChange L F₀ = IntermediateField.adjoin L (Set.range (φ₀ L F₀)) := by
  rw [range_φ₀]
  rfl

theorem φ₀_apply (y : F₀) : φ₀ L F₀ y = coeffEmb L (y : LaurentSeries ℚ) := by
  rw [RingHom.comp_apply, SubringClass.coe_subtype]

theorem solution_of_LD (hLD : LD L F₀) (σ₀ : ↥F₀ ≃+* ↥F₀) :
    ∃ τ : ↥(ModularCurve.laurentBaseChange L F₀) ≃ₐ[L] ↥(ModularCurve.laurentBaseChange L F₀),
      ∀ y : ↥F₀,
        ((τ ⟨ModularCurve.coeffEmb L (y : LaurentSeries ℚ),
              ModularCurve.coeffEmb_mem_laurentBaseChange L y.2⟩ :
            ↥(ModularCurve.laurentBaseChange L F₀)) : LaurentSeries L)
          = ModularCurve.coeffEmb L ((σ₀ y : ↥F₀) : LaurentSeries ℚ) := by
  exact exists_cover L (φ₀ L F₀) hLD σ₀ (laurentBaseChange L F₀)
    (laurentBaseChange_eq_adjoin L F₀)

end Concrete

end S3d

namespace S4H

universe u

variable {L : Type*} [Field L] [Algebra ℚ L]

theorem map_algebraMap_rat {F : Type u} [Field F] [Algebra ℚ F]
    (φ₀ : F →+* LaurentSeries ℚ) (c : ℚ) :
    φ₀ (algebraMap ℚ F c) = HahnSeries.C c :=
  RingHom.congr_fun (Subsingleton.elim (φ₀.comp (algebraMap ℚ F)) HahnSeries.C) c

theorem linearIndependent_comp {F : Type u} [Field F] [Algebra ℚ F]
    (φ₀ : F →+* LaurentSeries ℚ) {ι : Type u} {v : ι → F} (hv : LinearIndependent ℚ v) :
    LinearIndependent ℚ (⇑φ₀ ∘ v) := by
  rw [linearIndependent_iff'] at hv ⊢
  intro s c hc i hi
  refine hv s c ?_ i hi
  apply φ₀.injective
  rw [map_sum, map_zero, ← hc]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Function.comp_apply, Algebra.smul_def, map_mul, map_algebraMap_rat,
    HahnSeries.C_mul_eq_smul]

theorem ld (F₀ : IntermediateField ℚ (LaurentSeries ℚ)) : S3d.LD L F₀ := by
  intro ι v hv
  have h := S4A.linearIndependent_coeffEmb (L := L)
    (linearIndependent_comp (SubringClass.subtype F₀) hv)
  simp only [S3d.φ₀, RingHom.coe_comp, Function.comp_assoc]
  exact S4C.linearIndependent_of_hahn L h

end S4H

theorem _root_.ModularCurve.exists_algEquiv_laurentBaseChange_cover
    (L : Type*) [Field L] [Algebra ℚ L] (F₀ : IntermediateField ℚ (LaurentSeries ℚ))
    (σ₀ : ↥F₀ ≃+* ↥F₀) :
    ∃ τ : ↥(ModularCurve.laurentBaseChange L F₀) ≃ₐ[L] ↥(ModularCurve.laurentBaseChange L F₀),
      ∀ y : ↥F₀,
        ((τ ⟨ModularCurve.coeffEmb L (y : LaurentSeries ℚ),
              ModularCurve.coeffEmb_mem_laurentBaseChange L y.2⟩ :
            ↥(ModularCurve.laurentBaseChange L F₀)) : LaurentSeries L)
          = ModularCurve.coeffEmb L ((σ₀ y : ↥F₀) : LaurentSeries ℚ) := by
  exact S3d.solution_of_LD L F₀ (S4H.ld F₀) σ₀

end IntervalsTuran.OriginalProof.Section2.LaurentBaseChangeCover

#print axioms ModularCurve.exists_algEquiv_laurentBaseChange_cover
