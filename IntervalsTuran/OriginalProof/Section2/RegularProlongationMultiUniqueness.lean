/- Complete proofs from TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a; exact sources retained in
verification/resume-work/torsion/reduction-upstream. -/
module
public import IntervalsTuran.OriginalProof.Section2.TranscendentalResidueScaling
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

namespace IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve IsLocalRing Polynomial

set_option autoImplicit false


namespace AlgebraicCurve
namespace RegularProlongation
namespace SolExistsOfForallMemAdjoinIffOfIsAlgebraic

section Units

variable {F : Type*} [Field F]

theorem inv_mem_of_isUnit {V : ValuationSubring F} {x : F} {hx : x ∈ V}
    (hu : IsUnit (⟨x, hx⟩ : V)) : x⁻¹ ∈ V := by
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  have hxy : x * (y : F) = 1 := by
    have := congrArg (fun z : V => (z : F)) hy
    simpa using this
  have : (y : F) = x⁻¹ := eq_inv_of_mul_eq_one_right hxy
  rw [← this]
  exact y.2

theorem isUnit_of_inv_mem {V : ValuationSubring F} {x : F} (hx : x ∈ V) (hx0 : x ≠ 0)
    (hinv : x⁻¹ ∈ V) : IsUnit (⟨x, hx⟩ : V) :=
  IsUnit.of_mul_eq_one (⟨x⁻¹, hinv⟩ : V) (Subtype.ext (mul_inv_cancel₀ hx0))

end Units

section Constants

variable {L : Type*} [Field L] (A : ValuationSubring L)
  {F : Type*} [Field F] [Algebra L F]
  (V : ValuationSubring F) (hV : ∀ x : L, algebraMap L F x ∈ V ↔ x ∈ A)

def toV : A →+* V where
  toFun a := ⟨algebraMap L F a, (hV a).mpr a.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' a b := Subtype.ext (by simp)

@[scoped simp] theorem coe_toV (a : A) : ((toV A V hV a : V) : F) = algebraMap L F a := rfl

theorem isLocalHom_toV : IsLocalHom (toV A V hV) := by
  constructor
  intro a hu
  by_cases ha0 : (a : L) = 0
  · exfalso
    have h0 : toV A V hV a = 0 := Subtype.ext (by simp [ha0])
    rw [h0] at hu
    exact not_isUnit_zero hu
  · have hinvF : (algebraMap L F a)⁻¹ ∈ V := inv_mem_of_isUnit hu
    rw [← map_inv₀] at hinvF
    have hinvA : (a : L)⁻¹ ∈ A := (hV _).mp hinvF
    have : IsUnit (⟨(a : L), a.2⟩ : A) := isUnit_of_inv_mem a.2 ha0 hinvA
    simpa using this

theorem coe_eval_map_toV (P : A[X]) (x : V) :
    (((P.map (toV A V hV)).eval x : V) : F) =
      P.eval₂ ((algebraMap L F).comp A.subtype) (x : F) := by
  rw [Polynomial.eval_map]
  have h := Polynomial.hom_eval₂ P (toV A V hV) V.subtype x
  have hcomp : V.subtype.comp (toV A V hV) = (algebraMap L F).comp A.subtype := by
    ext a
    rfl
  rw [hcomp] at h
  exact h

theorem residue_eval_map_toV {E : Type*} [Field E] [Algebra (ResidueField A) E]
    (ρ : V →+* E)
    (hρ : ∀ a : A, ρ (toV A V hV a) = algebraMap (ResidueField A) E (IsLocalRing.residue A a))
    (P : A[X]) (x : V) :
    ρ ((P.map (toV A V hV)).eval x) = aeval (ρ x) (P.map (IsLocalRing.residue A)) := by
  rw [Polynomial.eval_map, Polynomial.hom_eval₂, Polynomial.aeval_def, Polynomial.eval₂_map]
  congr 1
  ext a
  simp [hρ]

theorem eval₂_mem_adjoin (P : A[X]) (x : F) :
    P.eval₂ ((algebraMap L F).comp A.subtype) x ∈ IntermediateField.adjoin L ({x} : Set F) := by
  have h : P.eval₂ ((algebraMap L F).comp A.subtype) x = aeval x (P.map A.subtype) := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [h]
  exact IntermediateField.algebra_adjoin_le_adjoin L _ (Polynomial.aeval_mem_adjoin_singleton L x)

end Constants

section Setting

variable {L : Type*} [Field L] {A : ValuationSubring L}
  {F : Type*} [Field F] [Algebra L F]
  {Fbar : Type*} [Field Fbar] [Algebra (ResidueField A) Fbar]
  (R : RegularProlongation A F Fbar) {f : F} (hfO : f ∈ R.integers)
  {W : ValuationSubring F}
  (hW : ∀ e : F, e ∈ IntermediateField.adjoin L ({f} : Set F) → (e ∈ W ↔ e ∈ R.integers))

include hW in

theorem algebraMap_mem_W_iff (x : L) : algebraMap L F x ∈ W ↔ x ∈ A :=
  (hW _ (IntermediateField.algebraMap_mem _ x)).trans (R.algebraMap_mem_iff x)

include hW hfO in

theorem f_mem_W : f ∈ W :=
  (hW f (IntermediateField.mem_adjoin_simple_self L f)).mpr hfO

@[reducible] noncomputable def residueFieldAlgebra : Algebra (ResidueField A) (ResidueField W) :=
  (@ResidueField.map A W _ _ _ _ (toV A W (algebraMap_mem_W_iff R hW))
    (isLocalHom_toV A W (algebraMap_mem_W_iff R hW))).toAlgebra

theorem residue_toV_eq (a : A) :
    letI := residueFieldAlgebra R hW
    IsLocalRing.residue W (toV A W (algebraMap_mem_W_iff R hW) a) =
      algebraMap (ResidueField A) (ResidueField W) (IsLocalRing.residue A a) := by
  letI := residueFieldAlgebra R hW
  show IsLocalRing.residue W (toV A W (algebraMap_mem_W_iff R hW) a) =
    @ResidueField.map A W _ _ _ _ (toV A W (algebraMap_mem_W_iff R hW))
      (isLocalHom_toV A W (algebraMap_mem_W_iff R hW)) (IsLocalRing.residue A a)
  exact (@ResidueField.map_residue A W _ _ _ _ (toV A W (algebraMap_mem_W_iff R hW))
    (isLocalHom_toV A W (algebraMap_mem_W_iff R hW)) a).symm

include hfO hW in

theorem transcendental_residue_W [Algebra (ResidueField A) (ResidueField W)]
    (hcompat : ∀ a : A, IsLocalRing.residue W (toV A W (algebraMap_mem_W_iff R hW) a) =
      algebraMap (ResidueField A) (ResidueField W) (IsLocalRing.residue A a))
    (htr : Transcendental (ResidueField A) (R.residue ⟨f, hfO⟩)) :
    Transcendental (ResidueField A) (IsLocalRing.residue W ⟨f, f_mem_W R hfO hW⟩) := by
  rw [transcendental_iff]
  intro p hp
  obtain ⟨P, rfl⟩ :=
    Polynomial.map_surjective (IsLocalRing.residue A) IsLocalRing.residue_surjective p

  set hOW := algebraMap_mem_W_iff R hW
  set fW : W := ⟨f, f_mem_W R hfO hW⟩
  set fO : R.integers := ⟨f, hfO⟩
  set yW : W := (P.map (toV A W hOW)).eval fW
  set yO : R.integers := (P.map (toV A R.integers R.algebraMap_mem_iff)).eval fO
  have hyW : (yW : F) = P.eval₂ ((algebraMap L F).comp A.subtype) f :=
    coe_eval_map_toV A W hOW P fW
  have hyO : (yO : F) = P.eval₂ ((algebraMap L F).comp A.subtype) f :=
    coe_eval_map_toV A R.integers R.algebraMap_mem_iff P fO

  have hres_W : IsLocalRing.residue W yW = 0 := by
    rw [residue_eval_map_toV A W hOW (IsLocalRing.residue W) hcompat P fW]
    exact hp
  have hyW_max : yW ∈ maximalIdeal W := (residue_eq_zero_iff _).mp hres_W

  by_contra hp0
  have hres_O : R.residue yO ≠ 0 := by
    rw [residue_eval_map_toV A R.integers R.algebraMap_mem_iff R.residue R.residue_algebraMap P fO]
    intro h0
    exact hp0 ((transcendental_iff.mp htr) _ h0)
  have hunitO : IsUnit yO := R.isUnit_of_residue_ne_zero hres_O
  have hy0 : (yO : F) ≠ 0 := by
    intro h0
    apply hres_O
    have : yO = 0 := Subtype.ext h0
    rw [this, map_zero]
  have hinvO : (yO : F)⁻¹ ∈ R.integers := inv_mem_of_isUnit (hx := yO.2) (by simpa using hunitO)
  have hyK : (yO : F) ∈ IntermediateField.adjoin L ({f} : Set F) := by
    rw [hyO]
    exact eval₂_mem_adjoin A P f
  have hinvW : (yO : F)⁻¹ ∈ W := (hW _ (inv_mem hyK)).mpr hinvO
  have hunitW : IsUnit yW := by
    have hcoe : (yW : F) = (yO : F) := by rw [hyW, hyO]
    have h := isUnit_of_inv_mem (V := W) (x := (yO : F)) (hcoe ▸ yW.2) hy0 hinvW
    have hEq : (⟨(yO : F), hcoe ▸ yW.2⟩ : W) = yW := Subtype.ext hcoe.symm
    rwa [hEq] at h
  exact (IsLocalRing.mem_maximalIdeal _).mp hyW_max hunitW

end Setting

end AlgebraicCurve.RegularProlongation.SolExistsOfForallMemAdjoinIffOfIsAlgebraic

open AlgebraicCurve.RegularProlongation.SolExistsOfForallMemAdjoinIffOfIsAlgebraic in

theorem AlgebraicCurve.RegularProlongation.exists_of_forall_mem_adjoin_iff_of_isAlgebraic
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : RegularProlongation A F Fbar)
    (f : F) (hfO : f ∈ R.integers)
    (htr : Transcendental (IsLocalRing.ResidueField A) (R.residue ⟨f, hfO⟩))
    [Algebra.IsAlgebraic (IntermediateField.adjoin L ({f} : Set F)) F]
    (W : ValuationSubring F)
    (hW : ∀ e : F, e ∈ IntermediateField.adjoin L ({f} : Set F) → (e ∈ W ↔ e ∈ R.integers)) :
    ∃ (_ : Algebra (IsLocalRing.ResidueField A) (IsLocalRing.ResidueField W))
      (R' : RegularProlongation A F (IsLocalRing.ResidueField W)),
      R'.integers = W ∧ ∃ hf' : f ∈ R'.integers,
        Transcendental (IsLocalRing.ResidueField A) (R'.residue ⟨f, hf'⟩) := by
  letI := residueFieldAlgebra R hW
  have hOW := algebraMap_mem_W_iff R hW
  have hfW : f ∈ W := f_mem_W R hfO hW
  have hcompat := residue_toV_eq R hW
  have htrW : Transcendental (ResidueField A) (IsLocalRing.residue W ⟨f, hfW⟩) :=
    transcendental_residue_W R hfO hW hcompat htr
  have hreg : ∀ g : F, g ≠ 0 → ∃ c : L, ∃ h : c • g ∈ W, IsLocalRing.residue W ⟨c • g, h⟩ ≠ 0 :=
    fun g hg =>
      ValuationSubring.exists_smul_mem_of_transcendental_residue A W hOW (IsLocalRing.residue W)
        IsLocalRing.ker_residue hcompat f hfW htrW g hg
  refine ⟨residueFieldAlgebra R hW,
    { integers := W
      residue := IsLocalRing.residue W
      algebraMap_mem_iff := hOW
      residue_surjective := IsLocalRing.residue_surjective
      ker_residue := IsLocalRing.ker_residue
      residue_algebraMap := hcompat
      exists_smul_mem := hreg }, rfl, hfW, htrW⟩


set_option autoImplicit false

open IsLocalRing

namespace GST
namespace Rebase

section Transport

variable {k : Type*} [Field k] {B₁ : Type*} {B₂ : Type*} [Field B₁] [Field B₂]
  [Algebra k B₁] [Algebra k B₂]

theorem mem_adjoin_simple_of_algEquiv (e : B₁ ≃ₐ[k] B₂) (x : B₁) {y : B₁}
    (hy : y ∈ IntermediateField.adjoin k ({x} : Set B₁)) :
    e y ∈ IntermediateField.adjoin k ({e x} : Set B₂) := by
  have h : (IntermediateField.adjoin k ({x} : Set B₁)).map (e : B₁ →ₐ[k] B₂) =
      IntermediateField.adjoin k ({e x} : Set B₂) := by
    rw [IntermediateField.adjoin_map, Set.image_singleton, AlgEquiv.coe_algHom]
  rw [← h, IntermediateField.mem_map]
  exact ⟨y, hy, rfl⟩

theorem finrank_adjoin_simple_eq_of_algEquiv (e : B₁ ≃ₐ[k] B₂) (x : B₁) :
    Module.finrank (IntermediateField.adjoin k ({x} : Set B₁)) B₁ =
      Module.finrank (IntermediateField.adjoin k ({e x} : Set B₂)) B₂ := by
  have hfwd : ∀ y ∈ IntermediateField.adjoin k ({x} : Set B₁),
      e y ∈ IntermediateField.adjoin k ({e x} : Set B₂) :=
    fun y hy => mem_adjoin_simple_of_algEquiv e x hy
  have hbwd : ∀ z ∈ IntermediateField.adjoin k ({e x} : Set B₂),
      e.symm z ∈ IntermediateField.adjoin k ({x} : Set B₁) := by
    intro z hz
    have h := mem_adjoin_simple_of_algEquiv e.symm (e x) hz
    rwa [e.symm_apply_apply] at h
  let i : IntermediateField.adjoin k ({x} : Set B₁) ≃+* IntermediateField.adjoin k ({e x} : Set B₂) :=
    { toFun := fun y => ⟨e y, hfwd y.1 y.2⟩
      invFun := fun z => ⟨e.symm z, hbwd z.1 z.2⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply (y : B₁))
      right_inv := fun z => Subtype.ext (e.apply_symm_apply (z : B₂))
      map_mul' := fun a b => Subtype.ext (map_mul e (a : B₁) (b : B₁))
      map_add' := fun a b => Subtype.ext (map_add e (a : B₁) (b : B₁)) }
  exact Algebra.finrank_eq_of_equiv_equiv i e.toRingEquiv (RingHom.ext fun y => rfl)

end Transport

section Iso

variable {L : Type*} [Field L] (A : ValuationSubring L) {F : Type*} [Field F] [Algebra L F]
  {Fb₁ : Type*} {Fb₂ : Type*} [Field Fb₁] [Field Fb₂]
  [Algebra (ResidueField A) Fb₁] [Algebra (ResidueField A) Fb₂]

theorem exists_algEquiv_forall_apply_eq (O₁ O₂ : ValuationSubring F) (h : O₁ = O₂)
    (hO₁ : ∀ x : L, algebraMap L F x ∈ O₁ ↔ x ∈ A)
    (hO₂ : ∀ x : L, algebraMap L F x ∈ O₂ ↔ x ∈ A)
    (ρ₁ : O₁ →+* Fb₁) (ρ₂ : O₂ →+* Fb₂)
    (hs₁ : Function.Surjective ρ₁) (hs₂ : Function.Surjective ρ₂)
    (hk₁ : RingHom.ker ρ₁ = maximalIdeal O₁) (hk₂ : RingHom.ker ρ₂ = maximalIdeal O₂)
    (hc₁ : ∀ a : A, ρ₁ ⟨algebraMap L F a, (hO₁ a).mpr a.2⟩ =
      algebraMap (ResidueField A) Fb₁ (residue A a))
    (hc₂ : ∀ a : A, ρ₂ ⟨algebraMap L F a, (hO₂ a).mpr a.2⟩ =
      algebraMap (ResidueField A) Fb₂ (residue A a)) :
    ∃ e : Fb₁ ≃ₐ[ResidueField A] Fb₂,
      ∀ (x : F) (h₁ : x ∈ O₁) (h₂ : x ∈ O₂), e (ρ₁ ⟨x, h₁⟩) = ρ₂ ⟨x, h₂⟩ := by
  subst h
  have hker : RingHom.ker ρ₁ = RingHom.ker ρ₂ := hk₁.trans hk₂.symm
  let e₀ : Fb₁ ≃+* Fb₂ :=
    (RingHom.quotientKerEquivOfSurjective hs₁).symm.trans
      ((Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hs₂))
  have he₀ : ∀ x : O₁, e₀ (ρ₁ x) = ρ₂ x := by
    intro x
    have h1 : RingHom.quotientKerEquivOfSurjective hs₁ (Ideal.Quotient.mk _ x) = ρ₁ x := rfl
    have h2 : RingHom.quotientKerEquivOfSurjective hs₂ (Ideal.Quotient.mk _ x) = ρ₂ x := rfl
    simp only [e₀, RingEquiv.trans_apply]
    rw [← h1, RingEquiv.symm_apply_apply, Ideal.quotEquivOfEq_mk, h2]
  have hke : ∀ c : ResidueField A, e₀ (algebraMap (ResidueField A) Fb₁ c) =
      algebraMap (ResidueField A) Fb₂ c := by
    intro c
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective c
    rw [← hc₁, he₀, hc₂]
  exact ⟨AlgEquiv.ofRingEquiv (f := e₀) hke, fun x h₁ _ => he₀ ⟨x, h₁⟩⟩

end Iso

end GST.Rebase

open AlgebraicCurve IsLocalRing

namespace GST
namespace Rebase

theorem exists_algEquiv_forall_residue_eq
    {L : Type*} [Field L] (A : ValuationSubring L) {F : Type*} [Field F] [Algebra L F]
    {Fb₁ : Type*} {Fb₂ : Type*} [Field Fb₁] [Field Fb₂]
    [Algebra (ResidueField A) Fb₁] [Algebra (ResidueField A) Fb₂]
    (R₁ : RegularProlongation A F Fb₁) (R₂ : RegularProlongation A F Fb₂)
    (h : R₁.integers = R₂.integers) :
    ∃ e : Fb₁ ≃ₐ[ResidueField A] Fb₂,
      ∀ (x : F) (h₁ : x ∈ R₁.integers) (h₂ : x ∈ R₂.integers),
        e (R₁.residue ⟨x, h₁⟩) = R₂.residue ⟨x, h₂⟩ :=
  exists_algEquiv_forall_apply_eq A R₁.integers R₂.integers h R₁.algebraMap_mem_iff
    R₂.algebraMap_mem_iff R₁.residue R₂.residue R₁.residue_surjective R₂.residue_surjective
    R₁.ker_residue R₂.ker_residue R₁.residue_algebraMap R₂.residue_algebraMap

end GST.Rebase

open GST.Rebase in

theorem AlgebraicCurve.RegularProlongation.exists_eq_integers_of_forall_mem_adjoin_iff_of_sum_finrank_eq_of_isAlgClosed
    {L : Type*} [Field L] [IsAlgClosed L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {ι : Type*} [Fintype ι] [Nonempty ι] (Fb : ι → Type*) [∀ i, Field (Fb i)]
    [∀ i, Algebra (IsLocalRing.ResidueField A) (Fb i)]
    (R : ∀ i, RegularProlongation A F (Fb i))
    (hR : Function.Injective fun i => (R i).integers)
    (f : F) (hf : ∀ i, f ∈ (R i).integers)
    (htr : ∀ i, Transcendental (IsLocalRing.ResidueField A) ((R i).residue ⟨f, hf i⟩))
    [FiniteDimensional (IntermediateField.adjoin L ({f} : Set F)) F]
    (heq : ∑ i, Module.finrank (IntermediateField.adjoin (IsLocalRing.ResidueField A)
        ({(R i).residue ⟨f, hf i⟩} : Set (Fb i))) (Fb i)
      = Module.finrank (IntermediateField.adjoin L ({f} : Set F)) F)
    (i₀ : ι) (V : ValuationSubring F)
    (hV : ∀ e : F, e ∈ IntermediateField.adjoin L {f} → (e ∈ V ↔ e ∈ (R i₀).integers)) :
    ∃ j, V = (R j).integers := by
  classical
  by_contra hne
  simp only [not_exists] at hne
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin L ({f} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _

  have hreb : ∀ i, ∃ (_ : Algebra (ResidueField A) (ResidueField (R i).integers))
      (R' : RegularProlongation A F (ResidueField (R i).integers)),
      R'.integers = (R i).integers ∧ ∃ hf' : f ∈ R'.integers,
        Transcendental (ResidueField A) (R'.residue ⟨f, hf'⟩) := fun i =>
    RegularProlongation.exists_of_forall_mem_adjoin_iff_of_isAlgebraic A (R i) f (hf i) (htr i)
      (R i).integers (fun _ _ => Iff.rfl)
  choose inst R' hR'int hf' htr' using hreb

  obtain ⟨instV, RV, hRVint, hfV, htrV⟩ :=
    RegularProlongation.exists_of_forall_mem_adjoin_iff_of_isAlgebraic A (R i₀) f (hf i₀) (htr i₀)
      V hV

  let Fb'' : Option ι → Type _ :=
    fun | none => ResidueField V | some i => ResidueField (R i).integers
  letI hFld'' : ∀ o, Field (Fb'' o) :=
    fun | none => (inferInstance : Field (ResidueField V))
        | some i => (inferInstance : Field (ResidueField (R i).integers))
  letI hAlg'' : ∀ o, Algebra (ResidueField A) (Fb'' o) :=
    fun | none => instV | some i => inst i
  let R'' : ∀ o, RegularProlongation A F (Fb'' o) := fun | none => RV | some i => R' i
  have hR'' : Function.Injective fun o => (R'' o).integers := by
    intro o₁ o₂ h
    match o₁, o₂, h with
    | none, none, _ => rfl
    | none, some i, h => exact absurd (hRVint.symm.trans (h.trans (hR'int i))) (hne i)
    | some i, none, h => exact absurd (hRVint.symm.trans (h.symm.trans (hR'int i))) (hne i)
    | some i, some i', h =>
        exact congrArg some (hR ((hR'int i).symm.trans (h.trans (hR'int i'))))
  have hf'' : ∀ o, f ∈ (R'' o).integers := fun | none => hfV | some i => hf' i
  have htr'' : ∀ o, Transcendental (ResidueField A) ((R'' o).residue ⟨f, hf'' o⟩) :=
    fun | none => htrV | some i => htr' i

  obtain ⟨hFD, hle⟩ :=
    RegularProlongation.sum_finrank_adjoin_residue_le A Fb'' R'' hR'' f hf'' htr''
  rw [Fintype.sum_option] at hle

  have hterm : ∀ i, Module.finrank
        (IntermediateField.adjoin (ResidueField A)
          ({(R'' (some i)).residue ⟨f, hf'' (some i)⟩} : Set (Fb'' (some i)))) (Fb'' (some i))
      = Module.finrank
        (IntermediateField.adjoin (ResidueField A) ({(R i).residue ⟨f, hf i⟩} : Set (Fb i)))
        (Fb i) := by
    intro i
    obtain ⟨e, he⟩ := exists_algEquiv_forall_residue_eq A (R i) (R' i) (hR'int i).symm
    have h := finrank_adjoin_simple_eq_of_algEquiv e ((R i).residue ⟨f, hf i⟩)
    rw [he f (hf i) (hf' i)] at h
    exact h.symm
  rw [show (∑ i, Module.finrank
        (IntermediateField.adjoin (ResidueField A)
          ({(R'' (some i)).residue ⟨f, hf'' (some i)⟩} : Set (Fb'' (some i)))) (Fb'' (some i)))
      = ∑ i, Module.finrank
        (IntermediateField.adjoin (ResidueField A) ({(R i).residue ⟨f, hf i⟩} : Set (Fb i)))
        (Fb i) from Finset.sum_congr rfl fun i _ => hterm i, heq] at hle

  have hFDV : FiniteDimensional
      (IntermediateField.adjoin (ResidueField A)
        ({(R'' none).residue ⟨f, hf'' none⟩} : Set (Fb'' none))) (Fb'' none) := hFD none
  have hpos : 0 < Module.finrank
      (IntermediateField.adjoin (ResidueField A)
        ({(R'' none).residue ⟨f, hf'' none⟩} : Set (Fb'' none))) (Fb'' none) :=
    Module.finrank_pos
  omega
end IntervalsTuran.OriginalProof.Section2
