/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction, adaptations and integration copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

Selected source: TianyiPeng/fermats-last-theorem at
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete sources and exact adaptations are retained in external-audit/adapter-v0.19/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.PlaceFiniteSupport
public import IntervalsTuran.OriginalProof.Section2.PlaceRamificationSum
public import IntervalsTuran.OriginalProof.Section2.PlaceAction
public import Mathlib.Data.Finsupp.SMul
public import Mathlib.RingTheory.Norm.Transitivity

/-! # Principal divisors ascend through the actual finite Galois extension

The ordinary algebra-automorphism action is the restriction of the existing
semilinear action. Its residue equivalence preserves the original constant
algebra, hence divisor degree. The norm then gives degree zero upstairs.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace IntervalsTuran.OriginalProof.Section2.AlgebraicCurve

namespace Place

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

scoped instance algAutPlaceAction : MulAction (F ≃ₐ[K] F) (Place K F) :=
  MulAction.compHom (M := SemilinearAut K F) (Place K F) SemilinearAut.ofAlgAut

@[simp]
theorem algAut_smul_eq (σ : F ≃ₐ[K] F) (v : Place K F) :
    σ • v = SemilinearAut.ofAlgAut σ • v := rfl

theorem ord_algAut_smul (σ : F ≃ₐ[K] F) (v : Place K F) (f : F) :
    (σ • v).ord (σ f) = v.ord f :=
  SemilinearAut.ord_smul (SemilinearAut.ofAlgAut σ) v f

def algAutResidueEquiv (σ : F ≃ₐ[K] F) (v : Place K F) :
    v.ResidueField ≃ₐ[K] (σ • v).ResidueField :=
  AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv
      (SemilinearAut.smulValuationSubringEquiv (SemilinearAut.ofAlgAut σ)
        v.toValuationSubring)) <| fun a => by
    have h : SemilinearAut.smulValuationSubringEquiv (SemilinearAut.ofAlgAut σ)
        v.toValuationSubring (algebraMap K v.toValuationSubring a) =
        algebraMap K (σ • v).toValuationSubring a := by
      apply Subtype.ext
      change σ (algebraMap K F a) = algebraMap K F a
      exact σ.commutes a
    show IsLocalRing.ResidueField.mapEquiv _ (IsLocalRing.residue _ _) = IsLocalRing.residue _ _
    rw [IsLocalRing.ResidueField.mapEquiv_apply, IsLocalRing.ResidueField.map_residue]
    exact congrArg _ h

@[simp]
theorem deg_algAut_smul (σ : F ≃ₐ[K] F) (v : Place K F) : (σ • v).deg = v.deg :=
  ((algAutResidueEquiv σ v).toLinearEquiv.finrank_eq).symm

end Place

open scoped Place

namespace Divisor

variable {K F : Type*} [Field K] [Field F] [Algebra K F]

scoped instance algAutDivisorAction : DistribMulAction (F ≃ₐ[K] F) (Divisor K F) :=
  Finsupp.comapDistribMulAction

theorem smul_def (σ : F ≃ₐ[K] F) (D : Divisor K F) :
    σ • D = Finsupp.mapDomain (σ • ·) D := rfl

@[simp]
theorem smul_single (σ : F ≃ₐ[K] F) (v : Place K F) (n : ℤ) :
    σ • Finsupp.single v n = Finsupp.single (σ • v) n := by
  rw [smul_def, Finsupp.mapDomain_single]

theorem smul_apply_smul (σ : F ≃ₐ[K] F) (D : Divisor K F) (v : Place K F) :
    (σ • D) (σ • v) = D v := by
  rw [smul_def]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective σ) D v

theorem smul_apply (σ : F ≃ₐ[K] F) (D : Divisor K F) (w : Place K F) :
    (σ • D) w = D (σ⁻¹ • w) := by
  have h := smul_apply_smul σ D (σ⁻¹ • w)
  rwa [smul_inv_smul] at h

@[simp]
theorem degree_smul (σ : F ≃ₐ[K] F) (D : Divisor K F) : degree (σ • D) = degree D := by
  induction D using Finsupp.induction with
  | zero => simp
  | single_add v n D _ _ ih =>
      rw [smul_add, map_add, map_add, ih, smul_single, degree_single, degree_single,
        Place.deg_algAut_smul]

end Divisor

open scoped Divisor

namespace GaloisPrincipalDivisors

variable {K F F' : Type*} [Field K] [Field F] [Field F']
  [Algebra K F] [Algebra K F'] [Algebra F F'] [IsScalarTower K F F']
  [FiniteDimensional F F'] [Algebra.IsSeparable F F']

theorem degree_eq_finrank_mul {g : F}
    {D' : Divisor K F'} (hD' : ∀ w : Place K F', D' w = w.ord (algebraMap F F' g))
    {D : Divisor K F} (hD : ∀ v : Place K F, D v = v.ord g) :
    Divisor.degree D' = (Module.finrank F F' : ℤ) * Divisor.degree D := by
  classical
  have hmaps : ∀ w ∈ D'.support, w.restrict F ∈ D.support := by
    intro w hw
    rw [Finsupp.mem_support_iff] at hw ⊢
    intro h0
    apply hw
    rw [hD' w, w.ord_restrict g, hD (w.restrict F)] at *
    rw [h0, mul_zero]
  have happ : ∀ w : Place K F', D' w = (w.ramificationIndex (F := F) : ℤ) * D (w.restrict F) := by
    intro w
    rw [hD' w, w.ord_restrict g, hD]
  rw [Divisor.degree_eq_sum, Divisor.degree_eq_sum,
    ← Finset.sum_fiberwise_of_maps_to hmaps fun w => D' w * (w.deg : ℤ), Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_

  have hfiber : D'.support.filter (fun w => w.restrict F = v) = v.fiberOver F' := by
    ext w
    simp only [Finset.mem_filter, Finsupp.mem_support_iff, Place.mem_fiberOver,
      and_iff_right_iff_imp]
    intro hw
    rw [happ w, hw]
    have he : 0 < w.ramificationIndex (F := F) := w.ramificationIndex_pos (F := F)
    have hv0 : D v ≠ 0 := Finsupp.mem_support_iff.mp hv
    exact mul_ne_zero (by exact_mod_cast he.ne') hv0
  calc
    ∑ w ∈ D'.support with w.restrict F = v, D' w * (w.deg : ℤ)
        = D v * ∑ w ∈ v.fiberOver F',
            (w.ramificationIndex (F := F) : ℤ) * (w.deg : ℤ) := by
          rw [hfiber, Finset.mul_sum]
          refine Finset.sum_congr rfl fun w hw => ?_
          rw [happ w, (Place.mem_fiberOver v).mp hw]
          ring
    _ = D v * ((Module.finrank F F' : ℤ) * (v.deg : ℤ)) := by
          congr 1
          rw [← Place.sum_ramificationIndex_mul_inertiaDeg_fiberOver (K := K) (F' := F') v]
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun w hw => ?_
          have hwr := (Place.mem_fiberOver v).mp hw
          have hdeg := w.deg_restrict_mul_inertiaDeg (F := F)
          rw [hwr] at hdeg
          have hdegZ : (w.deg : ℤ) = (v.deg : ℤ) * (w.inertiaDeg F : ℤ) := by
            exact_mod_cast hdeg.symm
          rw [hdegZ]; ring
    _ = (Module.finrank F F' : ℤ) * (D v * (v.deg : ℤ)) := by ring

theorem Place.ord_prod' {ι : Type*} (v : Place K F') (s : Finset ι)
    (g : ι → F') (hg : ∀ i ∈ s, g i ≠ 0) :
    v.ord (∏ i ∈ s, g i) = ∑ i ∈ s, v.ord (g i) := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons, Finset.sum_cons,
      v.ord_mul (hg i (Finset.mem_cons_self i s))
        (Finset.prod_ne_zero_iff.mpr fun j hj => hg j (Finset.mem_cons_of_mem hj)),
      ih fun j hj => hg j (Finset.mem_cons_of_mem hj)]

omit [Algebra.IsSeparable F F'] in
theorem sum_smul_apply_eq_ord_prod {f : F'} (hf : f ≠ 0)
    {D : Divisor K F'} (hD : ∀ w : Place K F', D w = w.ord f) (w : Place K F') :
    (∑ σ : F' ≃ₐ[F] F', (AlgEquiv.restrictScalars K σ) • D) w
      = w.ord (∏ σ : F' ≃ₐ[F] F', σ f) := by
  classical
  rw [Place.ord_prod' w _ _ (fun σ _ => by simpa using hf), Finset.sum_apply']
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [Divisor.smul_apply, hD]
  have h := Place.ord_algAut_smul (AlgEquiv.restrictScalars K σ)
    ((AlgEquiv.restrictScalars K σ)⁻¹ • w) f
  rw [smul_inv_smul] at h
  exact h.symm

theorem degree_eq_zero_of_isGalois [IsGalois F F'] [HasPrincipalDivisors K F]
    {f : F'} {D : Divisor K F'} (hD : ∀ w : Place K F', D w = w.ord f) :
    Divisor.degree D = 0 := by
  classical
  rcases eq_or_ne f 0 with rfl | hf
  · have : D = 0 := Finsupp.ext fun w => by simpa using hD w
    rw [this, map_zero]
  set D'' : Divisor K F' := ∑ σ : F' ≃ₐ[F] F', (AlgEquiv.restrictScalars K σ) • D with hE
  have hEord : ∀ w : Place K F', D'' w = w.ord (algebraMap F F' (Algebra.norm F f)) := by
    intro w
    rw [hE, sum_smul_apply_eq_ord_prod hf hD w, Algebra.norm_eq_prod_automorphisms F f]
  have hnorm : Algebra.norm F f ≠ 0 := (Algebra.norm_ne_zero_iff (R := F)).mpr hf
  obtain ⟨D₀, hD₀, hD₀deg⟩ := HasPrincipalDivisors.exists_divisor (K := K)
    (Algebra.norm F f) hnorm
  have hEdeg : Divisor.degree D'' = 0 := by
    rw [degree_eq_finrank_mul hEord hD₀, hD₀deg, mul_zero]
  have hEdeg' : Divisor.degree D'' = (Module.finrank F F' : ℤ) * Divisor.degree D := by
    rw [hE, map_sum]
    simp only [Divisor.degree_smul]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    exact_mod_cast (Nat.card_eq_fintype_card (α := F' ≃ₐ[F] F')).symm.trans
      (IsGalois.card_aut_eq_finrank F F')
  have hpos : (0 : ℤ) < (Module.finrank F F' : ℤ) := by
    exact_mod_cast Module.finrank_pos (R := F) (M := F')
  rw [hEdeg] at hEdeg'
  exact (mul_eq_zero.mp hEdeg'.symm).resolve_left hpos.ne'

/-- Finite support and the Galois norm supply the complete principal-divisor property. -/
theorem hasPrincipalDivisors_of_isGalois [IsGalois F F'] [HasPrincipalDivisors K F] :
    HasPrincipalDivisors K F' := by
  refine ⟨fun f hf => ?_⟩
  have hfinite : {w : Place K F' | w.ord f ≠ 0}.Finite :=
    finite_setOf_ord_ne_zero_of_finiteDimensional (F := F)
      (fun g _ => finite_setOf_ord_ne_zero_of_hasPrincipalDivisors g) hf
  refine ⟨divisorOfFiniteSupport f hfinite, fun _ => rfl, ?_⟩
  exact degree_eq_zero_of_isGalois (F := F) (fun _ => rfl)

end GaloisPrincipalDivisors

end IntervalsTuran.OriginalProof.Section2.AlgebraicCurve
