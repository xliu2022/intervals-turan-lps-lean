/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.
Source: TianyiPeng/fermats-last-theorem,
9e5f05a13048588eeef806e16f4cb2161801bc8a.
Complete supplier sources retained under verification/resume-work/torsion/reduction-upstream/.
-/
module

public import IntervalsTuran.OriginalProof.Section2.RegularProlongationPolynomial

@[expose] public section
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace IntervalsTuran.OriginalProof.Section2
open AlgebraicCurve

section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open AlgebraicCurve IsLocalRing Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

theorem AlgebraicCurve.RegularProlongation.coe_minpoly_adjoin_coeff_mem_integers
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : RegularProlongation A F Fbar)
    (x : R.integers) (hx : Transcendental (IsLocalRing.ResidueField A) (R.residue x))
    (f : F) (hint : IsIntegral (Algebra.adjoin L ({(x : F)} : Set F)) f)
    (h₃ : ∀ V : ValuationSubring F,
      (∀ e : F, e ∈ IntermediateField.adjoin L {(x : F)} → (e ∈ V ↔ e ∈ R.integers)) → f ∈ V)
    (j : ℕ) :
    (((minpoly (Algebra.adjoin L ({(x : F)} : Set F)) f).coeff j :
      Algebra.adjoin L ({(x : F)} : Set F)) : F) ∈ R.integers := by
  classical

  have hxL : Transcendental L (x : F) :=
    RegularProlongation.transcendental_of_residue_transcendental A R x hx

  haveI hIC : IsIntegrallyClosed (Algebra.adjoin L ({(x : F)} : Set F)) :=
    Subalgebra.isIntegrallyClosed_adjoin_singleton_of_transcendental (x : F) hxL

  have hfV : ∀ V : ValuationSubring F,
      (∀ e ∈ (IntermediateField.adjoin L {(x : F)}).toSubfield, e ∈ R.integers → e ∈ V) →
      f ∈ V := by
    intro V hKV
    exact ValuationSubring.mem_of_forall_mem_iff_of_subset
      (IntermediateField.adjoin L {(x : F)}).toSubfield R.integers V hKV f
      (fun V' hV' => h₃ V' (fun e he => hV' e he))

  set S : Subring F :=
    (IntermediateField.adjoin L {(x : F)}).toSubfield.toSubring ⊓ R.integers.toSubring with hS
  have hfintS : IsIntegral S f := by
    have hmem : f ∈ (integralClosure (Subring.closure (S : Set F)) F).toSubring := by
      rw [← iInf_valuationSubring_superset]
      simp only [Subring.mem_iInf]
      rintro ⟨V, hSV⟩
      refine hfV V (fun e heK heO => ?_)
      exact hSV (Subring.mem_inf.mpr ⟨heK, heO⟩)
    have hclS : Subring.closure (S : Set F) = S := Subring.closure_eq S
    exact hclS ▸ hmem

  set W : ValuationSubring (IntermediateField.adjoin L {(x : F)}) :=
    R.integers.comap (IntermediateField.adjoin L {(x : F)}).toSubfield.subtype with hW
  letI algWF : Algebra (↥W) F :=
    RingHom.toAlgebra ((IntermediateField.adjoin L {(x : F)}).toSubfield.subtype.comp W.subtype)
  letI towWKF : IsScalarTower (↥W) (↥(IntermediateField.adjoin L {(x : F)})) F :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let φSW : S →+* W :=
    { toFun := fun e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hfintW : IsIntegral W f := by
    refine hfintS.map_of_comp_eq φSW (RingHom.id F) ?_
    ext e; rfl

  have hKcoeff : ∀ i, ((minpoly (IntermediateField.adjoin L {(x : F)}) f).coeff i : F)
      ∈ R.integers := by
    intro i
    have heq : minpoly (IntermediateField.adjoin L {(x : F)}) f =
        (minpoly W f).map (algebraMap W (IntermediateField.adjoin L {(x : F)})) :=
      minpoly.isIntegrallyClosed_eq_field_fractions' _ hfintW
    rw [heq, Polynomial.coeff_map]
    exact ((minpoly W f).coeff i).2

  have hqK : minpoly (IntermediateField.adjoin L {(x : F)}) f =
      (minpoly (Algebra.adjoin L ({(x : F)} : Set F)) f).map
        (algebraMap (Algebra.adjoin L ({(x : F)} : Set F))
          (IntermediateField.adjoin L {(x : F)})) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' _ hint
  have hcoe : (((minpoly (Algebra.adjoin L ({(x : F)} : Set F)) f).coeff j :
      Algebra.adjoin L ({(x : F)} : Set F)) : F) =
      ((minpoly (IntermediateField.adjoin L {(x : F)}) f).coeff j : F) := by
    rw [hqK, Polynomial.coeff_map]
    rfl
  rw [hcoe]
  exact hKcoeff j

end

section

set_option autoImplicit false
set_option maxHeartbeats 8000000

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

theorem _root_.Polynomial.natDegree_aeval_symm_minpoly_adjoin_coeff_le_of_transcendental
    {L : Type*} [Field L] {F : Type*} [Field F] [Algebra L F]
    (x : F) (hxL : Transcendental L x) (hx0 : x ≠ 0)
    (f : F) (hint : IsIntegral (Algebra.adjoin L ({x} : Set F)) f) (m : ℕ)
    (h₂ : ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → x ∉ V →
      f * (x ^ m)⁻¹ ∈ V)
    (j : ℕ) (c : Polynomial L)
    (hc : Polynomial.aeval x c =
      (((minpoly (Algebra.adjoin L ({x} : Set F)) f).coeff j :
        Algebra.adjoin L ({x} : Set F)) : F)) :
    c.natDegree ≤ ((minpoly (Algebra.adjoin L ({x} : Set F)) f).natDegree - j) * m := by
  classical

  set q : Polynomial (Algebra.adjoin L ({x} : Set F)) :=
    minpoly (Algebra.adjoin L ({x} : Set F)) f with hq
  set d : ℕ := q.natDegree with hd
  set n : ℕ := (d - j) * m with hn
  set y : F := x⁻¹ with hy
  have hy0 : y ≠ 0 := inv_ne_zero hx0
  have hyL : Transcendental L y := by
    intro ⟨p, hp0, hpy⟩
    refine hxL ⟨p.reflect p.natDegree, fun h => hp0 (Polynomial.reflect_eq_zero_iff.mp h), ?_⟩
    haveI : Invertible y := invertibleOfNonzero hy0
    rw [Polynomial.aeval_def, show x = ⅟y by rw [invOf_eq_inv, hy, inv_inv],
      Polynomial.eval₂_reflect_eq_zero_iff (algebraMap L F) y p.natDegree p (le_refl _),
      ← Polynomial.aeval_def]
    exact hpy
  set g : F := f * (x ^ m)⁻¹ with hg

  haveI hICx : IsIntegrallyClosed (Algebra.adjoin L ({x} : Set F)) :=
    Subalgebra.isIntegrallyClosed_adjoin_singleton_of_transcendental x hxL
  haveI hICy : IsIntegrallyClosed (Algebra.adjoin L ({y} : Set F)) :=
    Subalgebra.isIntegrallyClosed_adjoin_singleton_of_transcendental y hyL

  have hfallV : ∀ V : ValuationSubring F,
      (Algebra.adjoin L ({x} : Set F) : Set F) ⊆ (V : Set F) → f ∈ V := by
    intro V hLxV
    have hiInf := iInf_valuationSubring_superset (K := F)
      (s := ((Algebra.adjoin L ({x} : Set F)).toSubring : Set F))
    rw [Subring.closure_eq] at hiInf
    have hfmem : f ∈ (integralClosure
        (Algebra.adjoin L ({x} : Set F)).toSubring F).toSubring := hint
    rw [← hiInf] at hfmem
    exact (Subring.mem_iInf.mp hfmem) ⟨V, hLxV⟩

  have hgint : IsIntegral (Algebra.adjoin L ({y} : Set F)) g := by
    set s : Set F := Set.range (algebraMap L F) ∪ {y} with hsdef
    have hmem : g ∈ (integralClosure (Subring.closure s) F).toSubring := by
      rw [← iInf_valuationSubring_superset]
      simp only [Subring.mem_iInf]
      rintro ⟨V, hsV⟩
      have hLV : ∀ a : L, algebraMap L F a ∈ V := fun a => hsV (Or.inl ⟨a, rfl⟩)
      have hyV : y ∈ V := hsV (Or.inr rfl)
      by_cases hxV : x ∈ V
      · have hLxV : (Algebra.adjoin L ({x} : Set F) : Set F) ⊆ (V : Set F) := by
          show ((Algebra.adjoin L ({x} : Set F)).toSubring : Set F) ⊆ (V : Set F)
          rw [← (Algebra.adjoin_eq_ring_closure ({x} : Set F)).symm]
          exact Subring.closure_le.mpr (Set.union_subset
            (Set.range_subset_iff.mpr hLV) (Set.singleton_subset_iff.mpr hxV))
        have hfV : f ∈ V := hfallV V hLxV
        have hxmV : (x ^ m)⁻¹ ∈ V := by
          rw [← inv_pow, ← hy]; exact pow_mem hyV m
        exact mul_mem hfV hxmV
      · exact h₂ V hLV hxV
    have hcls : Subring.closure s = (Algebra.adjoin L ({y} : Set F)).toSubring :=
      (Algebra.adjoin_eq_ring_closure _).symm
    refine (hmem : IsIntegral (Subring.closure s) g).map_of_comp_eq
      (Subring.inclusion hcls.le) (RingHom.id F) ?_
    ext a; exact (Subring.coe_inclusion hcls.le a).symm

  have hxK : x ∈ IntermediateField.adjoin L ({y} : Set F) := by
    rw [show x = y⁻¹ from (inv_inv x).symm ▸ congrArg Inv.inv hy.symm]
    exact inv_mem (IntermediateField.mem_adjoin_simple_self L y)
  have hyKx : y ∈ IntermediateField.adjoin L ({x} : Set F) := by
    rw [hy]; exact inv_mem (IntermediateField.mem_adjoin_simple_self L x)
  have hKeq : IntermediateField.adjoin L ({x} : Set F) = IntermediateField.adjoin L ({y} : Set F) :=
    le_antisymm
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hxK))
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hyKx))

  have hmpgLy : ∀ i, ((minpoly (IntermediateField.adjoin L ({y} : Set F)) g).coeff i : F) ∈
      Algebra.adjoin L ({y} : Set F) := by
    intro i
    have heq := minpoly.isIntegrallyClosed_eq_field_fractions'
      (R := Algebra.adjoin L ({y} : Set F)) (IntermediateField.adjoin L ({y} : Set F)) hgint
    rw [heq, Polynomial.coeff_map]
    exact ((minpoly (Algebra.adjoin L ({y} : Set F)) g).coeff i).2

  have hmpfq : minpoly (IntermediateField.adjoin L ({x} : Set F)) f =
      q.map (algebraMap (Algebra.adjoin L ({x} : Set F))
        (IntermediateField.adjoin L ({x} : Set F))) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' _ hint
  have hmpfd : (minpoly (IntermediateField.adjoin L ({x} : Set F)) f).natDegree = d := by
    rw [hmpfq, (minpoly.monic hint).natDegree_map, hd]

  have hxKmem : x ∈ IntermediateField.adjoin L ({x} : Set F) :=
    IntermediateField.mem_adjoin_simple_self L x
  set xK : IntermediateField.adjoin L ({x} : Set F) := ⟨x, hxKmem⟩ with hxK
  have hxK0 : xK ≠ 0 := fun h => hx0 (congrArg Subtype.val h)

  have hgsmul : g = (xK ^ m)⁻¹ • f := by
    rw [hg, Algebra.smul_def, map_inv₀, map_pow, mul_comm]
    rfl

  have hfintK : IsIntegral (IntermediateField.adjoin L ({x} : Set F)) f := hint.tower_top

  set_option synthInstance.maxHeartbeats 800000 in
  have hmpg_scale : minpoly (IntermediateField.adjoin L ({x} : Set F)) g =
      (minpoly (IntermediateField.adjoin L ({x} : Set F)) f).scaleRoots ((xK ^ m)⁻¹) := by
    rw [hgsmul]
    exact IsIntegrallyClosed.minpoly_smul (inv_ne_zero (pow_ne_zero m hxK0)) hfintK

  have hcoefj : (minpoly (IntermediateField.adjoin L ({x} : Set F)) g).coeff j =
      (minpoly (IntermediateField.adjoin L ({x} : Set F)) f).coeff j * ((xK ^ m)⁻¹) ^ (d - j) := by
    rw [hmpg_scale, Polynomial.coeff_scaleRoots, hmpfd]

  have hcoefF : ((minpoly (IntermediateField.adjoin L ({x} : Set F)) g).coeff j : F) =
      ((q.coeff j : Algebra.adjoin L ({x} : Set F)) : F) * (x ^ n)⁻¹ := by
    have hcast1 : ((minpoly (IntermediateField.adjoin L ({x} : Set F)) f).coeff j : F) =
        ((q.coeff j : Algebra.adjoin L ({x} : Set F)) : F) := by
      rw [hmpfq, Polynomial.coeff_map]; rfl
    have hcast2 : (((xK ^ m)⁻¹ ^ (d - j) :
        IntermediateField.adjoin L ({x} : Set F)) : F) = (x ^ n)⁻¹ := by
      push_cast
      rw [show ((xK : IntermediateField.adjoin L ({x} : Set F)) : F) = x from rfl,
        ← inv_pow, ← pow_mul, hn, mul_comm m (d - j), inv_pow]
    calc ((minpoly (IntermediateField.adjoin L ({x} : Set F)) g).coeff j : F)
        = ((minpoly (IntermediateField.adjoin L ({x} : Set F)) f).coeff j : F) *
            (((xK ^ m)⁻¹ ^ (d - j) : IntermediateField.adjoin L ({x} : Set F)) : F) := by
          rw [hcoefj]; push_cast; ring
      _ = ((q.coeff j : Algebra.adjoin L ({x} : Set F)) : F) * (x ^ n)⁻¹ := by
          rw [hcast1, hcast2]

  have hkey : ((q.coeff j : Algebra.adjoin L ({x} : Set F)) : F) * (x ^ n)⁻¹ ∈
      Algebra.adjoin L ({y} : Set F) := by
    rw [← hcoefF, hKeq]
    exact hmpgLy j

  rw [← hc] at hkey
  have hy2 : ({x⁻¹} : Set F) = {y} := by rw [hy]
  rw [← hy2] at hkey
  exact Polynomial.natDegree_le_of_aeval_mul_inv_pow_mem_adjoin_inv x hxL hx0 c n hkey

end

section

set_option autoImplicit false
set_option maxHeartbeats 4000000

open AlgebraicCurve IsLocalRing Polynomial

theorem AlgebraicCurve.RegularProlongation.exists_monic_coeff_natDegree_le_of_forall_valuationSubring
    {L : Type*} [Field L] (A : ValuationSubring L)
    {F : Type*} [Field F] [Algebra L F]
    {Fbar : Type*} [Field Fbar] [Algebra (IsLocalRing.ResidueField A) Fbar]
    (R : RegularProlongation A F Fbar)
    (x : R.integers) (hx : Transcendental (IsLocalRing.ResidueField A) (R.residue x))
    (f : F) (m : ℕ)
    (h₁ : ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → (x : F) ∈ V → f ∈ V)
    (h₂ : ∀ V : ValuationSubring F, (∀ a : L, algebraMap L F a ∈ V) → (x : F) ∉ V →
      f * ((x : F) ^ m)⁻¹ ∈ V)
    (h₃ : ∀ V : ValuationSubring F,
      (∀ e : F, e ∈ IntermediateField.adjoin L {(x : F)} → (e ∈ V ↔ e ∈ R.integers)) → f ∈ V) :
    ∃ p : Polynomial (Polynomial A), p.Monic ∧
      (∀ j, (p.coeff j).natDegree ≤ (p.natDegree - j) * m) ∧
      p.eval₂ (Polynomial.eval₂RingHom ((algebraMap L F).comp A.subtype) (x : F)) f = 0 := by
  classical

  have hxL : Transcendental L (x : F) :=
    RegularProlongation.transcendental_of_residue_transcendental A R x hx

  have hint : IsIntegral (Algebra.adjoin L ({(x : F)} : Set F)) f := by
    set s : Set F := Set.range (algebraMap L F) ∪ {(x : F)} with hs
    have h := iInf_valuationSubring_superset (s := s)
    have hmem : f ∈ (integralClosure (Subring.closure s) F).toSubring := by
      rw [← h]
      simp only [Subring.mem_iInf]
      rintro ⟨V, hV⟩
      exact h₁ V (fun c => hV (Or.inl ⟨c, rfl⟩)) (hV (Or.inr rfl))
    have hint0 : IsIntegral (Subring.closure s) f := hmem
    have hcl : Subring.closure s = (Algebra.adjoin L ({(x : F)} : Set F)).toSubring :=
      (Algebra.adjoin_eq_ring_closure _).symm

    refine hint0.map_of_comp_eq (Subring.inclusion hcl.le) (RingHom.id F) ?_
    ext a
    exact (Subring.coe_inclusion hcl.le a).symm

  set LxA : Subalgebra L F := Algebra.adjoin L ({(x : F)} : Set F) with hLxA
  set q : Polynomial LxA := minpoly LxA f with hq
  have hqmon : q.Monic := minpoly.monic hint
  have hqf : Polynomial.aeval f q = 0 := minpoly.aeval LxA f
  set d := q.natDegree with hd

  have hrange : (Polynomial.aeval (R := L) (x : F)).range = LxA :=
    (Algebra.adjoin_singleton_eq_range_aeval L (x : F)).symm
  have hinj : Function.Injective (Polynomial.aeval (R := L) (x : F)) :=
    transcendental_iff_injective.mp hxL
  let e : Polynomial L ≃ₐ[L] LxA :=
    (AlgEquiv.ofInjective (Polynomial.aeval (R := L) (x : F)) hinj).trans
      (Subalgebra.equivOfEq _ _ hrange)
  have he : ∀ a : LxA, (Polynomial.aeval (x : F)) (e.symm a) = (a : F) := by
    intro a
    have happ := (AlgEquiv.ofInjective (Polynomial.aeval (R := L) (x : F)) hinj).apply_symm_apply
      ((Subalgebra.equivOfEq _ _ hrange).symm a)
    exact congrArg Subtype.val happ
  have he1 : e.symm 1 = 1 := map_one e.symm
  have he0 : e.symm 0 = 0 := map_zero e.symm

  have hx0 : (x : F) ≠ 0 := by
    intro h0
    apply hx
    have : x = (0 : R.integers) := Subtype.ext h0
    rw [this, map_zero]
    exact isAlgebraic_zero

  have hcA : ∀ j i, (e.symm (q.coeff j)).coeff i ∈ A := by
    intro j i
    refine AlgebraicCurve.RegularProlongation.coeff_mem_of_aeval_mem_integers A R x hx
      (e.symm (q.coeff j)) ?_ i
    rw [he (q.coeff j)]
    exact AlgebraicCurve.RegularProlongation.coe_minpoly_adjoin_coeff_mem_integers
      A R x hx f hint h₃ j
  have hcdeg : ∀ j, (e.symm (q.coeff j)).natDegree ≤ (d - j) * m := by
    intro j
    exact Polynomial.natDegree_aeval_symm_minpoly_adjoin_coeff_le_of_transcendental
      (x : F) hxL hx0 f hint m h₂ j (e.symm (q.coeff j)) (he (q.coeff j))

  let lift : ℕ → Polynomial A := fun j =>
    (e.symm (q.coeff j)).support.sum fun i =>
      Polynomial.C ⟨(e.symm (q.coeff j)).coeff i, hcA j i⟩ * Polynomial.X ^ i
  have hlift : ∀ j, (lift j).map A.subtype = e.symm (q.coeff j) := by
    intro j
    ext i
    simp only [lift, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.finset_sum_coeff,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq _ i]
    by_cases hi : i ∈ (e.symm (q.coeff j)).support
    · simp [hi]
    · simp [hi, Polynomial.notMem_support_iff.mp hi]

  let p : Polynomial (Polynomial A) :=
    q.support.sum fun j => Polynomial.C (lift j) * Polynomial.X ^ j
  have hpcoeff : ∀ j, p.coeff j = if j ∈ q.support then lift j else 0 := by
    intro j
    simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
    exact Finset.sum_ite_eq _ j _

  have hdsupp : d ∈ q.support := by
    rw [Polynomial.mem_support_iff, hd]
    exact hqmon.coeff_natDegree.symm ▸ one_ne_zero
  have hpd : p.coeff d = 1 := by
    rw [hpcoeff, if_pos hdsupp]
    have hqd : q.coeff d = 1 := hqmon.coeff_natDegree
    have : e.symm (q.coeff d) = 1 := by rw [hqd]; exact he1

    have hmap : (lift d).map A.subtype = 1 := by rw [hlift, this]
    have hAinj : Function.Injective (Polynomial.map (A.subtype : A →+* L)) :=
      Polynomial.map_injective _ Subtype.val_injective
    exact hAinj (by rw [hmap, Polynomial.map_one])
  have hpdeg : p.natDegree = d := by
    apply le_antisymm
    · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j hj => ?_)
      calc (Polynomial.C (lift j) * Polynomial.X ^ j).natDegree
          ≤ 0 + j := by
            refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
            simp [Polynomial.natDegree_X_pow]
        _ = j := zero_add j
        _ ≤ d := Polynomial.le_natDegree_of_mem_supp j hj
    · exact Polynomial.le_natDegree_of_ne_zero (hpd ▸ one_ne_zero)
  have hpmon : p.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hpdeg]; exact hpd
  refine ⟨p, hpmon, ?_, ?_⟩
  ·
    intro j
    rw [hpdeg, hpcoeff]
    split_ifs with hj
    ·
      have : (lift j).natDegree = (e.symm (q.coeff j)).natDegree := by
        rw [← hlift j]
        exact (Polynomial.natDegree_map_eq_of_injective Subtype.val_injective _).symm
      rw [this]; exact hcdeg j
    · simp
  ·

    have hinner : ∀ j, Polynomial.eval₂RingHom
        ((algebraMap L F).comp A.subtype) (x : F) (lift j) = (q.coeff j : F) := by
      intro j
      show Polynomial.eval₂ ((algebraMap L F).comp A.subtype) (x : F) (lift j) = (q.coeff j : F)
      rw [← Polynomial.eval₂_map, ← Polynomial.aeval_def, hlift j, he (q.coeff j)]
    calc p.eval₂ (Polynomial.eval₂RingHom ((algebraMap L F).comp A.subtype) (x : F)) f
        = q.support.sum (fun j =>
            Polynomial.eval₂RingHom ((algebraMap L F).comp A.subtype) (x : F) (lift j)
              * f ^ j) := by
          simp only [p, Polynomial.eval₂_finset_sum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
            Polynomial.eval₂_pow, Polynomial.eval₂_X]
      _ = q.support.sum (fun j => (q.coeff j : F) * f ^ j) := by
          exact Finset.sum_congr rfl (fun j _ => by rw [hinner j])
      _ = Polynomial.aeval f q := by
          rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range,
            ← Finset.sum_subset (Polynomial.supp_subset_range_natDegree_succ (p := q))]
          · rfl
          · intro j _ hj
            rw [Polynomial.notMem_support_iff.mp hj]
            simp
      _ = 0 := hqf

end

end IntervalsTuran.OriginalProof.Section2

end
