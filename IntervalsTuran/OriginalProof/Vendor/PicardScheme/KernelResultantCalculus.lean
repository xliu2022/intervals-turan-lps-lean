/-
Complete endomorphism, kernel-point, and homogeneous-polynomial calculus extracted
from the pinned supplier S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.lean.
No Picard representability or kernel count is assumed to have been discharged here.
See verification/resume-work/arithmetic/picard-kernel-calculus-source.json.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_JacJ1Iface
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_RelativeGroupLawEndDegree
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util
public import IntervalsTuran.OriginalProof.Section2.PolynomialResultantReconstruction

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000
namespace P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra GoodReductionJacobian

universe u v

namespace P2mDfrsepQ

section EndCalculus

variable {K : Type u} [Field K] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of K)}

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

def IsHom (L : RelativeGroupLaw K f) (β : SchemeHomOver f f) : Prop :=
  ∀ {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) (x y : SchemeHomOver t f),
    (L.mul t x y) ⊚ β = L.mul t (x ⊚ β) (y ⊚ β)

theorem isHom_id (L : RelativeGroupLaw K f) : IsHom L (schemeHomOverId f) := by
  intro T t x y
  simp

theorem IsHom.comp {L : RelativeGroupLaw K f} {β γ : SchemeHomOver f f} (hβ : IsHom L β) (hγ : IsHom L γ) :
    IsHom L (β ⊚ γ) := by
  intro T t x y
  rw [← schemeHomOverComp_assoc, hβ, hγ, schemeHomOverComp_assoc, schemeHomOverComp_assoc]

theorem compT_mul (L : RelativeGroupLaw K f) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    (z : SchemeHomOver t f) (β γ : SchemeHomOver f f) :
    z ⊚ (L.mul f β γ) = L.mul t (z ⊚ β) (z ⊚ γ) := by
  have h := L.mul_natural f t z.1 z.2 β γ
  have e : ∀ δ : SchemeHomOver f f, GoodReductionJacobian.schemeHomOverComp z.1 z.2 δ = z ⊚ δ :=
    fun δ => Subtype.ext rfl
  rw [e, e, e] at h
  exact h

theorem compT_one (L : RelativeGroupLaw K f) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    (z : SchemeHomOver t f) : z ⊚ (L.one f) = L.one t := by
  have h := L.one_natural f t z.1 z.2
  have e : GoodReductionJacobian.schemeHomOverComp z.1 z.2 (L.one f) = z ⊚ (L.one f) := Subtype.ext rfl
  rw [e] at h
  exact h

theorem compT_inv (L : RelativeGroupLaw K f) {T : Scheme.{u}} {t : T ⟶ Spec (CommRingCat.of K)}
    (z : SchemeHomOver t f) (β : SchemeHomOver f f) : z ⊚ (L.inv f β) = L.inv t (z ⊚ β) := by
  letI := L.pointGroup t
  have h1 : (z ⊚ (L.inv f β)) * (z ⊚ β) = 1 := by
    change L.mul t (z ⊚ (L.inv f β)) (z ⊚ β) = L.one t
    rw [← compT_mul, L.inv_mul_cancel, compT_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem IsHom.one {L : RelativeGroupLaw K f} {β : SchemeHomOver f f} (hβ : IsHom L β)
    {T : Scheme.{u}} (t : T ⟶ Spec (CommRingCat.of K)) : (L.one t) ⊚ β = L.one t := by
  letI := L.pointGroup t
  have h : (L.one t ⊚ β) * (L.one t ⊚ β) = L.one t ⊚ β := by
    change L.mul t (L.one t ⊚ β) (L.one t ⊚ β) = L.one t ⊚ β
    rw [← hβ, L.one_mul]
  exact mul_eq_left.mp h

variable (L : RelativeGroupLaw K f) (hc : L.IsCommutative)

def homSubgroup : letI := L.pointCommGroup hc f; Subgroup (SchemeHomOver f f) :=
  letI := L.pointCommGroup hc f
  { carrier := {β | IsHom L β}
    mul_mem' := by
      intro β γ hβ hγ T t x y
      change (L.mul t x y) ⊚ (L.mul f β γ) = L.mul t (x ⊚ L.mul f β γ) (y ⊚ L.mul f β γ)
      rw [compT_mul, compT_mul, compT_mul, hβ, hγ]
      letI := L.pointCommGroup hc t
      change (x ⊚ β * (y ⊚ β)) * (x ⊚ γ * (y ⊚ γ)) = (x ⊚ β * (x ⊚ γ)) * (y ⊚ β * (y ⊚ γ))
      exact mul_mul_mul_comm _ _ _ _
    one_mem' := by
      intro T t x y
      change (L.mul t x y) ⊚ (L.one f) = L.mul t (x ⊚ L.one f) (y ⊚ L.one f)
      rw [compT_one, compT_one, compT_one, L.one_mul]
    inv_mem' := by
      intro β hβ T t x y
      change (L.mul t x y) ⊚ (L.inv f β) = L.mul t (x ⊚ L.inv f β) (y ⊚ L.inv f β)
      letI := L.pointCommGroup hc t
      rw [compT_inv, compT_inv, compT_inv, hβ]
      change (x ⊚ β * (y ⊚ β))⁻¹ = (x ⊚ β)⁻¹ * (y ⊚ β)⁻¹
      rw [mul_inv] }

def EndR : Type u := Additive (homSubgroup L hc)

scoped instance : AddCommGroup (EndR L hc) := inferInstanceAs (AddCommGroup (Additive (homSubgroup L hc)))

def EndR.val (x : EndR L hc) : SchemeHomOver f f := ((Additive.toMul x : homSubgroup L hc) : SchemeHomOver f f)

theorem EndR.isHom (x : EndR L hc) : IsHom L (EndR.val L hc x) := (Additive.toMul x : homSubgroup L hc).2

theorem EndR.ext {x y : EndR L hc} (h : EndR.val L hc x = EndR.val L hc y) : x = y :=
  Additive.toMul.injective (Subtype.ext h)

def EndR.mk (β : SchemeHomOver f f) (hβ : IsHom L β) : EndR L hc := Additive.ofMul ⟨β, hβ⟩

@[scoped simp] theorem EndR.val_mk (β : SchemeHomOver f f) (hβ : IsHom L β) : EndR.val L hc (EndR.mk L hc β hβ) = β := rfl

p2m_reactivate "P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.EndR"
theorem EndR.val_add (x y : EndR L hc) : EndR.val L hc (x + y) = L.mul f (EndR.val L hc x) (EndR.val L hc y) := rfl

theorem EndR.val_zero : EndR.val L hc (0 : EndR L hc) = L.one f := rfl

scoped instance : Ring (EndR L hc) :=
  { (inferInstance : AddCommGroup (EndR L hc)) with
    mul := fun x y => EndR.mk L hc (EndR.val L hc x ⊚ EndR.val L hc y)
      (IsHom.comp (EndR.isHom L hc x) (EndR.isHom L hc y))
    one := EndR.mk L hc (schemeHomOverId f) (isHom_id L)
    mul_assoc := fun x y z => EndR.ext L hc (schemeHomOverComp_assoc _ _ _)
    one_mul := fun x => EndR.ext L hc (schemeHomOverComp_id_left _)
    mul_one := fun x => EndR.ext L hc (schemeHomOverComp_id_right _)
    left_distrib := fun x y z => EndR.ext L hc (by
      show EndR.val L hc x ⊚ L.mul f (EndR.val L hc y) (EndR.val L hc z) =
        L.mul f (EndR.val L hc x ⊚ EndR.val L hc y) (EndR.val L hc x ⊚ EndR.val L hc z)
      exact compT_mul L _ _ _)
    right_distrib := fun x y z => EndR.ext L hc (by
      show L.mul f (EndR.val L hc x) (EndR.val L hc y) ⊚ EndR.val L hc z =
        L.mul f (EndR.val L hc x ⊚ EndR.val L hc z) (EndR.val L hc y ⊚ EndR.val L hc z)
      exact EndR.isHom L hc z f _ _)
    zero_mul := fun x => EndR.ext L hc (by
      show L.one f ⊚ EndR.val L hc x = L.one f
      exact IsHom.one (EndR.isHom L hc x) f)
    mul_zero := fun x => EndR.ext L hc (by
      show EndR.val L hc x ⊚ L.one f = L.one f
      exact compT_one L _) }

theorem EndR.val_mul (x y : EndR L hc) : EndR.val L hc (x * y) = EndR.val L hc x ⊚ EndR.val L hc y := rfl

theorem EndR.val_one : EndR.val L hc (1 : EndR L hc) = schemeHomOverId f := rfl

theorem EndR.val_pow (x : EndR L hc) (i : ℕ) : EndR.val L hc (x ^ i) = schemeHomOverNpow (EndR.val L hc x) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ, EndR.val_mul, ih, schemeHomOverNpow_succ]

theorem EndR.val_neg (x : EndR L hc) : EndR.val L hc (-x) = L.inv f (EndR.val L hc x) := rfl

theorem EndR.val_nsmul (k : ℕ) (x : EndR L hc) :
    EndR.val L hc (k • x) = (letI := L.pointCommGroup hc f; EndR.val L hc x ^ k) := by
  letI := L.pointCommGroup hc f
  induction k with
  | zero => rw [zero_nsmul, pow_zero]; rfl
  | succ k ih => rw [succ_nsmul, EndR.val_add, ih, pow_succ]; rfl

theorem EndR.val_zsmul (n : ℤ) (x : EndR L hc) :
    EndR.val L hc (n • x) = (letI := L.pointCommGroup hc f; EndR.val L hc x ^ n) := by
  letI := L.pointCommGroup hc f
  cases n with
  | ofNat k => rw [Int.ofNat_eq_natCast, natCast_zsmul, zpow_natCast, EndR.val_nsmul]
  | negSucc k => rw [negSucc_zsmul, zpow_negSucc, EndR.val_neg, EndR.val_nsmul]; rfl

theorem EndR.val_sum {ι : Type*} (s : Finset ι) (x : ι → EndR L hc) :
    EndR.val L hc (∑ i ∈ s, x i) = (letI := L.pointCommGroup hc f; ∏ i ∈ s, EndR.val L hc (x i)) := by
  letI := L.pointCommGroup hc f
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.prod_empty]; rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, EndR.val_add, ih]; rfl

theorem EndR.val_aeval (π : SchemeHomOver f f) (hπ : IsHom L π) (G : Polynomial ℤ) :
    EndR.val L hc (Polynomial.aeval (EndR.mk L hc π hπ) G) = L.endAeval hc π G := by
  letI := L.pointCommGroup hc f
  rw [Polynomial.aeval_eq_sum_range, EndR.val_sum]
  unfold RelativeGroupLaw.endAeval
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [EndR.val_zsmul, EndR.val_pow, EndR.val_mk]

theorem isHom_endAeval (π : SchemeHomOver f f) (hπ : IsHom L π) (G : Polynomial ℤ) : IsHom L (L.endAeval hc π G) := by
  rw [← EndR.val_aeval L hc π hπ G]
  exact EndR.isHom L hc _

theorem endAeval_mul (π : SchemeHomOver f f) (hπ : IsHom L π) (G H : Polynomial ℤ) :
    L.endAeval hc π (G * H) = L.endAeval hc π G ⊚ L.endAeval hc π H := by
  rw [← EndR.val_aeval L hc π hπ, ← EndR.val_aeval L hc π hπ, ← EndR.val_aeval L hc π hπ, map_mul, EndR.val_mul]

theorem endAeval_one (π : SchemeHomOver f f) (hπ : IsHom L π) : L.endAeval hc π 1 = schemeHomOverId f := by
  rw [← EndR.val_aeval L hc π hπ, map_one, EndR.val_one]

end EndCalculus
p2m_reactivate "P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.EndR"

section Induces

variable {K : Type u} [Field K] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of K)}

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

variable (L : RelativeGroupLaw K f)
variable {A : Type v} [AddCommGroup A] (pts : A ≃ SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f)

def Induces (β : SchemeHomOver f f) (U : A → A) : Prop := ∀ x : A, pts (U x) = (pts x) ⊚ β

def kerPts (β : SchemeHomOver f f) : Type u :=
  {x : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) f // x ⊚ β = L.one _}

omit L in
theorem Induces.iterate {π : SchemeHomOver f f} {U : A → A} (hπ : Induces pts π U) (i : ℕ) :
    Induces pts (schemeHomOverNpow π i) (U^[i]) := by
  induction i with
  | zero => intro x; simp
  | succ i ih =>
    intro x
    rw [Function.iterate_succ_apply', hπ, ih, schemeHomOverNpow_succ, schemeHomOverComp_assoc]

variable (hadd : ∀ x y : A, pts (x + y) = L.mul (𝟙 (Spec (CommRingCat.of K))) (pts x) (pts y))
include hadd

theorem pts_zero : pts 0 = L.one _ := by
  letI := L.pointGroup (𝟙 (Spec (CommRingCat.of K)))
  have h : pts 0 * pts 0 = pts 0 := by
    change L.mul _ (pts 0) (pts 0) = pts 0
    rw [← hadd, add_zero]
  exact mul_eq_left.mp h

theorem pts_neg (x : A) : pts (-x) = L.inv _ (pts x) := by
  letI := L.pointGroup (𝟙 (Spec (CommRingCat.of K)))
  have h : pts (-x) * pts x = 1 := by
    change L.mul _ (pts (-x)) (pts x) = L.one _
    rw [← hadd, neg_add_cancel, pts_zero L pts hadd]
  exact eq_inv_of_mul_eq_one_left h

theorem Induces.mul {β γ : SchemeHomOver f f} {U V : A → A} (hβ : Induces pts β U) (hγ : Induces pts γ V) :
    Induces pts (L.mul f β γ) (fun x => U x + V x) := by
  intro x
  rw [hadd, hβ, hγ, compT_mul]

theorem induces_one : Induces pts (L.one f) (fun _ => 0) := by
  intro x
  rw [pts_zero L pts hadd, compT_one]

theorem Induces.inv {β : SchemeHomOver f f} {U : A → A} (hβ : Induces pts β U) :
    Induces pts (L.inv f β) (fun x => -U x) := by
  intro x
  rw [pts_neg L pts hadd, hβ, compT_inv]

theorem Induces.zpow (hc : L.IsCommutative) {β : SchemeHomOver f f} {U : A → A} (hβ : Induces pts β U)
    (n : ℤ) : Induces pts (letI := L.pointCommGroup hc f; β ^ n) (fun x => n • U x) := by
  letI := L.pointCommGroup hc f
  induction n with
  | zero =>
    have h := induces_one L pts hadd
    simp only [zpow_zero, zero_smul]
    exact h
  | succ n ih =>
    have h := Induces.mul L pts hadd ih hβ
    simp only [add_smul, one_smul]
    rw [zpow_add, zpow_one]
    exact h
  | pred n ih =>
    have h := Induces.mul L pts hadd ih (Induces.inv L pts hadd hβ)
    have e1 : (β ^ (-(n : ℤ) - 1)) = L.mul f (β ^ (-(n : ℤ))) (L.inv f β) := by
      rw [zpow_sub_one]; rfl
    have e2 : (fun x => (-(n : ℤ) - 1) • U x) = fun x => -(n : ℤ) • U x + -U x := by
      funext x; rw [sub_smul, one_smul, sub_eq_add_neg]
    rw [e1, e2]
    exact h

theorem Induces.prod (hc : L.IsCommutative) {ι : Type*} (s : Finset ι) {β : ι → SchemeHomOver f f}
    {U : ι → A → A} (h : ∀ i ∈ s, Induces pts (β i) (U i)) :
    Induces pts (letI := L.pointCommGroup hc f; ∏ i ∈ s, β i) (fun x => ∑ i ∈ s, U i x) := by
  letI := L.pointCommGroup hc f
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 := induces_one L pts hadd
    simp only [Finset.prod_empty, Finset.sum_empty]
    exact h1
  | insert a s ha ih =>
    have h' := Induces.mul L pts hadd (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    exact h'

def kerEquiv {β : SchemeHomOver f f} (U : A →+ A) (hβ : Induces pts β U) : U.ker ≃ kerPts L β where
  toFun x := ⟨pts x.1, by
    have hx : U x.1 = 0 := x.2
    rw [← hβ, hx, pts_zero L pts hadd]⟩
  invFun y := ⟨pts.symm y.1, by
    show U (pts.symm y.1) = 0
    apply pts.injective
    rw [hβ, Equiv.apply_symm_apply, pts_zero L pts hadd]
    exact y.2⟩
  left_inv x := Subtype.ext (by simp)
  right_inv y := Subtype.ext (by simp)

theorem induces_endAeval (hc : L.IsCommutative) {π : SchemeHomOver f f} (T : A →+ A) (hπ : Induces pts π T)
    (G : Polynomial ℤ) :
    Induces pts (L.endAeval hc π G) (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom := by
  have h := Induces.prod L pts hadd hc (Finset.range (G.natDegree + 1))
    (β := fun i => letI := L.pointCommGroup hc f; schemeHomOverNpow π i ^ G.coeff i)
    (U := fun i x => G.coeff i • (T^[i] x))
    (fun i _ => Induces.zpow L pts hadd hc (Induces.iterate pts hπ i) (G.coeff i))
  intro x
  have hx : (Polynomial.aeval (R := ℤ) T.toIntLinearMap G).toAddMonoidHom x =
      ∑ i ∈ Finset.range (G.natDegree + 1), G.coeff i • (T^[i] x) := by
    rw [LinearMap.toAddMonoidHom_coe, Polynomial.aeval_eq_sum_range, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, Module.End.pow_apply, AddMonoidHom.coe_toIntLinearMap]
  rw [hx]
  exact h x

end Induces
p2m_reactivate "P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.EndR"

section Algebra

open MvPolynomial

variable {R : Type*} [CommRing R]

theorem eval_pi_single_of_isHomogeneous {σ : Type*} [Fintype σ] [DecidableEq σ] {P : MvPolynomial σ R}
    {n : ℕ} (hP : P.IsHomogeneous n) (j : σ) :
    MvPolynomial.eval (Pi.single j 1 : σ → R) P = P.coeff (Finsupp.single j n) := by
  rw [MvPolynomial.eval_eq']
  have key : ∀ d ∈ P.support, P.coeff d * ∏ i, (Pi.single j (1 : R) : σ → R) i ^ d i =
      if d = Finsupp.single j n then P.coeff d else 0 := by
    intro d hd
    by_cases hdj : ∀ i, i ≠ j → d i = 0
    · have hd' : d = Finsupp.single j (d j) := by
        ext i
        rw [Finsupp.single_apply]
        split_ifs with hji
        · rw [hji]
        · exact hdj i (Ne.symm hji)
      have hdeg : d.degree = n := by
        rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.mp hd)
      have hdjn : d j = n := by
        rw [hd', Finsupp.degree_single] at hdeg
        rw [hd', Finsupp.single_eq_same]
        exact hdeg
      have hprod : ∏ i, (Pi.single j (1 : R) : σ → R) i ^ d i = 1 := by
        refine Finset.prod_eq_one fun i _ => ?_
        by_cases hij : i = j
        · rw [hij, Pi.single_eq_same, one_pow]
        · rw [hdj i hij, pow_zero]
      have hdsingle : d = Finsupp.single j n := by rw [← hdjn]; exact hd'
      rw [hprod, mul_one, if_pos hdsingle]
    · push Not at hdj
      obtain ⟨i, hij, hi⟩ := hdj
      have hprod : ∏ i, (Pi.single j (1 : R) : σ → R) i ^ d i = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        rw [Pi.single_eq_of_ne hij, zero_pow hi]
      have hne : d ≠ Finsupp.single j n := by
        intro h
        apply hi
        rw [h, Finsupp.single_apply, if_neg (Ne.symm hij)]
      rw [hprod, mul_zero, if_neg hne]
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (notMem_support_iff.mp h).symm

def dehomogenize {m : ℕ} (P : MvPolynomial (Fin (m + 2)) R) : MvPolynomial (Fin (m + 1)) R :=
  ((finSuccEquiv R (m + 1) P).sum fun _ a => a)

theorem eval_dehomogenize {m : ℕ} (P : MvPolynomial (Fin (m + 2)) R) (c : Fin (m + 1) → R) :
    MvPolynomial.eval c (dehomogenize P) = MvPolynomial.eval (Fin.cons 1 c : Fin (m + 2) → R) P := by
  rw [eval_eq_eval_mv_eval', dehomogenize, Polynomial.sum, map_sum, Polynomial.eval_map,
    Polynomial.eval₂_eq_sum, Polynomial.sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

theorem totalDegree_dehomogenize_le {m : ℕ} (P : MvPolynomial (Fin (m + 2)) R) :
    (dehomogenize P).totalDegree ≤ P.totalDegree := by
  rw [dehomogenize, Polynomial.sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  have h := totalDegree_coeff_finSuccEquiv_add_le P i (Polynomial.mem_support_iff.mp hi)
  omega

theorem coeff_dehomogenize {m : ℕ} (P : MvPolynomial (Fin (m + 2)) R) (d : Fin (m + 1) →₀ ℕ) :
    (dehomogenize P).coeff d = ∑ i ∈ (finSuccEquiv R (m + 1) P).support, P.coeff (d.cons i) := by
  rw [dehomogenize, Polynomial.sum, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact finSuccEquiv_coeff_coeff d P i

theorem coeff_dehomogenize_single_zero {m : ℕ} {P : MvPolynomial (Fin (m + 2)) R} {n : ℕ}
    (hP : P.IsHomogeneous n) :
    (dehomogenize P).coeff (Finsupp.single 0 n) = P.coeff (Finsupp.single 1 n) := by
  rw [coeff_dehomogenize]
  have hcons0 : (Finsupp.single (0 : Fin (m + 1)) n).cons 0 = Finsupp.single (1 : Fin (m + 2)) n := by
    rw [Finsupp.cons_zero_single_eq_single_succ, Fin.succ_zero_eq_one]
  have key : ∀ i ∈ (finSuccEquiv R (m + 1) P).support,
      P.coeff ((Finsupp.single (0 : Fin (m + 1)) n).cons i) =
        if i = 0 then P.coeff (Finsupp.single 1 n) else 0 := by
    intro i _
    split_ifs with hi
    · rw [hi, hcons0]
    · apply hP.coeff_eq_zero
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_succ]
      simp only [Finsupp.cons_zero, Finsupp.cons_succ]
      rw [← Finsupp.degree_eq_sum, Finsupp.degree_single]
      omega
  rw [Finset.sum_congr rfl key, Finset.sum_ite_eq']
  split_ifs with h0
  · rfl
  · have h' : (finSuccEquiv R (m + 1) P).coeff 0 = 0 := Polynomial.notMem_support_iff.mp h0
    have := finSuccEquiv_coeff_coeff (Finsupp.single (0 : Fin (m + 1)) n) P 0
    simp only [h', MvPolynomial.coeff_zero, Finsupp.zero_apply, hcons0] at this
    exact this

end Algebra
p2m_reactivate "P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.EndR"

section Forms

variable {K : Type u} [Field K] {J : Scheme.{u}} {f : J ⟶ Spec (CommRingCat.of K)}

local infixl:80 " ⊚ " => NeronModelInfra.schemeHomOverComp

theorem forms_of_homogeneous (L : RelativeGroupLaw K f) (hc : L.IsCommutative) (π : SchemeHomOver f f)
    (hπ : IsHom L π) (n : ℕ) (deg : SchemeHomOver f f → ℕ) (hdeg1 : deg (schemeHomOverId f) = 1)
    (hforms : ∀ (m : ℕ) (α : Fin (m + 1) → SchemeHomOver f f), (∀ i, IsHom L (α i)) →
      ∃ P : MvPolynomial (Fin (m + 1)) ℚ, P.IsHomogeneous n ∧
        ∀ c : Fin (m + 1) → ℤ,
          ((deg (letI := L.pointCommGroup hc f; ∏ i, α i ^ c i) : ℕ) : ℚ) =
            MvPolynomial.eval (fun i => (c i : ℚ)) P)
    (b : ℕ) :
    ∃ N : MvPolynomial (Fin (b + 1)) ℚ, N.totalDegree ≤ n ∧ N.coeff (Finsupp.single 0 n) = 1 ∧
      ∀ G : Polynomial ℤ, G.Monic → G.natDegree = b + 1 →
        MvPolynomial.eval (fun i : Fin (b + 1) => ((G.coeff (i : ℕ) : ℤ) : ℚ)) N =
          ((deg (L.endAeval hc π G) : ℕ) : ℚ) := by
  letI := L.pointCommGroup hc f

  set α : Fin (b + 2) → SchemeHomOver f f := Fin.cons (schemeHomOverNpow π (b + 1)) fun j => schemeHomOverNpow π j
    with hαdef
  have hα0 : α 0 = schemeHomOverNpow π (b + 1) := by rw [hαdef]; rfl
  have hαs : ∀ j : Fin (b + 1), α j.succ = schemeHomOverNpow π j := fun j => by rw [hαdef]; rfl
  have hnpow : ∀ e, IsHom L (schemeHomOverNpow π e) := fun e => by
    rw [← EndR.val_mk L hc π hπ, ← EndR.val_pow]
    exact EndR.isHom L hc _
  have hαhom : ∀ i, IsHom L (α i) := by
    refine Fin.cases ?_ fun j => ?_
    · rw [hα0]; exact hnpow _
    · rw [hαs]; exact hnpow _
  obtain ⟨P, hPhom, hP⟩ := hforms (b + 1) α hαhom
  refine ⟨dehomogenize P, ?_, ?_, ?_⟩
  · exact (totalDegree_dehomogenize_le P).trans hPhom.totalDegree_le
  · classical
    have h1 := hP (Pi.single (1 : Fin (b + 2)) (1 : ℤ))
    have hcast : (fun i : Fin (b + 2) => ((Pi.single (1 : Fin (b + 2)) (1 : ℤ) : Fin (b + 2) → ℤ) i : ℚ)) =
        (Pi.single (1 : Fin (b + 2)) (1 : ℚ) : Fin (b + 2) → ℚ) := by
      funext i
      by_cases hi : i = 1
      · subst hi; simp
      · rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hi, Int.cast_zero]
    rw [hcast, eval_pi_single_of_isHomogeneous hPhom 1] at h1
    have hprod : (∏ i, α i ^ (Pi.single (1 : Fin (b + 2)) (1 : ℤ) : Fin (b + 2) → ℤ) i) = α 1 := by
      rw [Finset.prod_eq_single (1 : Fin (b + 2))]
      · rw [Pi.single_eq_same, zpow_one]
      · intro c _ hc'; rw [Pi.single_eq_of_ne hc', zpow_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hα1 : α 1 = schemeHomOverId f := by
      have := hαs 0
      simpa using this
    rw [hprod, hα1, hdeg1, Nat.cast_one] at h1
    rw [coeff_dehomogenize_single_zero hPhom, ← h1]
  · intro G hGm hGdeg
    have hlead : G.coeff (b + 1) = 1 := by rw [← hGdeg]; exact hGm.coeff_natDegree
    have hL : L.endAeval hc π G =
        (∏ j : Fin (b + 1), schemeHomOverNpow π j ^ G.coeff j) * schemeHomOverNpow π (b + 1) := by
      unfold RelativeGroupLaw.endAeval
      rw [hGdeg, Finset.prod_range (fun i => schemeHomOverNpow π i ^ G.coeff i),
        Fin.prod_univ_castSucc]
      simp [hlead]
    have hR : (∏ i, α i ^ (Fin.cons 1 (fun i : Fin (b + 1) => G.coeff (i : ℕ)) : Fin (b + 2) → ℤ) i) =
        schemeHomOverNpow π (b + 1) * ∏ j : Fin (b + 1), schemeHomOverNpow π j ^ G.coeff j := by
      rw [Fin.prod_univ_succ, hα0]
      simp only [Fin.cons_zero, Fin.cons_succ, zpow_one, hαs]
    have hval := hP (Fin.cons 1 fun i : Fin (b + 1) => G.coeff (i : ℕ))
    have hcast : (fun i : Fin (b + 2) => ((Fin.cons 1 (fun i : Fin (b + 1) => G.coeff (i : ℕ)) : Fin (b + 2) → ℤ) i : ℚ)) =
        (Fin.cons 1 fun i : Fin (b + 1) => ((G.coeff (i : ℕ) : ℤ) : ℚ) : Fin (b + 2) → ℚ) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simp
    rw [eval_dehomogenize, ← hcast, ← hval, hR, mul_comm, ← hL]

end Forms
p2m_reactivate "P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.EndR"


end P2mDfrsepQ
end
end P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius

#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.EndR.val_aeval

#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.endAeval_mul

#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.kerEquiv

#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.induces_endAeval

#print axioms P2MW.S_AlgebraicCurve_Pic0_exists_monic_natCard_ker_aeval_eq_resultant_map_of_pushforwardAlong_frobenius.P2mDfrsepQ.forms_of_homogeneous
