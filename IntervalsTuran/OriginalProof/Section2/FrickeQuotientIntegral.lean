/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

The finite linear-system descent is adapted from
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a,
S_WLight_exists_monicRel_j_K_of_mdifferentiable_frickeQuotient
(originally Anthropic, PBC). Exact source is retained in verification/resume-work/abel.
-/
module

public import IntervalsTuran.OriginalProof.Section2.FrickeQuotientFourier
public import IntervalsTuran.OriginalProof.Section2.QExpansionLinearIndependence
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Descent of monic Fricke relations to the coefficient field

Fourier flatness descends finite linear equations. Applied to powers of an
actual holomorphic Fricke quotient and the actual j function, it descends
the proved complex monic relation to K[j].
-/

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Complex UpperHalfPlane Function Filter Polynomial ModularForm
open scoped Topology Manifold MatrixGroups ModularForm

namespace IntervalsTuran.OriginalProof.Section2.FrickeQuotientIntegral

open ModularPoleCoefficientRing FrickeQuotientFourier
open FrickeCyclotomicQExpansion FrickeCyclotomicIntegrality AnalyticJBasic

private lemma exists_K_point_of_C_point (K : IntermediateField ℚ ℂ) {n q : ℕ}
    (A : Fin q → Fin n → ↥K) (bv : Fin q → ↥K) (x : Fin n → ℂ)
    (hx : ∀ j, ∑ i, (A j i : ℂ) * x i = (bv j : ℂ)) :
    ∃ y : Fin n → ↥K, ∀ j, ∑ i, A j i * y i = bv j := by
  classical
  set cols : Fin n → (Fin q → ↥K) := fun i j => A j i with hcols
  have hmem : bv ∈ Submodule.span ↥K (Set.range cols) := by
    by_contra hbv
    set W : Submodule ↥K (Fin q → ↥K) := Submodule.span ↥K (Set.range cols) with hW
    have hq0 : W.mkQ bv ≠ 0 := by
      intro h0
      exact hbv ((Submodule.Quotient.mk_eq_zero W).mp (by simpa using h0))
    obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ↥K ((Fin q → ↥K) ⧸ W), φ (W.mkQ bv) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hq0 ((Module.forall_dual_apply_eq_zero_iff ↥K _).mp hall)
    set f : (Fin q → ↥K) →ₗ[↥K] ↥K := φ.comp W.mkQ with hf
    have hfcols : ∀ i, f (cols i) = 0 := by
      intro i
      have hmem' : cols i ∈ W := Submodule.subset_span (Set.mem_range_self i)
      simp only [hf, LinearMap.comp_apply, Submodule.mkQ_apply]
      rw [(Submodule.Quotient.mk_eq_zero W).mpr hmem', map_zero]
    set c : Fin q → ↥K := fun j => f (fun j' => if j = j' then 1 else 0) with hc
    have hf_eq : ∀ w : Fin q → ↥K, f w = ∑ j, w j * c j := by
      intro w
      conv_lhs => rw [pi_eq_sum_univ w]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, smul_eq_mul]
    have h1 : ∀ i, ∑ j, (A j i : ℂ) * (c j : ℂ) = 0 := by
      intro i
      have h0 : (∑ j, A j i * c j : ↥K) = 0 := by
        have := hfcols i
        rwa [hf_eq] at this
      have h0' := congrArg (fun z : ↥K => (z : ℂ)) h0
      push_cast at h0'
      exact h0'
    have hC : ((f bv : ↥K) : ℂ) = 0 := by
      rw [hf_eq]
      push_cast
      have h3 : ∑ j, (bv j : ℂ) * (c j : ℂ) =
          ∑ j, (∑ i, (A j i : ℂ) * x i) * (c j : ℂ) :=
        Finset.sum_congr rfl fun j _ => by rw [hx j]
      rw [h3]
      have h4 : ∑ j, (∑ i, (A j i : ℂ) * x i) * (c j : ℂ) =
          ∑ i, x i * ∑ j, (A j i : ℂ) * (c j : ℂ) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [h4]
      simp [h1]
    have hfbv : f bv = 0 := by exact_mod_cast hC
    exact hφ (by simpa [hf] using hfbv)
  obtain ⟨y, hy⟩ := (Submodule.mem_span_range_iff_exists_fun ↥K).mp hmem
  refine ⟨y, fun j => ?_⟩
  have := congrFun hy j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hcols] at this
  rw [← this]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A finite linear relation among actual functions with K-Fourier coefficients
can be solved using coefficients from K. -/
theorem descend_relation {N : ℕ} [NeZero N] (K : IntermediateField ℚ ℂ)
    {ι : Type} [Fintype ι] (u : Option ι → ℍ → ℂ)
    (hkU : ∀ o, KPole K N (u o)) (c : ι → ℂ)
    (hfunrel : u none + ∑ i, c i • u (some i) = 0) :
    ∃ y : ι → K, u none + ∑ i, (y i : ℂ) • u (some i) = 0 := by
  classical
  obtain ⟨b, hbsub, hbspan, hbind⟩ := exists_linearIndependent ↥K (Set.range u)
  have hbfin : b.Finite := (Set.finite_range u).subset hbsub
  letI : Fintype ↥b := hbfin.fintype
  have hdata : ∀ w : ↥b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ((w : ℍ → ℂ)) ∧ ∃ m : ℕ,
      Function.Periodic (((w : ℍ → ℂ) * ModularForm.discriminant ^ m) ∘
        UpperHalfPlane.ofComplex) N ∧
      IsBoundedAtImInfty ((w : ℍ → ℂ) * ModularForm.discriminant ^ m) ∧
      ∀ n : ℕ, (UpperHalfPlane.qExpansion N
        ((w : ℍ → ℂ) * ModularForm.discriminant ^ m)).coeff n ∈ K := by
    intro w
    obtain ⟨o, ho⟩ := hbsub w.2
    obtain ⟨hmd, m, hper, hbd, hmem⟩ := ho ▸ hkU o
    have hsh : ((w : ℍ → ℂ) * ⇑CuspForm.discriminant ^ m : ℍ → ℂ) =
        (w : ℍ → ℂ) * ModularForm.discriminant ^ m := by
      funext τ
      simp only [Pi.mul_apply, Pi.pow_apply]
      rw [congrFun CuspForm.coe_discriminant τ]
    rw [hsh] at hper hbd hmem
    exact ⟨hmd, m, hper, hbd, hmem⟩
  have hCind : LinearIndependent ℂ (fun w : ↥b => (w : ℍ → ℂ)) :=
    QExpansionLinearIndependence.linearIndependent_complex_of_qExpansion_coeff_mem N K
      (fun w : ↥b => (w : ℍ → ℂ)) hdata hbind

  have hcoords : ∀ o, ∃ c : ↥b → ↥K, ∑ w : ↥b, c w • (w : ℍ → ℂ) = u o := by
    intro o
    have h1 : u o ∈ Submodule.span ↥K (Set.range ((↑) : b → ℍ → ℂ)) := by
      rw [Subtype.range_coe, hbspan]
      exact Submodule.subset_span (Set.mem_range_self o)
    exact (Submodule.mem_span_range_iff_exists_fun ↥K).mp h1
  choose co hco using hcoords

  have hKsmul : ∀ (c : ↥K) (g : ℍ → ℂ), c • g = (c : ℂ) • g := fun c g =>
    (algebraMap_smul ℂ c g).symm
  have hpiece : ∀ o, ∑ w : ↥b, (co o w : ℂ) • (w : ℍ → ℂ) = u o := by
    intro o
    rw [← hco o]
    exact Finset.sum_congr rfl fun w _ => (hKsmul _ _).symm
  have hsys : ∀ w : ↥b, (co none w : ℂ) +
      ∑ ik : ι, c ik * (co (some ik) w : ℂ) = 0 := by
    have hcomb : ∑ w : ↥b, ((co none w : ℂ) +
        ∑ ik : ι, c ik * (co (some ik) w : ℂ)) • (w : ℍ → ℂ) = 0 := by
      have hstep : ∑ w : ↥b, ((co none w : ℂ) +
          ∑ ik : ι, c ik * (co (some ik) w : ℂ)) • (w : ℍ → ℂ) =
          ∑ w : ↥b, (co none w : ℂ) • (w : ℍ → ℂ) +
          ∑ ik : ι, c ik •
            ∑ w : ↥b, (co (some ik) w : ℂ) • (w : ℍ → ℂ) := by
        simp only [add_smul, Finset.sum_smul, mul_smul]
        rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun ik _ => (Finset.smul_sum).symm
      rw [hstep, hpiece none]
      rw [Finset.sum_congr rfl fun ik _ => congrArg (c ik • ·) (hpiece (some ik))]
      exact hfunrel
    intro w
    exact (Fintype.linearIndependent_iff.mp hCind) _ hcomb w

  set em : (ι) ≃ Fin (Fintype.card (ι)) :=
    Fintype.equivFin (ι) with hem
  set eb : ↥b ≃ Fin (Fintype.card ↥b) := Fintype.equivFin ↥b with heb
  obtain ⟨y0, hy0⟩ := exists_K_point_of_C_point K
    (A := fun j i => co (some (em.symm i)) (eb.symm j))
    (bv := fun j => - co none (eb.symm j))
    (x := fun i => c (em.symm i))
    (by
      intro j
      have h0 := hsys (eb.symm j)
      calc ∑ i, ((co (some (em.symm i)) (eb.symm j) : ↥K) : ℂ) * c (em.symm i)
          = ∑ ik : ι, (co (some ik) (eb.symm j) : ℂ) * c ik :=
            Equiv.sum_comp em.symm fun ik => (co (some ik) (eb.symm j) : ℂ) * c ik
        _ = ∑ ik : ι, c ik * (co (some ik) (eb.symm j) : ℂ) :=
            Finset.sum_congr rfl fun ik _ => mul_comm _ _
        _ = ((- co none (eb.symm j) : ↥K) : ℂ) := by
            push_cast
            linear_combination h0)
  set y : ι → ↥K := fun ik => y0 (em ik) with hy
  have hyK : ∀ w : ↥b, co none w + ∑ ik : ι, co (some ik) w * y ik = 0 := by
    intro w
    have h0 := hy0 (eb w)
    simp only [Equiv.symm_apply_apply] at h0
    have hre : ∑ ik : ι, co (some ik) w * y ik =
        ∑ i, co (some (em.symm i)) w * y0 i := by
      rw [← Equiv.sum_comp em.symm (fun ik => co (some ik) w * y ik)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hy]
      simp only [Equiv.apply_symm_apply]
    rw [hre, h0]
    ring
  have hKfun : u none + ∑ ik : ι, ((y ik : ↥K) : ℂ) • u (some ik) = 0 := by
    calc u none + ∑ ik : ι, ((y ik : ↥K) : ℂ) • u (some ik)
        = ∑ w : ↥b, ((co none w : ℂ) +
            ∑ ik : ι, (co (some ik) w : ℂ) * ((y ik : ↥K) : ℂ)) •
              (w : ℍ → ℂ) := by
          rw [← hpiece none,
            Finset.sum_congr rfl fun ik _ =>
              congrArg (((y ik : ↥K) : ℂ) • ·) (hpiece (some ik)).symm]
          simp only [Finset.smul_sum]
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [add_smul, Finset.sum_smul]
          congr 1
          refine Finset.sum_congr rfl fun ik _ => ?_
          rw [smul_smul, mul_comm]
      _ = 0 := by
          refine Finset.sum_eq_zero fun w _ => ?_
          have h3 : (co none w : ℂ) +
              ∑ ik : ι, (co (some ik) w : ℂ) * ((y ik : ↥K) : ℂ) = 0 := by
            exact_mod_cast congrArg (fun z : ↥K => (z : ℂ)) (hyK w)
          rw [h3, zero_smul]
  exact ⟨y, hKfun⟩

/-- The actual holomorphic K-Fricke field is integral over K[j] on the upper
half plane. Both the complex relation and its coefficient descent are proved. -/
theorem exists_monicRel_of_fraction {N : ℕ} [NeZero N] {K : IntermediateField ℚ ℂ}
    (hK : cyclotomicField N ≤ K) {G a b : ℍ → ℂ}
    (hG : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) G)
    (ha : a ∈ ringK K N) (hb : b ∈ ringK K N) (hb0 : b ≠ 0) (hGb : G * b = a) :
    ∃ (d : ℕ) (p : Fin d → Polynomial ℂ),
      (∀ i n, (p i).coeff n ∈ K) ∧
      ∀ τ : ℍ, G τ ^ d + ∑ i : Fin d, (p i).eval (j τ) * G τ ^ (i : ℕ) = 0 := by
  classical
  have hGK := kPole_of_fraction hK hG ha hb hb0 hGb
  have hjK := kPole_actual_j K N
  obtain ⟨d, p, hp⟩ := FrickeQuotientPoleBounds.exists_monicRel_of_fraction
    hG (ringK_le_ring K ha) (ringK_le_ring K hb) hb0 hGb
  let D : ℕ := (Finset.univ.sup fun i : Fin d => (p i).natDegree) + 1
  have hdeg (i : Fin d) : (p i).natDegree < D :=
    Nat.lt_succ_of_le (Finset.le_sup (f := fun i : Fin d => (p i).natDegree)
      (Finset.mem_univ i))
  let u : Option (Fin d × Fin D) → ℍ → ℂ := fun o => o.elim (G ^ d)
    (fun ik => j ^ (ik.2 : ℕ) * G ^ (ik.1 : ℕ))
  have hu : ∀ o, KPole K N (u o) := by
    intro o
    cases o with
    | none => exact KPole.pow hGK d
    | some ik => exact (KPole.pow hjK _).mul (KPole.pow hGK _)
  have hrel : u none + ∑ ik : Fin d × Fin D, (p ik.1).coeff ik.2 • u (some ik) = 0 := by
    funext τ
    simp only [u, Option.elim, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply]
    rw [Fintype.sum_prod_type]
    convert hp τ using 1
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_eq_sum_range' (hdeg i), Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun k _ => by ring
  obtain ⟨c, hc⟩ := descend_relation K u hu (fun ik => (p ik.1).coeff ik.2) hrel
  let q : Fin d → Polynomial ℂ := fun i =>
    ∑ k : Fin D, C (c (i, k) : ℂ) * X ^ (k : ℕ)
  have hqcoeff (i : Fin d) (n : ℕ) : (q i).coeff n ∈ K := by
    change (∑ k : Fin D, C (c (i, k) : ℂ) * X ^ (k : ℕ)).coeff n ∈ K
    rw [Polynomial.finsetSum_coeff]
    refine sum_mem fun k _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    split
    · rw [mul_one]; exact (c (i, k)).2
    · rw [mul_zero]; exact zero_mem _
  refine ⟨d, q, hqcoeff, fun τ => ?_⟩
  have h := congrFun hc τ
  simp only [u, Option.elim, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at h
  rw [Fintype.sum_prod_type] at h
  convert h using 1
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

end IntervalsTuran.OriginalProof.Section2.FrickeQuotientIntegral
