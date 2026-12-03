/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Full fixed upstream proofs of invariant form transport, powers and finite H sums.
-/
module

public import IntervalsTuran.OriginalProof.Section2.QExpansionJacobian
public import Mathlib.NumberTheory.ModularForms.Basic

/-! # Powers and subgroup sums of actual modular forms -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped MatrixGroups ModularForm
namespace IntervalsTuran.OriginalProof.Section2.GammaHModularPowers

private theorem exists_coe_eq_of_forall_slash_eq_of_finiteIndex
    (Γ Γ' : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] [Γ'.FiniteIndex] (k : ℤ)
    (g : ModularForm (Γ : Subgroup (GL (Fin 2) ℝ)) k)
    (hg : ∀ γ ∈ Γ', (⇑g : UpperHalfPlane → ℂ) ∣[k] γ = ⇑g) :
    ∃ f : ModularForm (Γ' : Subgroup (GL (Fin 2) ℝ)) k, (⇑f : UpperHalfPlane → ℂ) = ⇑g := by
  have hinv : ∀ γ ∈ ((Γ' : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)),
      (⇑g : UpperHalfPlane → ℂ) ∣[k] γ = ⇑g := by
    intro γ hγ
    obtain ⟨A, hA, rfl⟩ := Subgroup.mem_map.mp hγ
    have h := hg A hA
    rw [ModularForm.SL_slash] at h
    exact h
  refine ⟨{ toFun := ⇑g
            slash_action_eq' := hinv
            holo' := g.holo'
            bdd_at_cusps' := fun {c} hc => ModularFormClass.bdd_at_cusps g
              ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mpr
                ((Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z _).mp hc)) }, rfl⟩

theorem exists_gammaH_coe_eq_of_forall_slash_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (k : ℤ)
    (g : ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
    (hg : ∀ γ ∈ CohCarrier.GammaH M H, (⇑g : UpperHalfPlane → ℂ) ∣[k] γ = ⇑g) :
    ∃ f : ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k,
      (⇑f : UpperHalfPlane → ℂ) = ⇑g := by
  haveI : (CohCarrier.GammaH M H).FiniteIndex := Subgroup.finiteIndex_of_le (ModularCurve.Gamma1_le_GammaH M H)
  exact exists_coe_eq_of_forall_slash_eq_of_finiteIndex _ _ k g hg

theorem exists_gamma1_coe_eq_pow_of_forall_slash_eq
    (M : ℕ) [NeZero M] (k : ℤ) (i : ℕ)
    (F : ZMod M → ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
    (hF : ∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
      (⇑(F t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(F (t * ((γ 1 1 : ℤ) : ZMod M)))) :
    ∃ P : ZMod M → ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) ((i : ℤ) * k),
      (∀ t : ZMod M, (⇑(P t) : UpperHalfPlane → ℂ) = (⇑(F t) : UpperHalfPlane → ℂ) ^ i) ∧
      (∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
        (⇑(P t) : UpperHalfPlane → ℂ) ∣[(i : ℤ) * k] γ = ⇑(P (t * ((γ 1 1 : ℤ) : ZMod M)))) := by
  induction i with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) * k = 0 by simp]
    refine ⟨fun _ => ModularForm.const 1, fun t => ?_, fun t γ _ => ?_⟩
    · rw [pow_zero]; rfl
    · have h := ModularForm.is_invariant_const γ (1 : ℂ)
      exact h
  | succ i ih =>
    obtain ⟨P, hP1, hP2⟩ := ih
    rw [show ((i + 1 : ℕ) : ℤ) * k = (i : ℤ) * k + k by push_cast; ring]
    refine ⟨fun t => (P t).mul (F t), fun t => ?_, fun t γ hγ => ?_⟩
    · rw [ModularForm.coe_mul, hP1, pow_succ]
    · simp only [ModularForm.coe_mul]
      rw [ModularForm.mul_slash_SL2, hP2 t γ hγ, hF t γ hγ]

private theorem sum_slash {ι : Type*} (s : Finset ι) (k : ℤ) (γ : GL (Fin 2) ℝ)
    (f : ι → UpperHalfPlane → ℂ) :
    (∑ i ∈ s, f i) ∣[k] γ = ∑ i ∈ s, f i ∣[k] γ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SlashAction.zero_slash]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SlashAction.add_slash, ih]

theorem exists_gammaH_coe_eq_sum_of_forall_slash_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) [Fintype H] (k : ℤ)
    (F : ZMod M → ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k)
    (hF : ∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
      (⇑(F t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(F (t * ((γ 1 1 : ℤ) : ZMod M)))) :
    ∃ V : ZMod M → ModularForm (CohCarrier.GammaH M H : Subgroup (GL (Fin 2) ℝ)) k,
      (∀ t : ZMod M, (⇑(V t) : UpperHalfPlane → ℂ) =
        ∑ h : H, (⇑(F (t * ((h : (ZMod M)ˣ) : ZMod M))) : UpperHalfPlane → ℂ)) ∧
      (∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
        (⇑(V t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(V (t * ((γ 1 1 : ℤ) : ZMod M)))) := by
  classical

  let G : ZMod M → ModularForm (CongruenceSubgroup.Gamma1 M : Subgroup (GL (Fin 2) ℝ)) k :=
    fun t => ∑ h : H, F (t * ((h : (ZMod M)ˣ) : ZMod M))
  have hGcoe : ∀ t, (⇑(G t) : UpperHalfPlane → ℂ) =
      ∑ h : H, (⇑(F (t * ((h : (ZMod M)ˣ) : ZMod M))) : UpperHalfPlane → ℂ) := by
    intro t
    show FunLike.coeAddMonoidHom _ UpperHalfPlane ℂ (G t) = _
    simp only [G, map_sum]
    rfl

  have hGslash : ∀ (t : ZMod M) (γ : SL(2, ℤ)), γ ∈ CongruenceSubgroup.Gamma0 M →
      (⇑(G t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(G (t * ((γ 1 1 : ℤ) : ZMod M))) := by
    intro t γ hγ
    rw [hGcoe, hGcoe, ModularForm.SL_slash, sum_slash]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← ModularForm.SL_slash, hF _ γ hγ, mul_right_comm]

  have hGH : ∀ (t : ZMod M) (u : (ZMod M)ˣ), u ∈ H → G (t * (u : ZMod M)) = G t := by
    intro t u hu
    simp only [G]
    exact Fintype.sum_equiv (Equiv.mulLeft (⟨u, hu⟩ : H)) _ _ (fun h => by
      simp [mul_assoc])

  have hGinv : ∀ t, ∀ γ ∈ CohCarrier.GammaH M H, (⇑(G t) : UpperHalfPlane → ℂ) ∣[k] γ = ⇑(G t) := by
    intro t γ hγ
    obtain ⟨h0, hH⟩ := CohCarrier.mem_GammaH_iff.mp hγ
    rw [hGslash t γ h0]
    have := hGH t _ hH
    rw [CohCarrier.val_gamma0Units] at this
    exact congrArg _ this
  choose V hV using fun t =>
    exists_gammaH_coe_eq_of_forall_slash_eq M H k (G t) (hGinv t)
  refine ⟨V, fun t => (hV t).trans (hGcoe t), fun t γ hγ => ?_⟩
  rw [hV, hV, hGslash t γ hγ]

end IntervalsTuran.OriginalProof.Section2.GammaHModularPowers
