/-
Copyright 2026 Anthropic, PBC. See retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in LICENSE.
Pinned source: P2M/Sol/S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_iff.lean
TianyiPeng/fermats-last-theorem@9e5f05a13048588eeef806e16f4cb2161801bc8a.
Mathematical body initially retained verbatim; import paths and visibility adapted.
-/
module
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Definitions.Def_AlgebraicGeometry_OModulePresheafConstructions
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.Theorems.Thm_AlgebraicGeometry_OModulePresheaf_cechFinite_iff_of_cochain_equiv
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Finiteness.Basic
public import IntervalsTuran.OriginalProof.Vendor.PicardScheme.P2M.Util

@[expose] public section
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 60000

namespace P2MW.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_iff

set_option autoImplicit false

universe u

p2m_open "CategoryTheory AlgebraicGeometry P2MW.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_iff.AlgebraicGeometry TopologicalSpace Opposite"

noncomputable section

namespace AlgebraicGeometry
p2m_export "AlgebraicGeometry" "Spec Scheme IsClosedImmersion OModulePresheaf.pushforward OModulePresheaf OModulePresheaf.d_apply OModulePresheaf.cechFinite_iff_of_cochain_equiv"
namespace OModulePresheaf
p2m_export "AlgebraicGeometry.OModulePresheaf" "zero pushforward pushforward_res cochain d d_apply CechFinite res res_refl obj res_comp cechFinite_iff_of_cochain_equiv"
p2m_open "AlgebraicGeometry.OModulePresheaf AlgebraicGeometry"

section Transport

variable {R : Type u} [CommRing R] {Z : Scheme.{u}} {ρ : Z ⟶ Spec (.of R)} (H : OModulePresheaf ρ)

def resEq {U U' : Z.Opens} (h : U = U') : H.obj U ≃ₗ[R] H.obj U' where
  toFun := H.res h.ge
  invFun := H.res h.le
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv x := by
    show (H.res h.le ∘ₗ H.res h.ge) x = x
    rw [← H.res_comp]; exact LinearMap.congr_fun (H.res_refl U) x
  right_inv x := by
    show (H.res h.ge ∘ₗ H.res h.le) x = x
    rw [← H.res_comp]; exact LinearMap.congr_fun (H.res_refl U') x

theorem resEq_apply {U U' : Z.Opens} (h : U = U') (x : H.obj U) : resEq H h x = H.res h.ge x := rfl

theorem res_res_apply {U₁ U₂ U₃ : Z.Opens} (h₁ : U₂ ≤ U₁) (h₂ : U₃ ≤ U₂) (x : H.obj U₁) :
    H.res h₂ (H.res h₁ x) = H.res (h₂.trans h₁) x := by
  rw [← LinearMap.comp_apply, ← H.res_comp]

end Transport

section Pushforward

variable {R : Type u} [CommRing R] {V Z : Scheme.{u}} {π : V ⟶ Spec (.of R)} (i : Z ⟶ V) [IsClosedImmersion i]
variable (H : OModulePresheaf (i ≫ π)) (K : V.OrderedAffineCover)

theorem map_iInf_fin' {X Y : Scheme.{u}} (f : X ⟶ Y) {n : ℕ} (U : Fin (n + 1) → Y.Opens) :
    (Opens.map f.base).obj (⨅ j, U j) = ⨅ j, (Opens.map f.base).obj (U j) := by
  have hsplit : ∀ {α : Type u} [CompleteLattice α] {m : ℕ} (g : Fin (m + 2) → α),
      (⨅ j : Fin (m + 2), g j) = g 0 ⊓ (⨅ j : Fin (m + 1), g j.succ) := fun g =>
    le_antisymm (le_inf (iInf_le _ 0) (le_iInf fun j => iInf_le _ j.succ))
      (le_iInf fun j => Fin.cases inf_le_left (fun k => inf_le_right.trans (iInf_le _ k)) j)
  induction n with
  | zero => simp only [show (⨅ j : Fin 1, U j) = U 0 from
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl),
      show (⨅ j : Fin 1, (Opens.map f.base).obj (U j)) = (Opens.map f.base).obj (U 0) from
      le_antisymm (iInf_le _ 0) (le_iInf fun j => by fin_cases j; exact le_rfl)]
  | succ m ih =>
    rw [hsplit U, show (Opens.map f.base).obj (U 0 ⊓ (⨅ j : Fin (m + 1), U j.succ))
        = (Opens.map f.base).obj (U 0) ⊓ (Opens.map f.base).obj (⨅ j : Fin (m + 1), U j.succ)
      from rfl, ih (fun j => U j.succ), hsplit (fun j => (Opens.map f.base).obj (U j))]

theorem inter_preimage {q : ℕ} (s : (K.preimage i).Idx q) :
    (K.preimage i).inter s = i ⁻¹ᵁ K.inter (show K.Idx q from s) :=
  (map_iInf_fin' i _).symm

def pushforwardCochainEquiv (q : ℕ) : H.cochain (K.preimage i) q ≃ₗ[R] (pushforward π i H).cochain K q := by
  letI : (s : K.Idx q) → AddCommMonoid (H.obj ((K.preimage i).inter s)) := fun s => (H.addCommGroup _).toAddCommMonoid
  letI : (s : K.Idx q) → AddCommMonoid (H.obj (i ⁻¹ᵁ K.inter s)) := fun s => (H.addCommGroup _).toAddCommMonoid
  letI : (s : K.Idx q) → Module R (H.obj ((K.preimage i).inter s)) := fun s => H.module _
  letI : (s : K.Idx q) → Module R (H.obj (i ⁻¹ᵁ K.inter s)) := fun s => H.module _
  exact LinearEquiv.piCongrRight (ι := K.Idx q)
    (φ := fun s => H.obj ((K.preimage i).inter s)) (ψ := fun s => H.obj (i ⁻¹ᵁ K.inter s))
    fun s => resEq H (inter_preimage i K s)

theorem pushforwardCochainEquiv_d (q : ℕ) (x : H.cochain (K.preimage i) q) :
    pushforwardCochainEquiv i H K (q + 1) (H.d (K.preimage i) q x)
      = (pushforward π i H).d K q (pushforwardCochainEquiv i H K q x) := by
  funext s
  show resEq H (inter_preimage i K s) (H.d (K.preimage i) q x s) = (pushforward π i H).d K q _ s
  erw [resEq_apply H (inter_preimage i K s), H.d_apply (K.preimage i) q x s,
    (pushforward π i H).d_apply K q _ s, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  erw [map_zsmul]
  apply congrArg (fun z : H.obj (i ⁻¹ᵁ K.inter s) => ((-1 : ℤ) ^ (j : ℕ)) • z)
  change H.res (inter_preimage i K s).ge
      (H.res ((K.preimage i).inter_le_inter_face s j) (x ((K.preimage i).face s j))) =
    H.res ((Opens.map i.base).monotone (K.inter_le_inter_face s j))
      (H.res (inter_preimage i K ((K.preimage i).face s j)).ge (x ((K.preimage i).face s j)))
  exact (res_res_apply H _ _ _).trans (res_res_apply H _ _ _).symm

end Pushforward

end AlgebraicGeometry.OModulePresheaf

end

theorem solution
    {R : Type u} [CommRing R] {V Z : Scheme.{u}} {π : V ⟶ Spec (.of R)} (i : Z ⟶ V) [IsClosedImmersion i]
    (H : OModulePresheaf (i ≫ π)) (K : V.OrderedAffineCover) :
    (OModulePresheaf.pushforward π i H).CechFinite K ↔ H.CechFinite (K.preimage i) :=
  (AlgebraicGeometry.OModulePresheaf.cechFinite_iff_of_cochain_equiv H (OModulePresheaf.pushforward π i H)
    (K.preimage i) K (AlgebraicGeometry.OModulePresheaf.pushforwardCochainEquiv i H K)
    (AlgebraicGeometry.OModulePresheaf.pushforwardCochainEquiv_d i H K)).symm


#print axioms P2MW.S_AlgebraicGeometry_OModulePresheaf_cechFinite_pushforward_iff.solution
