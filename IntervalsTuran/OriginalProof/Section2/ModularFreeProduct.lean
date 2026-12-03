/-
Copyright 2026 Anthropic, PBC. See the retained upstream notices.
Extraction and adaptations copyright (c) 2026 Xizhi Liu.
Released under Apache 2.0 license as described in the file LICENSE.

The specified-generator equivalence is extracted from TianyiPeng/fermats-last-theorem,
commit 9e5f05a13048588eeef806e16f4cb2161801bc8a, proof lines 474–503 and
511–519. The final public name and proof namespace are adapted explicitly.
See external-audit/adapter-v0.10/modular-free-product/ for complete provenance.
-/
module

public import IntervalsTuran.OriginalProof.Section2.ModularPingPong
public import IntervalsTuran.OriginalProof.Section2.ModularIrrationalKernel
public import IntervalsTuran.OriginalProof.Section2.CoprodCuspEnumeration
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The modular group quotient as an actual free product

The concrete equivalence sends the standard generators of C₂ and C₃ to the
classes of S and ST. A further explicit identity connects the cusp word τ from
the existing free-product character construction to the quotient class of T.
-/

@[expose] public section

set_option autoImplicit false

open Matrix MatrixGroups ModularGroup
open scoped Pointwise
open scoped IntervalsTuran.OriginalProof.Section2.ModularGroupPingPong.IrrationalPt
open scoped IntervalsTuran.OriginalProof.Section2.ModularGroupPingPong

namespace IntervalsTuran.OriginalProof.Section2.ModularGroupPingPong

noncomputable def equivRange : Monoid.CoprodI G23 ≃* toPerm.range :=
  (MonoidHom.ofInjective lift_injective).trans (MulEquiv.subgroupCongr range_lift_eq)

theorem equivRange_apply_coe (w : Monoid.CoprodI G23) :
    (equivRange w : Equiv.Perm IrrationalPt) = Monoid.CoprodI.lift incl w := rfl

noncomputable def mulEquiv : Monoid.CoprodI G23 ≃* SL(2, ℤ) ⧸ Subgroup.center SL(2, ℤ) :=
  equivRange.trans
    ((QuotientGroup.quotientKerEquivRange toPerm).symm.trans
      (QuotientGroup.quotientMulEquivOfEq ker_toPerm_eq_center))

theorem mulEquiv_apply_of_eq (i : Fin 2) (x : G23 i) (g : SL(2, ℤ)) (hg : toPerm g = incl i x) :
    mulEquiv (Monoid.CoprodI.of x) = QuotientGroup.mk g := by
  unfold mulEquiv
  rw [MulEquiv.trans_apply, MulEquiv.trans_apply]
  have h1 : equivRange (Monoid.CoprodI.of x) = ⟨toPerm g, g, rfl⟩ := by
    apply Subtype.ext
    rw [equivRange_apply_coe, Monoid.CoprodI.lift_of]
    exact hg.symm
  have h2 : (QuotientGroup.quotientKerEquivRange toPerm) (QuotientGroup.mk g) = ⟨toPerm g, g, rfl⟩ := rfl
  rw [h1, ← h2, MulEquiv.symm_apply_apply]
  rfl

theorem mulEquiv_of_zero :
    mulEquiv (Monoid.CoprodI.of (i := 0) (Multiplicative.ofAdd 1)) = QuotientGroup.mk S :=
  mulEquiv_apply_of_eq 0 _ S (by rw [incl_ofAdd_one, gen_zero, permS])

theorem mulEquiv_of_one :
    mulEquiv (Monoid.CoprodI.of (i := 1) (Multiplicative.ofAdd 1)) = QuotientGroup.mk (S * T) :=
  mulEquiv_apply_of_eq 1 _ (S * T) (by rw [incl_ofAdd_one, gen_one, permU])

end IntervalsTuran.OriginalProof.Section2.ModularGroupPingPong

namespace IntervalsTuran.OriginalProof.Section2.ModularFreeProduct

theorem exists_mulEquiv_freeProduct_quotient_center :
    ∃ e : Monoid.CoprodI (fun i : Fin 2 => Multiplicative (ZMod (i.val + 2)))
        ≃* Matrix.SpecialLinearGroup (Fin 2) ℤ ⧸ Subgroup.center (Matrix.SpecialLinearGroup (Fin 2) ℤ),
      e (Monoid.CoprodI.of (M := fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))) (i := 0)
          (Multiplicative.ofAdd 1)) = QuotientGroup.mk ModularGroup.S ∧
      e (Monoid.CoprodI.of (M := fun i : Fin 2 => Multiplicative (ZMod (i.val + 2))) (i := 1)
          (Multiplicative.ofAdd 1)) = QuotientGroup.mk (ModularGroup.S * ModularGroup.T) :=
  ⟨ModularGroupPingPong.mulEquiv, ModularGroupPingPong.mulEquiv_of_zero,
    ModularGroupPingPong.mulEquiv_of_one⟩

/-! These two integration lemmas use the actual cusp word from v0.9. -/

theorem cuspGenerator_image :
    ModularGroupPingPong.mulEquiv BassSerreCusp.τ = QuotientGroup.mk T := by
  change ModularGroupPingPong.mulEquiv
    (Monoid.CoprodI.of (M := ModularGroupPingPong.G23) (i := 0) (Multiplicative.ofAdd 1) *
      Monoid.CoprodI.of (M := ModularGroupPingPong.G23) (i := 1) (Multiplicative.ofAdd 1)) = _
  rw [map_mul, ModularGroupPingPong.mulEquiv_of_zero,
    ModularGroupPingPong.mulEquiv_of_one, ← QuotientGroup.mk_mul]
  have hSS : S * S = -1 := by decide
  have hcentral : (QuotientGroup.mk (-1 : SL(2, ℤ)) :
      SL(2, ℤ) ⧸ Subgroup.center SL(2, ℤ)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr
      ((ModularGroupPingPong.mem_center_iff_eq _).mpr (Or.inr rfl))
  rw [← mul_assoc, hSS, QuotientGroup.mk_mul, hcentral, one_mul]

theorem cuspGenerator_preimage :
    ModularGroupPingPong.mulEquiv.symm (QuotientGroup.mk T) = BassSerreCusp.τ := by
  rw [← cuspGenerator_image, MulEquiv.symm_apply_apply]

end IntervalsTuran.OriginalProof.Section2.ModularFreeProduct
