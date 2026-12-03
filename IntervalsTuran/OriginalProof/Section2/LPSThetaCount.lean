/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.OriginalProof.Section2.LPSQuadraticCount
public import IntervalsTuran.OriginalProof.Vendor.QECertTheta.LPSTraceQuadraticForm

/-!
# Identification of the genuine theta coefficients with our representation counts

The two developments use different coordinate types. The equivalence below
matches their actual four integer coordinates and their exact quadratic forms;
it does not identify counts by an additional hypothesis.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2.LPS

open QEC.Coding.TannerLiftedProduct

noncomputable section

theorem lpsTraceQuadraticForm_eq_return (q : ℕ) (t : LPSQuaternion) :
    lpsTraceQuadraticForm q t = returnQuadraticForm q t.a t.b t.c t.d := by
  simp only [lpsTraceQuadraticForm, returnQuadraticForm, Nat.cast_mul, Nat.cast_ofNat]
  ring

def quadraticRepresentationVendorShellEquiv (q n : ℕ) (hq : 0 < q) :
    QuadraticRepresentation q n ≃ ↥(lpsTraceQuadraticShell q (137^n)) where
  toFun x := ⟨⟨x.val.1, x.val.2.1, x.val.2.2.1, x.val.2.2.2⟩, by
    apply (mem_lpsTraceQuadraticShell_iff hq _).mpr
    simpa only [lpsTraceQuadraticForm_eq_return, Nat.cast_pow, Nat.cast_ofNat]
      using x.property⟩
  invFun t := ⟨(t.val.a, t.val.b, t.val.c, t.val.d), by
    have ht := (mem_lpsTraceQuadraticShell_iff hq t.val).mp t.property
    simpa only [lpsTraceQuadraticForm_eq_return, Nat.cast_pow, Nat.cast_ofNat] using ht⟩
  left_inv _ := rfl
  right_inv t := Subtype.ext (LPSQuaternion.ext rfl rfl rfl rfl)

theorem lpsTraceQuadraticShell_card_eq_representationCount (q n : ℕ) (hq : 0 < q) :
    (lpsTraceQuadraticShell q (137^n)).card = quadraticRepresentationCount q n := by
  rw [quadraticRepresentationCount,
    Nat.card_congr (quadraticRepresentationVendorShellEquiv q n hq),
    Nat.card_eq_fintype_card, Fintype.card_coe]

theorem coeff_lpsTraceThetaSeries_eq_representationCount (q n : ℕ) (hq : 0 < q) :
    PowerSeries.coeff (137^n) (lpsTraceThetaSeries q) = quadraticRepresentationCount q n := by
  rw [coeff_lpsTraceThetaSeries, lpsTraceQuadraticShell_card_eq_representationCount q n hq]

end

end IntervalsTuran.OriginalProof.Section2.LPS
