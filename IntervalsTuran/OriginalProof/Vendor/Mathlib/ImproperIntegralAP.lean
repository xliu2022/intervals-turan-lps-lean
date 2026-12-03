/-
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler

Selected from Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean at
348837d3aa976624060d7c35c183fff587c5a24a.
Original Git blob: d31ff1510a126f4ddc6d5631752f1ac71cae7ef7.
-/
module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open Real Set MeasureTheory

lemma integral_cexp_neg_mul_Ioi_neg_log {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (-log x), Complex.exp (-s * u) = (x : ℂ) ^ s / s := by
  rw [integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq,
    Complex.cpow_def_of_ne_zero (mod_cast hx.ne'), Complex.ofReal_neg, neg_mul_neg,
    Complex.ofReal_log hx.le, mul_comm s]


