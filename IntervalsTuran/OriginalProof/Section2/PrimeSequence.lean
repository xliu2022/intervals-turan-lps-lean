/-
Copyright (c) 2026 Xizhi Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import IntervalsTuran.Spectral.PrimeParameters
public import IntervalsTuran.OriginalProof.Vendor.Mathlib.APPrimeNumberTheorem

/-!
# Original proof, Section 2: smooth prime parameters

The arithmetic-progression prime number theorem is supplied by the locally
compiled upstream proof, including its Wiener--Ikehara dependency. It closes
the weighted-counting premise of `Spectral.PrimeParameters`.

In particular, the actual increasing enumeration of primes greater than 137
that are 1 modulo 548 has consecutive ratio tending to one. The exact natural
cubic expression `q * (q^2 - 1) / 2` inherits this property. The identification
of this arithmetic expression with a particular finite group's cardinality
is a separate algebraic theorem, not asserted by the arithmetic bridge.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section2

open Filter Set
open scoped Topology

noncomputable section

/-- The actual AP prime-number theorem in the weighted-counting interface
used by the original spectral construction. No distribution premise remains. -/
theorem primeProgressionLogSum_limit {modulus residue : ℕ}
    (hm : modulus ≠ 0) (ha : residue.Coprime modulus) :
    Tendsto (fun x : ℝ => Spectral.primeProgressionLogSum modulus residue x / x)
      atTop (𝓝 (Nat.totient modulus : ℝ)⁻¹) := by
  classical
  let _ : NeZero modulus := ⟨hm⟩
  have heq (x : ℝ) : Spectral.primeProgressionLogSum modulus residue x =
      ∑ n ∈ (Finset.Ioc 0 ⌊x⌋₊).filter (fun n => n.Prime ∧ n ≡ residue [MOD modulus]),
        Real.log n := by
    unfold Spectral.primeProgressionLogSum Spectral.weightedCounting
    apply Finset.sum_congr
    · ext n
      simp only [Finset.mem_filter, Spectral.primeInProgression]
    · intro n _
      rfl
  apply (Chebyshev.tendsto_sum_log_prime_modEq_div_atTop ha).congr
  intro x
  rw [heq]

/-- Every reduced progression meets all sufficiently large fixed relative
intervals, deduced from the proved AP prime number theorem. -/
theorem multiplicativelyDense_primeProgression {modulus residue : ℕ}
    (hm : modulus ≠ 0) (ha : residue.Coprime modulus) :
    Spectral.MultiplicativelyDenseAtTop (Spectral.primeInProgression modulus residue) :=
  Spectral.multiplicativelyDense_primeProgression_of_logSum_limit hm
    (primeProgressionLogSum_limit hm ha)

/-- The increasing enumeration in any reduced progression is smooth, even
after deleting an arbitrary finite initial segment. -/
theorem primeParameters_ratio_tendsto {modulus residue : ℕ}
    (hm : modulus ≠ 0) (ha : residue.Coprime modulus) (threshold : ℕ) :
    Tendsto (fun n => (Spectral.primeParameters modulus residue threshold (n + 1) : ℝ) /
      (Spectral.primeParameters modulus residue threshold n : ℝ)) atTop (𝓝 1) :=
  Spectral.primeParameters_ratio_tendsto
    (multiplicativelyDense_primeProgression hm ha) threshold

/-- The actual prime sequence for the fixed LPS arithmetic parameter 137. -/
abbrev primeSequence : ℕ → ℕ := Spectral.lpsPrimeSequence

/-- Each term meets the primality, lower-bound and congruence conditions. -/
theorem primeSequence_spec (n : ℕ) :
    (primeSequence n).Prime ∧ 137 < primeSequence n ∧ primeSequence n ≡ 1 [MOD 548] :=
  ⟨Spectral.lpsPrimeSequence_prime n, Spectral.lpsPrimeSequence_gt n,
    Spectral.lpsPrimeSequence_modEq n⟩

theorem primeSequence_mod_four (n : ℕ) : primeSequence n ≡ 1 [MOD 4] :=
  Spectral.lpsPrimeSequence_mod_four n

theorem primeSequence_mod_137 (n : ℕ) : primeSequence n ≡ 1 [MOD 137] :=
  Spectral.lpsPrimeSequence_mod_137 n

theorem primeSequence_strictMono : StrictMono primeSequence :=
  Spectral.lpsPrimeSequence_strictMono

theorem primeSequence_tendsto :
    Tendsto (fun n => (primeSequence n : ℝ)) atTop atTop :=
  Spectral.lpsPrimeSequence_tendsto

/-- Consecutive prime parameters have ratio tending to one, with no AP PNT
or density hypothesis in the theorem type. -/
theorem primeSequence_ratio_tendsto :
    Tendsto (fun n => (primeSequence (n + 1) : ℝ) / (primeSequence n : ℝ))
      atTop (𝓝 1) :=
  Spectral.lpsPrimeSequence_ratio_tendsto
    (primeProgressionLogSum_limit (by norm_num) (by norm_num))

/-- Natural cubic orders before identification with the corresponding PSL2 groups. -/
abbrev orderSequence : ℕ → ℕ := Spectral.lpsOrderSequence

theorem orderSequence_eq (n : ℕ) :
    orderSequence n = primeSequence n * ((primeSequence n)^2 - 1) / 2 :=
  Spectral.pslOrder_eq_standard (primeSequence n)

theorem orderSequence_pos (n : ℕ) : 0 < orderSequence n :=
  Spectral.lpsOrderSequence_pos n

theorem orderSequence_strictMono : StrictMono orderSequence :=
  Spectral.lpsOrderSequence_strictMono

theorem orderSequence_tendsto :
    Tendsto (fun n => (orderSequence n : ℝ)) atTop atTop :=
  Spectral.lpsOrderSequence_tendsto

/-- The exact natural PSL2-style orders are smooth, without a remaining
prime-distribution premise. -/
theorem orderSequence_ratio_tendsto :
    Tendsto (fun n => (orderSequence (n + 1) : ℝ) / (orderSequence n : ℝ))
      atTop (𝓝 1) :=
  Spectral.lpsOrderSequence_ratio_tendsto
    (primeProgressionLogSum_limit (by norm_num) (by norm_num))

/-- A package of the arithmetic prime-parameter conclusions used in Lemma 2.4.
The graph and group construction is kept separate from this arithmetic result. -/
theorem exists_smooth_lps_prime_parameters :
    ∃ q : ℕ → ℕ, StrictMono q ∧
      (∀ n, (q n).Prime ∧ 137 < q n ∧ q n ≡ 1 [MOD 548]) ∧
      Tendsto (fun n => (q n : ℝ)) atTop atTop ∧
      Tendsto (fun n => (q (n + 1) : ℝ) / (q n : ℝ)) atTop (𝓝 1) ∧
      StrictMono (fun n => Spectral.pslOrder (q n)) ∧
      Tendsto (fun n => (Spectral.pslOrder (q n) : ℝ)) atTop atTop ∧
      Tendsto (fun n => (Spectral.pslOrder (q (n + 1)) : ℝ) /
        (Spectral.pslOrder (q n) : ℝ)) atTop (𝓝 1) :=
  ⟨primeSequence, primeSequence_strictMono, primeSequence_spec,
    primeSequence_tendsto, primeSequence_ratio_tendsto,
    orderSequence_strictMono, orderSequence_tendsto, orderSequence_ratio_tendsto⟩

end

end IntervalsTuran.OriginalProof.Section2
