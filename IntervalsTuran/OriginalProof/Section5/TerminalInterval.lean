module

public import IntervalsTuran.OriginalProof.Section5.LimitValues
public import IntervalsTuran.Analysis.TerminalIntervals
public import IntervalsTuran.MainStatement

/-!
# Original Section 5.1: complete joins fill a terminal interval

The combinatorial closure is supplied by the actual complete-join sequence
whose ordinary densities and Lagrangians were proved to have the same limit.
The numerical overlap lemma then supplies the terminal interval. Each value
is realized by the proved general graph-limit theorem.

Author and maintainer: Xizhi Liu.
-/

@[expose] public section

namespace IntervalsTuran.OriginalProof.Section5

open Set

theorem terminalIntervalClaim_of_finite_lagrangian_interval
    {r : ℕ} (hr : 2 ≤ r) {a b : ℝ} (hab : a < b)
    (hI : Icc a b ⊆ {x | FiniteLagrangianLimit r x}) :
    TerminalIntervalClaim r := by
  have hb : b ≤ 1 := (hI ⟨hab.le, le_rfl⟩).le_one
  obtain ⟨δ, hδ, hcover⟩ := exists_terminal_interval_of_join_closed
    (S := {x | FiniteLagrangianLimit r x}) (show 0 < r - 1 by omega)
    (FiniteLagrangianLimit.one r)
    (fun M hM _ hx => hx.completeJoin (by omega) M (by omega)) hab hb hI
  exact ⟨δ, hδ, fun _ hx => (hcover hx).mem_turanSpectrum⟩

end IntervalsTuran.OriginalProof.Section5
