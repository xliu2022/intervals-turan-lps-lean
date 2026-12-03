module

public import IntervalsTuran.OriginalProof.Section3.SmoothSequence

/-!
# Original proof of Section 3

For the paper's admissible parameters `p = 137`, `D = 138`, `k = 30`,
and the harmless rational upper bound `θ = 47/2`, this branch follows
the original proof chain:

* the degree-138 Cayley tripartite gadget and the actual complete outer join;
* the small-class-mass estimate at an actual Lagrangian maximizer;
* replacement of square masses by their Cauchy lower bounds;
* Lemma 3.7, the compact continuous-perturbation expansion;
* Proposition 3.6, with `m_j = 3|Γ_j|` and `c₀ = 1/180`;
* Lemma 3.8, using tail suprema, `sqrt η`, and first threshold crossings;
* Theorem 3.1, with an actual strictly decreasing sequence of finite 3-graphs.

The remaining external input is explicitly `Spectral.SmoothSpectralFamily`:
the original Cayley family and its degree, zero-sum norm bound, divergent
orders, and smooth consecutive order ratios. This branch neither asserts an
inhabitant of that interface nor uses the alternative MGG proof.

In particular, no theorem giving an exact outer Lagrangian is used to replace
the paper's asymptotic maximum-point argument.
-/
