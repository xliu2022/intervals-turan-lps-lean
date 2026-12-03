# Actual cusp-space Hecke spectral expansion

This directory contains a source-preserving slice of
[QudeLeap/Lean-QECert](https://github.com/QudeLeap/Lean-QECert) at the immutable commit
[`c0ff74952c65b48e2ba5430fc4dfa4459d120440`](https://github.com/QudeLeap/Lean-QECert/tree/c0ff74952c65b48e2ba5430fc4dfa4459d120440).
The original namespace `QEC.Coding.TannerLiftedProduct` is retained. The upstream
code is licensed under Apache-2.0; the complete license is included as `LICENSE`.
Per-file source URLs, Git blob IDs, SHA-256 hashes, import mappings, and changes
are recorded in `import-manifest.json`.

## Scope

The root is `LPSCuspHeckeRealSpectrum.lean`. Its raw upstream import closure has
49 project modules. We import 25 new modules (4422 upstream source lines) and
reuse 24 existing modules from `QECertTheta` and the existing `QECert.HeckePolynomial`.
There is no new copy of the shared Hecke polynomial or theta definitions.
The direct closure contains no graph, centered adjacency, quantum-code,
or assumed Ramanujan module, so no mathematical proof tail needed to be cut.

The actual space throughout is Mathlib's
`CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) 2`.
For `N ≠ 0`, prime `p`, and `p.Coprime N`, the code constructs the genuine
complex-linear Hecke endomorphism from the determinant-`p` slash sum. Its
normalization is

\[
(T_p f)(z)=p f(pz)+\frac1p\sum_{j=0}^{p-1} f((z+j)/p),
\qquad
 a_n(T_p f)=a_{pn}(f)+p a_{n/p}(f),
\]

where the second term is zero when `p` does not divide `n`.

The following are proved from the actual forms and operators:

- finite dimension from an injective finite Fourier-coefficient map and a
  congruence Sturm criterion;
- convergence and positive definiteness of the actual Petersson integral;
- self-adjointness of the actual Hecke operator by changes of fundamental
  domain and the two finite coset covers;
- existence of a finite basis of actual cusp forms with real eigenvalues;
- the exact prime-power Fourier coefficient expansion in that basis.

In upstream notation, `lpsCuspHecke_exists_realCoefficientExpansion` gives a
basis `b` and real numbers `eigenvalue i` with the actual eigenvector equation
and, for every actual cusp form `f` and every `r : ℕ`,

\[
 a_{p^r}(f)=\sum_i (b.\mathrm{repr}(f))_i\,
 H_r(\lambda_i)\,a_1(b_i),
\]

where `H₀ = 1`, `H₁ = X`, and `H_{r+2} = X H_{r+1} − p H_r`.
No eigenbasis, positive-definiteness premise, finite-dimensionality premise,
or eigenvalue estimate is supplied by the caller of that theorem.

## Precise remaining arithmetic input

Real eigenvalues and an exact finite expansion do **not** prove
`|eigenvalue i| ≤ 2 * Real.sqrt p`. This slice proves no Ramanujan or Frobenius
bound. The original paper route still needs an arithmetic bound for this
actual Hecke operator, or another proved estimate that implies the actual
cusp coefficient growth. The final conditional theorem from the preceding
checkpoint is not made unconditional by this import.

## Compatibility and verification

The upstream pin is Lean `v4.33.1` with Mathlib
`0df444a360eaa60ab8c11dca51a86af692955474`. This slice uses the existing project pin,
Lean `v4.35.0-rc2` with Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`.
The project pin, dependency caches, and previously verified mathematical
modules are unchanged.

Common source changes are module/public headers, import path rewriting,
source attribution, and restoring upstream `autoImplicit=false` locally.
Individual compatibility repairs are recorded per file in the manifest.

All 25 new modules compiled successfully. Independent exact-type checks
passed. A fresh audit of all 475 declarations from the new source modules,
including 425 theorem declarations and private helpers, found only
`propext`, `Classical.choice`, and `Quot.sound` transitively. Both top-level
spectral expansion theorems were also checked with `#print axioms`.

Evidence is in `verification/hecke-space-result.json`, with build, exact-type,
and full new-slice axiom logs kept separately. The build log retains the two
initial migration errors and their successful repairs; the per-module final
result records all 25 successful compilations. Fourteen deprecation warnings
from retained upstream aliases remain. This status concerns this new slice,
not a fresh rebuild of the whole expanded project.

For the normal Lake environment, build the root module, compile the small
audit core, and then run the two checks:

```bash
lake build IntervalsTuran.OriginalProof.Vendor.QECertHeckeSpace.LPSCuspHeckeRealSpectrum
mkdir -p .lake/build/lib/lean/verification
lake env lean -o .lake/build/lib/lean/verification/HeckeSpaceAuditCore.olean verification/HeckeSpaceAuditCore.lean
lake env lean verification/HeckeSpaceExactTypes.lean
lake env lean verification/HeckeSpaceAxioms.lean
```

The local cached-environment helper `scripts/lean-local.sh` can also compile
these files, in dependency order, with `INTERVALS_TURAN_THREADS=1`.
