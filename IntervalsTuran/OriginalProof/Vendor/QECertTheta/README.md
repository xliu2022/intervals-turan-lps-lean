# Genuine LPS theta and cusp-form slice

This directory contains a minimal, audited slice of QudeLeap/Lean-QECert at
commit `c0ff74952c65b48e2ba5430fc4dfa4459d120440`, under Apache-2.0.
The original mathematical namespace is retained. See `import-manifest.json`
for each immutable upstream URL, source hash, destination hash, and change.

The 19-module theta part constructs the actual weight-two Mathlib modular form
on `Gamma0 (16*q^2)`, with underlying function
`jacobiTheta (2*z) * (jacobiTheta ((2*q)^2 * (2*z)))^3`. Its Fourier
coefficients count all integral solutions of
`a^2 + 4*q^2*(b^2+c^2+d^2) = n`.

The full 34-module slice constructs the genuine cusp-form remainder on
`Gamma0 ((4*q)^2)` and proves, for prime `q`, `q % 4 = 1`, odd `p`, and
`q ∤ p`, that its coefficient at `p^(2*n)` is

`representationCount - 4 * sigma 1 (p^(2*n)) / (q * (q^2-1))`.

The final module is intentionally cut after
`coeff_qExpansion_lpsThetaCuspidalRemainder_even_power`. The later QECert
graph/centered-operator trace layer and its unused import are omitted.
The project connects its own actual LPS graph to these concrete coefficients.

This slice does **not** prove the strong arithmetic coefficient-growth estimate
or the LPS Ramanujan bound. Those conclusions are not smuggled in as inputs
to the modular-form construction.

Under the project's pinned Lean 4.35.0-rc2 and mathlib
`065356127b1dc0016f66b7283ce0ce2c4055aa55`, all 34 modules compile. A fresh
import audit checks 1221 actual declarations (1064 theorem declarations),
including private generated declarations; only `propext`, `Classical.choice`,
and `Quot.sound` occur in their transitive axiom closures. Independent checks
also establish the expected Mathlib types, exact coefficients at `p = 137`,
and nonzero cusp-form remainder via a positive first coefficient.

Verification sources and logs are under `verification/QECertTheta*`;
`verification/qecert-theta-verification.json` records their hashes and results.
The only proof compatibility change in the retained slice is an explicit
`Real.pi_nonneg` supplied to one simplification. All other changes are module
visibility, import paths, source attribution, and the documented source cut.
