# Expanded mathematical verification and complete equation review

This is a historical report on [paper/UV.tex](../paper/UV.tex). Current expanded-edition counts and source mappings are in the [current source index](current-source.md).

> Historical report for the preceding 23-module, 223-theorem pass. Its counts and open-equation list describe that delivered snapshot. See [the current report](remaining-verification.md) for the latest proofs, audits and exact remaining obligations.

This pass adds **223 public theorem/lemma declarations in 23 Lean modules** to the previously delivered repository. Both pinned projects passed their integrated builds and complete transitive axiom audits. The root project now contains **2,510 public theorem/lemma declarations and 5,480 audited `UV` declarations**.

The review also changes how coverage is reported. The earlier inventory covered 45 named results and four supplemental targets. This pass reviews **all 326 distinct equation labels**, with an explicit record for each displayed statement. It also records **36 significant assertions in adjacent prose**. The manuscript has not been edited.

## What is and is not covered

| Equation classification | Count | Meaning |
| --- | ---: | --- |
| Covered | 147 | The displayed conclusion is supported by the cited Lean statements. |
| Definition or hypothesis | 93 | Notation, conventions, or source assumptions; these are not proof successes. |
| Conditional scope | 24 | A component or narrower case is proved; the remaining scope is stated explicitly. |
| Gap | 62 | The displayed conclusion has not been established in Lean. |

All 45 named mathematical results retain their verified status under the hypotheses recorded in [the named inventory](claims.md). Their complete statements were rechecked, including the distinction between a result and additional assertions in its proof discussion. The two explicit physical assumptions and one definition remain separate.

These inventories overlap. A named theorem may have a verified conclusion while a different proof route, an extra example, or a nearby stronger asymptotic formula remains unformalized. The 223 new declarations include supporting lemmas and must not be read as 223 independent manuscript findings. The separate Jordan inventory also contains ported material, so its counts are not added to the root count as unique results.

**The manuscript is not fully Lean-verified.** There are 86 equation entries with incomplete or absent coverage, plus the separately listed adjacent assertions. The adjacent list contains 33 gaps and three conditional entries, some overlapping equation-level obligations; it is not an additional count of independent theorems. A gap records missing formalization, not a mathematical disproof. The label inventory is exhaustive; the prose list is an explicit review of significant adjacent claims rather than a mechanical enumeration of every sentence.

The complete source-to-proof mapping and remaining obligations are in [equation-coverage.md](equation-coverage.md) and [equation-coverage.json](../equation-coverage.json).

## New verified mathematics

### Kernel laws, sharp moments, and actual integrals

The logarithmic endpoint example is formalized using the literal printed density

\[
\rho_r(d\tau)=\mathbf 1_{(0,e^{-1})}(\tau)
\frac{\tau^{r-1}}{\log^2(1/\tau)}\,d\tau.
\]

The change of variable has its actual Jacobian. The endpoint inverse moment is exactly one, and every strictly higher inverse moment diverges. For the source's nonnegative parameter range the measure has finite nonzero mass, no atoms, no positive support gap, every exponential moment, and an entire complex Laplace transform. Divergence is expressed with extended nonnegative integrals, not a default value of a nonintegrable ordinary integral.

The general Laplace–Mellin identity is proved in extended form:

\[
\int_0^\infty z^{\beta-1}\Phi_+(z)\,dz
=\Gamma(\beta)M_\beta,\qquad \beta>0.
\]

Here the general `positiveLaplace` integral is restricted to positive heat times. The separate source-facing theorem identifies it with the full representing law under the actual support conditions. For a finite representing measure with transform \(e^{-z^r}\), the proof derives the absence of an atom at zero from decay and establishes

\[
M_\beta=\frac{\Gamma(\beta/r)}{r\Gamma(\beta)}.
\]

This does not construct a general positive stable representing measure for arbitrary \(r\); that existence assertion remains explicit in the coverage ledger.

The actual gamma probability law for \((1+z/b)^{-\nu}\) is constructed. Its Laplace transform, absence of atoms and absence of a positive support gap, exact inverse moments, and sharp threshold are proved:

\[
M_\beta=b^\beta\frac{\Gamma(\nu-\beta)}{\Gamma(\nu)}
\quad(0<\beta<\nu).
\]

For every \(\beta>0\), the moment is finite if and only if \(\beta<\nu\); it is infinite at and above the threshold. Here \(b,\nu>0\).

The full exponential-moment value and strict threshold are included. Finite positive Dirac mixtures receive their own probability, transform, inverse-moment, and support-gap proofs.

The sharp moment-power bound is derived for arbitrary positive real exponents and \(z>0\). The full representing law is finite, supported on nonnegative heat times, and has no atom at zero; the real-valued form assumes \(M_\beta<\infty\):

\[
\Phi(z)\leq (\beta/e)^\beta M_\beta z^{-\beta}.
\]

For the literal normalized square-root kernel, every positive real power has the exact integral

\[
\int_0^\infty F_{a,M}(u)^p\,du
=\frac{2}{p^2a^2}+\frac{2M}{pa},
\qquad a,p>0,\quad M\geq0.
\]

This yields the actual massless Ward coefficient, its massive upper bound, and strict inequality for positive physical mass and nonzero charge. The theorem uses the existing `qedKappa` definition and retains the Fourier constants.

### Graph and radial estimates

The anisotropic selected-line bound now retains the actual massive \(Q_0+Q_d\) moments. It constructs the routing from a nonzero selected determinant and proves the exact \(|\det C|^{-4}(2\pi)^{-4L}\) factor. Neither one-line nor graph integrability is added as an assumption; both follow from the source's highest line-specific inverse moments and complete numerator/unselected-factor envelope.

The radial \(J\) integral has exact endpoint evaluations, its actual right limit, and every finite signed Taylor enclosure. The printed cubic expansion has an explicit fourth-order remainder bounded by \(1663200u^4/a^{12}\). The separate error-function closed form and dimensionless scaling identity remain separately tracked.

The spectral-volume theorem works for an arbitrary positive measure. The full weighted sublevel estimate and exponential damping imply absolute integrability, convergence of the shell series, and its floor-cutoff tail. Those complete weight and volume hypotheses are retained; no concrete medium or diagram is supplied by this abstract estimate.

### Geometry, carrier calculus, BRST algebra, and local analytic identities

New geometry proofs establish the literal affine locked embedding, transverse-projection equivalence, pullback quadratic form, and positive clock-change Jacobian. The carrier module adds the directed embedding, declared reality, comparison adjoint, conjugation-compatible functional calculus, and finite regulated inverse algebra.

The BRST additions prove the full coupling-order recursion, the odd gauge-fermion sign, and the ordered noncommuting ghost inverse. They do not turn assumed abstract nilpotence into a proof of the concrete non-Abelian gauge/ghost/matter calculation; that separate source equation remains open.

The finite-regulator Feynman-parameter integral is proved for the actual complex denominators and shifted four-dimensional Lorentz quadratic form. The result preserves a common nonzero regulator. It does not interchange a regulator limit with an integral or establish a distributional boundary formula.

The massless stable coefficient has the literal principal-sheet Puiseux expansion

\[
\frac{e^{-a\sqrt{-z}}}{z}
=\frac1z+\frac a{\sqrt{-z}}+O(1),
\]

with an explicit uniform remainder bound. The separate nonmeromorphic-germ conclusion is recorded as unproved. Local Laurent inversion now gives an actual analytic reciprocal extension, a simple zero, the inverse-residue derivative, and finite Dyson/tree matching. Physical star-unitarity is connected to the normalizable-state optical identity and a convergent Hilbert-basis resolution; the distributional phase-space normalization is still separate.

### Actual poles, residues, and contour certification

This pass closes a substantive connection in the earlier response estimate. The old norm theorem bounded a defined null-vector functional. The new proofs establish that functional as the derivative of the actual source pole family.

Jacobi's formula is proved for the actual finite determinant, including singular matrices. On a nonsingular contour it identifies the logarithmic derivative with

\[
\operatorname{Tr}(K^{-1}K').
\]

Consequently, the already constructed divisor count and root moment now satisfy the printed trace-contour formulas. A certified quadrature error and strict near-integer margin prove that the count equals one; a floating-point approximation alone is not a premise sufficient for the result.

A nonzero cofactor proves that the kernel is one dimensional. This derives the rank-one adjugate factorization rather than assuming it. Jacobi's formula fixes the normalization and gives the actual inverse and observable residues, including the constructed holomorphic regular part:

\[
K(z)^{-1}=\frac{v w^\dagger}
 {(w^\dagger K'(z_0)v)(z-z_0)}+H(z).
\]

Differentiating the actual finite-pencil root equation proves the pole quotient and connects it to the contour-constructed `matrixPoleRoot`. The Schur estimate is then assembled with the actual first-order rates. For the separately admitted operator realization, the proof instead differentiates actual root/null-vector branches satisfying the operator equation and cancels the null-vector derivative with the left functional. The derivative formula is a conclusion; it is not part of the admission data. Construction of an infinite-dimensional Fredholm realization remains outside the claim.

The finite-node contour test uses the actual Euclidean operator norm and variational least singular value. It derives the bound between nodes from the derivative along the intervening circle arc. The finite minimum minus \(Lh\) then certifies whole-circle invertibility and the strict perturbation margin. The separate interior count still needs its own certificate.

## Remaining work

The full ledger supplies an exact source anchor, supporting constants, and a scope explanation for every entry. Principal remaining groups are:

- **Distributions and boundary values:** Fourier delta normalization, principal-value/delta identities, complete directed line prefactors, stable rim limits, several discontinuity formulas, and physical phase-space normalization.
- **Alternative weighted-Gaussian proof route:** weighted least-squares completion, Cauchy–Binet/Cramer convex-mixture formulas, determinant and inverse-norm estimates, and the literal appendix Gaussian/Schwinger formulas. The independently proved global convergence conclusion does not establish these intermediate formulas.
- **Concrete gauge and functional identities:** non-Abelian generator-level nilpotence, background functional-calculus inertness, regulated or reduced ST identities, background Ward and Nielsen equations, and additional graded BV/Grassmann/Berezinian assertions.
- **Scalar and Ward refinements:** special-function closed forms, exact discontinuities and several asymptotic/coefficient identities, the massless common-cutoff extension, stronger small-momentum orders, longitudinal-vertex details, tensor classification, and several finite-ball intermediate bounds.
- **Examples and numerical certificates:** diagram-specific numerator and infrared estimates, printed decimal values, some explicit counterexamples, and isolated scaling or decay-at-infinity claims. Exact formulas and general sufficient bounds do not by themselves certify each numerical illustration.
- **Construction obligations:** general stable-law existence and its additional moment/support assertions, and unspecified completed operator/field realizations. The source's physical completion and cut-matching assumptions remain assumptions.

The ledger does not infer unconditional scattering, convergence of an infinite perturbative series, or construction of an anomaly-free interacting measure from graphwise bounds.

## Proof modules added in this pass

| Module | New public theorems/lemmas |
| --- | ---: |
| `AdditionalActualMomentEnvelope` | 6 |
| `AdditionalBRSTAlgebra` | 7 |
| `AdditionalCarrierCalculus` | 23 |
| `AdditionalEndpointMeasure` | 18 |
| `AdditionalLockedGeometry` | 23 |
| `AdditionalMomentPower` | 5 |
| `AdmittedPoleDerivative` | 3 |
| `ContourMeshCertificate` | 8 |
| `EffectiveRadialEndpoints` | 4 |
| `FeynmanParameterIdentity` | 6 |
| `FiniteHeatMixture` | 12 |
| `KernelPowerIntegral` | 11 |
| `LaplaceMellinMoments` | 10 |
| `LocalLaurentInverse` | 10 |
| `MasslessBranchExpansion` | 7 |
| `MatrixJacobi` | 7 |
| `MatrixNullPole` | 10 |
| `MatrixNullVectors` | 5 |
| `MatrixTraceContour` | 6 |
| `PhysicalOpticalIdentity` | 8 |
| `PowerKernelMeasure` | 20 |
| `RadialEndpointExpansion` | 7 |
| `SpectralVolumeCertificate` | 7 |
| **Total** | **223** |

## Verification and reproduction

All 23 modules are imported into `UV.lean`. The default root build uses `autoImplicit=false` and `warningAsError=true`. Its generated audit checks every public theorem/lemma, every compiled `UV` declaration, and their transitive proof dependencies.

| Pinned project | Public theorems/lemmas | Audited `UV` declarations | Additional imported declarations |
| --- | ---: | ---: | ---: |
| Root, Lean 4.24.0 | 2,510 | 5,480 | — |
| Independent Jordan companion, Lean 4.32.2 | 258 | 493 | 7,477 Schoenflies declarations |

The only observed transitive axioms are Lean's standard `propext`, `Classical.choice`, and `Quot.sound`. No proof placeholders, project-specific axioms, or kernel-check bypasses were introduced. Both projects passed their complete build targets; the companion retains its mandatory `Schoenflies.squareExtension` anchor. Proof objects are not transported between Lean versions.

The new `scripts/equations.py` checks the exact source hash, every equation label and line, the adjacent source anchors/ranges, and declaration references. Its compiled mode resolves all 488 root references and the one companion reference in their own environments. Tests confirmed rejection of missing labels, wrong source locations/hashes, nonexistent constants, private constants presented as public, unknown classifications, and a covered entry without a public proof reference. This checker validates inventory integrity; mathematical scope matching remains the explicit review recorded in the ledger.

After preparing the pinned dependencies as described in [README](../README.md), run:

```sh
bash scripts/verify_all.sh
```

This runs both builds, both axiom audits, all source inventories, and compiled equation-reference resolution. The complete logs, command exit codes, module hashes, counts, and named-statement scope review are retained in [verification-evidence](../verification-evidence/README.txt). CI is configured to run the equation checker in the appropriate pinned environment as well.

The unchanged 8,697-line source has SHA-256:

```text
7e9a9aca1a1f2d757ce99614c50e9a05662ca05c969253af29cb3c40d2d9a340
```

The accompanying incremental patch is based on the previous delivered repository, local checkpoint `cdb6a64e7464b5713541bc5386bfb520292bc653`. The complete source archive is provided so that a different local base need not rely on patch offsets or context guessing. Build caches and toolchains are excluded from the archive.
