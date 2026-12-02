# Supplemental equation and statement verification

This is a historical report on [paper/UV.tex](../paper/UV.tex). Current expanded-edition counts and source mappings are in the [current source index](current-source.md).

This supplement records mathematical assertions outside the unchanged inventory of named theorem-like environments. The machine-readable ledger is [supplemental-verification.json](../supplemental-verification.json). Its target statuses and the complete-project validation gates are separate: a locally compiled proof does not substitute for the integrated build and transitive axiom audit.

## Source and counting

The supplied archive pins [paper/UV.tex](../paper/UV.tex), an 8,697-line manuscript with SHA-256:

```text
7e9a9aca1a1f2d757ce99614c50e9a05662ca05c969253af29cb3c40d2d9a340
```

Its original inventory has **45 named mathematical results**, all already classified as verified, plus two explicit physical assumptions and one definition. These additions preserve that inventory. They add proofs of separately identified equations and statements; they do not create additional named manuscript theorems.

The earlier conversation concerned a different, expanded 50,828-line manuscript with 199 named results. Its historical classification of 97 verified, 40 partial and 62 pending is not the status of this archive. Neither the old backlog nor proofs for a different source version may be silently transferred to the present source.

The current source has **326 equation labels**. This supplement tracks four identified targets. The current [complete equation review](equation-coverage.md) covers every label and separately records the remaining external and wording obligations; completion of these four targets is not certification of every displayed equation or assertion.

## Status of the four targets

| Source assertion | Mathematical status | Primary endpoint |
| --- | --- | --- |
| [Explicit signed basis certificate](../paper/UV.tex#L2097), `eq:signed-linear-basis-certificate` | Verified; integrated build and complete axiom audit passed | `UV.signed_linear_basis_certificate_exact` |
| [Spatial-wavepacket reflection obstruction](../paper/UV.tex#L3335), the paragraph after `prop:OS-counterexample` | Verified for the actual position-space covariance at every positive local frequency, including zero mass away from zero momentum | `UV.physical_heat_position_reflection_violation_positive_frequency` |
| [Positive spectral mass limit](../paper/UV.tex#L3352), `eq:spectral-obstruction` | Verified; integrated build and complete axiom audit passed | `UV.positive_spectral_obstruction` |
| [Contact norm test](../paper/UV.tex#L6537), `eq:OQED-contact-norm-test` and the following counterexample | Verified for the actual trace-log contact, with exact finiteness equivalence and the positive-limit counterexample | `UV.radialLogdetContactOperator_norm_test` |

**Release validation passed.** Both complete pinned builds and both transitive axiom audits succeeded on the final proof sources. The current root audit covers **4,014 public theorems/lemmas and 8,380 compiled `UV` declarations**; the independent companion covers **258 public theorems/lemmas, 493 `UV` declarations and 7,477 imported Schoenflies declarations**, including its mandatory square-extension anchor. These four supplemental targets contributed **116 public theorem/lemma declarations in 13 modules** in the preceding pass; the later [expanded pass](expanded-verification.md) adds a further 223 declarations in 23 modules. Only `propext`, `Classical.choice` and `Quot.sound` occur as transitive axioms. The [latest pass](remaining-verification.md) adds further proofs and retains the exact full-manuscript limits. Current logs and counts are in [the pass3 evidence](../verification-evidence/pass3/run-summary.json).

## 1. Explicit signed coercivity certificate

[RemainingResidualCertificate.lean](../UV/RemainingResidualCertificate.lean) formalizes the actual quantities appearing in the source:

\[
\gamma_h\geq h_*s_{\min}(C_S)
-\sum_{i:h_i<0}|h_i|\,\|C_i\|_2.
\]

The selected minimum $h_*$, signed unit-sphere minimum $\gamma_h$, and variational smallest singular value $s_{\min}(C_S)$ are represented as actual minima or infima. Their needed attainment, lower-bound properties and positivity are proved. The selected matrix is the literal routing submatrix, and its invertibility is supplied through its nonzero determinant. Cauchy–Schwarz derives the negative-row Euclidean operator bound; summing over the four momentum components lifts the scalar selected-matrix bound to the full routed momentum space.

The exact endpoint requires a nonzero finite loop dimension, an injectively selected square block, and positive residuals on those selected rows. Other residuals may be negative. The proof does not assume its target coercivity estimate.

Additional endpoints are:

- `UV.signed_linear_basis_certificate`: the homogeneous estimate for any nonnegative common lower bound on selected residuals.
- `UV.signed_linear_sphere_of_basis_certificate`: a strictly positive computed certificate supplies the existing sphere-positivity hypothesis.
- `UV.signed_linear_affine_basis_certificate`: the same margin with the explicit external shift cost $\sum_i |h_i|b_i$.

The existing named residual-coercivity proposition retains its original classification. This addition closes the optional explicit numerical certificate previously excluded by its scope note.

## 2. Normalizable spatial reflection witnesses

[RemainingSpatialReflection.lean](../UV/RemainingSpatialReflection.lean) extends the existing smooth positive-time counterexample to actual localized spatial momentum packets. At positive heat depth and positive mass, and for any prescribed center $k_0\in\mathbb R^3$ and radius $R>0$, it constructs a smooth compactly supported packet whose entire support lies in that ball. Its squared norm is finite and strictly positive.

The same construction supplies smooth strictly positive-time probes and real coefficients with a strictly negative reflection quadratic form. The inner time integrals, joint time/momentum integrals and final spatially weighted quadratic form are proved absolutely integrable. The negative value is therefore a genuine integral, rather than an artifact of a totalized nonintegrable integral or an isolated nonnormalizable spatial mode.

[RemainingMasslessSpatialReflection.lean](../UV/RemainingMasslessSpatialReflection.lean) removes the global positive-mass restriction. Its endpoint `UV.heat_schwartz_packet_of_positive_frequency` needs only positive heat depth and positive local squared frequency $\|k_0\|^2+m^2>0$. It constructs an actual Schwartz spatial function with the requested localized Fourier packet and proves its $L^2$ membership. The packet remains in a region of strictly positive frequency. `UV.heat_massless_schwartz_wavepacket_reflection_violation` covers zero mass at every nonzero spatial center, even when the requested neighborhood also contains the origin: the constructed support avoids the zero-frequency point.

[SpatialFourierPairing.lean](../UV/SpatialFourierPairing.lean) proves the literal spatial position/momentum pairing using the physical phase $e^{ip\cdot x}$, including the exact conversion to Mathlib's $2\pi$ Fourier convention and absolute integrability of the relevant spatial products. The covariance's positive Fourier-normalization factor is handled explicitly when transferring signs.

[SpatialHeatIntegrability.lean](../UV/SpatialHeatIntegrability.lean) proves spatial measurability and absolute integrability of the original heat covariance for every real mass, including zero. An integrable three-dimensional Gaussian divided by squared radius controls the only possible singularity. The origin is removed only as a Lebesgue-null singleton; the covariance is not replaced by a different kernel.

[PhysicalHeatFullReflection.lean](../UV/PhysicalHeatFullReflection.lean) completes the actual position-space result. `UV.physical_heat_covariance_eq_iterated_timeFourier` identifies the position kernel with the original iterated spatial/time Fourier covariance. `UV.physical_heat_position_reflection_violation_positive_frequency` constructs smooth strictly positive-time probes, real coefficients and a square-integrable Schwartz spatial function whose physical Fourier transform is localized in the requested momentum ball. It proves a strictly negative real part of the actual position-space reflection quadratic form with the source's spatial normalization $(2\pi)^{-3}$; the time normalization is already included in the covariance. The hypotheses are exactly positive depth, positive requested radius and $\|p_0\|^2+m^2>0$. There is no positive lower mass assumption, and the massless nonzero-momentum case is included.

The transfer uses absolute-integrability and Fubini results, rather than asserting the position/momentum identification. This closes the source's normalizable-wavepacket extension. No interacting reflection-positivity theorem follows from the counterexample.

## 3. Positive spectral mass limit

[RemainingSpectralObstruction.lean](../UV/RemainingSpectralObstruction.lean) defines the actual positive Stieltjes integral in the extended nonnegative reals. For a nonzero positive measure supported on nonnegative spectral parameters, it proves

\[
C_\rho(x)=\int\frac{\rho(ds)}{x+s},\qquad
\lim_{x\to\infty}xC_\rho(x)=\rho([0,\infty))\in(0,\infty].
\]

No finite-total-mass assumption is added. Monotone convergence first handles positive integer energies, and monotonic comparison yields the full real-energy limit. Extended values are retained throughout.

The finite-mass corollary proves actual integrability of the spectral kernel before expressing the limit through its real integral. The infinite-mass real-integral corollary explicitly assumes that the unsubtracted real covariance exists at every positive energy and then proves divergence of its scaled value to positive infinity. The primary extended theorem does not require that finiteness hypothesis.

`UV.no_positive_spectral_representation_of_damping` applies the mass limit to exclude every profile

\[
\frac{F(x)}{x+m^2},\qquad F(x)\longrightarrow0,
\]

as a nonzero unsubtracted positive spectral covariance. It requires neither a decay rate nor finite total spectral mass. This is an obstruction for the specified covariance; it does not construct or exclude every possible completed physical two-point function.

## 4. Exact contact norm and the positive-limit counterexample

The contact proof is assembled from separate operator, integration and source-identification components:

- [RadialRankOneNorm.lean](../UV/RadialRankOneNorm.lean) proves the exact Euclidean operator norm of the radial rank-one perturbation, using its radial and tangential action.
- [RemainingRadialIntegral.lean](../UV/RemainingRadialIntegral.lean) proves nonnegative Haar polar integration and the exact square substitution. Its exterior endpoint assumes continuity only on the exterior squared-radius ray; it adds no regularity condition inside the cutoff.
- [RemainingContactNorm.lean](../UV/RemainingContactNorm.lean) identifies the Hessian and reference-subtracted trace-log contact tensor for explicit derivative data, assembles its Fourier-normalized norm integral, and proves the exact integrability criterion.
- [RemainingContactSource.lean](../UV/RemainingContactSource.lean) constructs the actual operator from the trace-log variation columns and derives all derivative and measurability data directly from a positive $C^2$ multiplier on the source exterior interval. No Hessian formula or derivative profile is assumed.
- [OperatorComponentIntegrability.lean](../UV/OperatorComponentIntegrability.lean) supplies the finite-dimensional equivalence between operator integrability and integrability of every actual matrix component.
- [RemainingContactExample.lean](../UV/RemainingContactExample.lean) verifies the source's explicit positive-limit counterexample.

Writing

\[
H(u)=\max\{|h'(u)|,\ |h'(u)+2u h''(u)|\},
\]

the completed source endpoint `UV.radialLogdetContactOperator_norm_test` is exactly

\[
\int_{\|k\|>R}\frac{d^4k}{(2\pi)^4}\,
\|\Delta J_F(k)\|_2
=\frac{e^2}{2\pi^2}\int_{R^2}^{\infty}uH(u)\,du.
\]

Both sides are nonnegative extended integrals. The identity includes infinite values and zero charge. Its hypotheses are a positive $C^2$ multiplier on $(u_0,\infty)$, positive reference mass, a nonnegative cutoff radius, and $u_0<R^2$. The derivatives in $H$ are derivatives of the actual negative logarithm $h=-\log F$, and the operator is reconstructed directly from the actual reference-subtracted trace-log variations.

`UV.radialLogdetContactOperator_integrable_iff` and `UV.radialLogdetContactDifference_integrable_iff` give the exact equivalence between finiteness of the radial norm integral, operator integrability and absolute integrability of every contact component. These equivalences require $e\ne0$, as in the source's contact-obstruction hypotheses. The finite-dimensional component equivalence is proved, not supplied as an extra norm-equivalence hypothesis. The norm is the actual Euclidean operator norm.

For the source example

\[
h(u)=1-\frac1{1+u},\qquad F(u)=e^{-h(u)},
\]

the local proof derives the exact first and second derivatives, proves $F(u)\to e^{-1}>0$, and proves $0\leq u^2h'(u)\leq1$ for $u\geq0$. Nevertheless, its exact radial/tangential profile satisfies

\[
\int_R^\infty uH(u)\,du=\infty\qquad(R\geq0).
\]

The proof bounds the reciprocal tail by four times $u/(1+u)^2$ and uses the exact failure of reciprocal integrability. Thus the counterexample supports the source's warning: a nonzero limiting multiplier and bounded trace flux do not supply absolute tensor control.

`UV.nonzero_limit_contact_operator_norm_infinite` transfers this explicit profile divergence to the Fourier-normalized actual radial contact operator at nonzero charge. The source endpoint and its supporting operator, component, radial-integration and example modules all compile without warnings. This closes the exact norm identity, its componentwise finiteness criterion and the source's counterexample to reversing the trace test.

## Review of documented exclusions

The explicit unformalized mathematical phrases in the original `docs/verification.md` and `verification.json` identify the selected-basis certificate, spatial-wavepacket extension and contact norm identity. Those are represented above. The positive spectral obstruction is an additional source equation that was not separately tracked by the named-result inventory.

The same review found several construction or scope obligations. They remain distinct from these supplemental proofs:

- The free-source normalization proof uses the supplied spectral resolutions and their calculus. It does not construct the abstract spectral theorem from bare self-adjointness or extend covariance to unspecified larger observable test spaces.
- Conditional graph estimates require the actual completed numerator, infrared, routing, insertion and sector hypotheses. They do not construct sector covers for arbitrary unspecified actions or a complete vertex family.
- The continuum ST proof retains the invariant anomaly-free expectation, admitted functional domain and relevant convergence hypotheses. It does not construct an interacting measure or a global logarithm. Background and extended-ST identities keep their independent premises.
- A physical baseline mode and a positive physical one-particle channel remain independent identification/existence requirements.
- [OS completion](../paper/UV.tex#L3364) and [cut matching](../paper/UV.tex#L3903) remain explicit physical assumptions. They are not newly introduced trusted project axioms and are not promoted to verified by these additions.
- No convergence of the infinite perturbative series or unconditional physical scattering theorem follows from graphwise finite-order bounds.

That earlier review was limited to documented exclusions. The current labeled ledger covers all 326 equations: 230 are covered and 96 are definitions or explicit hypotheses. The adjacent ledger records 76 covered findings, two external proof dependencies and two wording/convention issues. The unnumbered display ledger records 94 covered expressions, 42 definitions/hypotheses and the same two external dependencies. These inventories overlap. The current report and source ledgers give the exact remaining obligations; completion of this four-target supplement is not a full-manuscript completeness certificate.

## Reproduction and trust

The root project remains on its pinned Lean 4.24.0 and exact mathlib revision. The independent companion proof remains pinned to Lean 4.32.2. No compiled theorem is transported between versions. All final root modules are imported, `UVAudit.lean` has been regenerated, and both complete project builds and audits have passed.

The only permitted transitive axioms remain `propext`, `Classical.choice` and `Quot.sound`. A compiler check and axiom audit establish the formal statements; the source-to-formal-statement correspondence and scope ledger are complementary checks.
