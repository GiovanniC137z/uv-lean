# Archived manuscript verification and remaining obligations

This report records the independent delivery for the 8,697-line edition in [paper/UV.tex](../paper/UV.tex). Its build totals refer to that snapshot. The [current edition index](current-source.md) tracks the later manuscript on this branch.

The cumulative delivery added 255 proof modules and 1,843 public theorems to the verification branch at `52bdc4882e6d55d8839a8630273c5eae597fce79`. The final pass within that delivery accounts for 219 modules and 1,504 theorems. Its source archive has SHA-256 `fb50fc90202ebc797659d2b42ad70ed856f280ce8f0f58cfabad7452655b3b65`. Applying the cumulative patch to `563629773665051826717c2f8b9221f8824cb4c2` reproduced all 582 snapshot files byte for byte with matching Git modes.

The integrated Lean 4.24.0 build audits 12,313 public theorems and 40,414 compiled UV declarations. The independent Lean 4.32.2 companion audits 311 public theorems, 766 UV declarations and 7,477 Schoenflies declarations. The [current manuscript index](current-source.md) links each of the 326 shared equation labels to the original review and records whether the displayed TeX changed. Fourteen equations received individual current-edition proof mappings after review of their parameters, normalization and sector conventions.

**The labeled-equation proof backlog is closed, but the entire manuscript is not yet Lean verified.** The physical OS reconstruction/operator-locality invocation and the conditional physical crossing invocation remain explicit external proof dependencies. Two wording/convention issues have proved corrections, supplied separately. This distinction is enforced by a strict completeness check.

This pass adds **219 Lean modules and 1,504 theorem declarations**. After integration, the root project contains **4,014 theorems among 8,380 declarations**. The source inventory records **230 covered equation entries**, **96 equation entries classified as definitions or hypotheses**, and **76 covered neighboring findings out of 80 tracked neighboring findings**. These categories are kept separate: defining a model, supplying physical assumptions, or recording a convention is not a mathematical proof success.

The unnumbered-display inventory separately records **94 covered**, **42 definitions or hypotheses**, and **2 unresolved external dependencies**, out of all 138 unnumbered displays. These overlap the equation and named-result inventories.

The work followed the literal manuscript, including its parameter domains, Fourier constants, independent line measures, matrix numerators, endpoint cases and surrounding prose. Several apparent gaps required full constructions rather than another sufficient special case. Others required counterexamples or a clarification of the statement. The original `paper/UV.tex` remains unchanged; two proposed wording corrections are provided separately, with proofs establishing exactly why each distinction matters.

## Coverage accounting

The previous labeled ledger had 147 covered entries, 93 definitions/hypotheses, 24 conditional entries and 62 gaps. Of those 86 incomplete entries, 82 now have full proof mappings. Four displays are correctly identified as definitions of admitted objects: `eq:covariant-H-action`, `eq:physical-L-source-functional`, `eq:OQED-medium-line` and `eq:OQED-completed-skeleton`. They are not counted as proved existence theorems. Conversely, `eq:coordinate-covariance` is promoted from a definition because the actual distribution and its representation identities are now constructed and proved. This explains the final 230/96 split without inflating the proof count by reclassifying assumptions as theorems.

## What is now proved

### Weighted routing, Gaussian integration and graph estimates

The weighted matrix route now starts with the actual full-column-rank routing matrix and strictly positive line widths. Rectangular Cauchy–Binet is proved from determinant multilinearity, including the passage from ordered selections to unordered row subsets. Its weighted Gram specialization gives the exact squared-minor formula. Cramer’s rule then identifies the inverse-defined shift with a convex mixture of actual subsystem solutions; singular minors have zero weight. The completed-square remainder is an explicitly nonnegative sum of residual squares.

These identities feed genuine integral estimates. A positive matrix Gaussian is evaluated through an actual spectral factor and Haar change of variables. Exact radial moments retain the Gamma quotient and arbitrary nonnegative real polynomial degree. The constant term, affine shift, determinant power and inverse operator norm all survive the polynomial numerator bound. Compact external data produce one routing constant uniform over the entire positive width orthant, rather than imposing that uniformity as a premise.

The subsequent proper-time bounds retain every nonselected line factor. Finite-product Fubini and actual integrability yield the printed selected-width product plus the sum with one higher moment factor. Independent heat measures remain independent throughout. Endpoint inverse moments, absence of a zero atom and nonnegative support are stated separately; positive support gaps provide the alternative route. The Gamma expression is used in the manuscript’s positive loop-count setting, so its Euclidean dimension is genuinely positive.

The comparison estimates also retain the distinction between complete vertices and scalar damping. The completed Ward vertex has the explicit quartic ball-exhaustion coefficient and a quantitative cubic remainder. Two-loop external decay, sharp power-bubble examples, comparison-graph degrees and massless-photon infrared estimates are established under their actual source hypotheses.

### Representing laws, sharp moment domains and coordinate covariance

For every \(0<r<1\), the stretched-exponential representing law is constructed. Truncated Lévy measures give normalized compound-Poisson laws with calculated Laplace transforms. A compactification, a common limit for continuous test integrals and Riesz representation produce the limiting probability measure; the unwanted compactification endpoint is excluded before the inverse coordinate map is applied. Thus neither existence of the law nor its target transform is an assumption.

The constructed law has the exact Gamma inverse moments for every positive order, no zero atom and positive mass arbitrarily close to zero. Its positive \(p\)-moment is finite exactly when \(p<r\), including a proof of divergence at \(p=r\). Every positive exponential moment is infinite. Extended nonnegative integrals establish these divergence statements, avoiding the convention that a nonintegrable Bochner integral evaluates to zero.

The endpoint \(r=1\) is uniquely the point mass at one: normalization is derived from the transform, and its values at one and two force zero variance of \(\exp(-\tau)\). The general stable branch claim now excludes every meromorphic germ agreeing even only along the positive real ray. Translation and nonzero scalar multiplication give the corresponding intrinsic obstruction for the normalized massive profile at \(-\mu^2\).

The kernel table is supported by actual measures and continuations. Finite atomic mixtures with the source normalized positive weights and strictly positive depths have entire transforms and finite exponential moments of every positive order. Their sharp gap is the minimum depth, and they cannot equal a rational function. The strictly positive depths and normalized nonzero measure exclude the constant transform of a zero-time point mass or zero measure. The power family has the integer-pole/noninteger-branch dichotomy. The geometric law has its exact inverse-moment series, sharp exponential-moment domain and complete pole set. Mixing, translating and truncating laws are genuine measure operations. Truncation is normalized only when its retained mass is nonzero, as required for that normalization to exist.

The initial coordinate-space formula is proved on the full Schwartz test space for every finite positive law supported on nonnegative times. It permits zero-time atoms, divergent inverse moments and the massless case \(m=0\). The covariance is an actual continuous linear functional, and its Fourier, line-average and nested heat representations agree with the printed normalization. Absolute integrability is proved before the exchanges. Under exactly the later no-zero-atom, finite inverse-first-moment and positive-depth hypotheses, the same distribution is identified with the ordinary continuous covariance. The coincidence bound, massless equality and stable-half constant follow for that representative.

### Scalar loops, boundary values and Ward identities

The scalar calculations now link the original loop integrals to their parameter and closed forms. They include the exact radial error-function evaluation, two-line Tonelli formula, effective-block Schwinger formula, Gaussian width substitution and its true Jacobian, and the principal complex exponential integral. Endpoint-uniform majorants justify the complex parameter formulas and boundary limits. The Gaussian zero-momentum expression has both small-argument logarithmic and large-argument asymptotics, with explicit estimates.

The literal standard-bubble upper-rim closed form, its discontinuity and the scalar symmetry-factor normalization are explicit endpoints. The actual scalar momentum Hessian is connected to the absolutely integrable gradient-product tensor. The heat-law concentration estimate, uniform moment/derivative bounds and exact Ward tail helper inequalities are also exported. For \(m>0\), the Green heat density is identified almost everywhere with the actual constructed Green measure; no finite value at its singular origin is claimed.

For the source parameters \(a,M,m>0\), the first two nonconstant scalar Taylor coefficients are connected to the actual radial derivatives, with the source constants

\[
b_1=-\frac{1}{32\pi^2}\int_0^\infty u^2f'(u)^2\,du,
\qquad
b_2=\frac{1}{192\pi^2}\int_0^\infty u\bigl(2f'(u)+uf''(u)\bigr)^2\,du.
\]

The zeroth coefficient, strict signs and inequality \(b_1^2\le 2b_0b_2\) are proved for the actual coefficient definitions. The derivative-square expansions use a constructed positive width measure and justified Fubini, rather than assuming a formal integration-by-parts answer.

The Ward analysis keeps a common cutoff until the difference is formed. It covers finite balls, the exact boundary error and the massless local-integrability extension. The power-family example demonstrates why separately shifted terms need not be integrable even when the unsplit difference is. The derivative obstruction has its actual integration-by-parts identity and boundary decay. The small-momentum result derives the linear coefficient and a genuine \(O(|Q|^3)\) remainder from the stated third-derivative control. In the Gaussian case, the required differentiability and integrable majorant are proved explicitly, yielding the nonzero-charge violation and exact exponential-integral coefficient.

Distributional boundary results retain the finite regulator until the limit. Local Plemelj formulas, weighted numerators and the stable-half global invariant-axis jump are tested against actual admissible functions; the latter includes the spacelike tail and branch endpoint as well as the regular massive shell. Gaussian directed jumps and absorptive coefficients cover the full real invariant axis before their open-cut specializations. These coefficient identities do not assert a separate arbitrary four-dimensional pullback or a completed-graph numerator formula.

The two-particle phase-space coefficient is derived from the actual on-shell momentum measure, its energy pushforward, both energy denominators and the Fourier normalization. An explicit spatial isometry transports the axial computation to arbitrary total spatial momentum. The unit-vertex Clifford current trace and transverse projection then recover the QED reference spectrum, independently matched to the analytic logarithmic boundary. Future-observer and orientation selectors are derived from explicit momentum inequalities.

### Gauge algebra, finite Grassmann calculus and continuation

The algebraic proofs retain graded order and signs. They establish BRST nilpotence on generators and its extension, the BV generator/master identities, the regulated insertion and reduced Slavnov–Taylor identities, Nielsen coefficient identities and their carrier reconstruction. Functional statements retain the source’s admitted common differentiability domains, compatible branches and invariant expectation or measure. They do not construct an unspecified continuum functional integral.

Finite Grassmann logarithm termination is now derived in the actual exterior algebra. The canonical scalar body is an augmentation homomorphism; a multiplicative degree filtration proves that every zero-body element has its \((n+1)\)-st power zero. A nonzero body gives an invertible full element. Consequently the actual local logarithm series terminates, including the arbitrary compatible local branch used by the manuscript, without an extra nilpotence or invertibility assumption.

Actual Berezin top-coefficient integration and mixed even/odd change of variables are constructed. Orthogonal covariance and Ward transversality derive the tensor decomposition rather than assuming its ansatz. Fourier locking is an equality of continuous functionals on the full ambient Schwartz space, with an actual measure-preserving shear and exact normalization. Starting from the source's unique simple baseline root and analytic family, the boundary-invertibility margin propagates zero count one, simplicity and a continuous root across the full parameter square. The continued root and its global continuity are derived; the baseline hypotheses are retained.

Physical reconstruction remains explicitly conditional. Complete character coefficients keep their separate prescriptions and numerators. The optical identity follows from supplied physical unitarity and complete positive state resolution, including the actual continuum \(L^2\) and channel sums. It does not manufacture asymptotic states, LSZ limits, or a momentum-conservation distribution from an arbitrary unitary operator. The medium-line and completed-skeleton displays remain model definitions.

## Exact numerical certificates

The four Ward benchmarks are certified for \(a=m=1\), with nonzero charge \(e\). The entries bound the actual \(\kappa/e^2\), and each printed value has error strictly below \(5\times10^{-13}\).

| \(M\) | Strict lower bound | Printed value | Strict upper bound |
|---|---:|---:|---:|
| 0 | 0.00377474573795 | 0.003774745738 | 0.00377474573801 |
| \(1/2\) | 0.00819673039897 | 0.008196730399 | 0.00819673039924 |
| 1 | 0.01335774831474 | 0.013357748315 | 0.01335774831476 |
| 2 | 0.02460248426193 | 0.024602484262 | 0.02460248426205 |

An actual substitution reduces each integral to an exponentially weighted rational function. Integer polynomial residuals, exact factorial moments and proved rational bounds for \(\pi\) enclose the remainder. These are kernel-checked rational inequalities, without floating-point premises or `native_decide`. Separate certificates cover the radial benchmarks and the normalized Gaussian bubble, including

\[
0.0005318466124095473<B_{t,E}(0)\big|_{t=m=1}<0.0005318466124095474.
\]

## Two source wording and convention issues

**The full massless covariance multiplier need not be bounded.** The bounded quantity is the Laplace profile. With the permitted law \(\rho=\delta_0\) and \(m=0\), the displayed full multiplier is \(|q|^{-2}\), unbounded on nonzero momenta near zero. Lean proves this counterexample. The distributional Fourier and heat statements remain valid because that multiplier is locally integrable in four dimensions and has temperate growth. `docs/proposed-manuscript-clarifications.diff` makes that distinction explicit; the false full-multiplier reading is not counted as verified.

**The Berezinian statement needs an even-volume convention.** For an oriented Berezin volume, the source signed inverse Berezinian is correct. For positive real Lebesgue measure on the even block and fixed odd ordering, the ordinary block-diagonal factor is

\[
|\det T_{\bar0}|^{-1}\det T_{\bar1}.
\]

The factors agree for orientation-preserving even blocks and differ in sign for orientation-reversing ones. Both laws are proved, and an actual one-dimensional reflection integral disproves interpreting the signed formula as a positive-measure law. `docs/proposed-manuscript-clarifications.diff` states both conventions; it does not replace the manuscript’s admitted continuum determinant prescription.

## Two external theorem dependencies remain unverified

The source's OS-completion assumption is an assumption about completed Schwinger functions: reflection positivity, covariance, joint symmetry, normalization and the original OS-II arity-linear growth estimate. Clustering is an additional source assumption only when vacuum clustering or uniqueness is invoked. The subsequent Hilbert/Wightman reconstruction and spacelike operator commutator are conclusions drawn from cited reconstruction theorems. They are not additional assumptions. The earlier inventory wording that conflated these was corrected.

A read-only investigation examined the public `xiyin137/OSreconstruction` package at commit `cf0904e34a7c146a9f312f601e3707dca4a87697`. Its original-coordinate growth contract matches the source form, but its public reconstruction interface requires clustering without qualification and treats one scalar Wightman distribution family. Its public package explicitly excludes the full field-operator/GNS reconstruction endpoint needed for the manuscript's mixed-observable commutator. Internal Hilbert quotient constructions exist; that does not establish the missing operator domains, correlation realization and operator locality. The package was inspected for compatibility, not imported or certified by this repository. A narrower clustered-scalar wrapper would not close the source claim.

The conditional crossing display is also not a checked physical scattering theorem. It presupposes a completed physical reconstruction, suitable stable asymptotic states and LSZ limits, an admissible connected analytic channel domain, and identification of its boundary values with the physical amplitudes. The cited two-particle invocation requires a strictly positive physical gap above the vacuum for all nonvacuum physical states, not just massive external particles; a massless physical channel lies outside it. That domain theorem and a formal derivation of the actual channel relation are outside the current proof closure. The source explicitly assumes boundary identification separately; a holomorphy theorem for a finite graph does not discharge these physical dependencies. Defining crossing to be the already assumed conclusion would not provide a proof.

Both findings remain `gap` in the adjacent-finding ledger and `external_dependency` in the unnumbered-display ledger. Neither has been replaced with a project axiom or silently strengthened hypothesis. Consequently the all-manuscript completeness command must report incomplete, even when every implemented Lean proof, reference and axiom check passes. The exact reviewed contracts and attempted dependency search are recorded in `verification-evidence/pass3/external-os-contract-review.json` and `external-crossing-review.json`.

## Proof navigation and evidence

The equation and neighboring-finding ledgers give exact theorem references and source anchors. Useful entry modules are:

| Topic | Entry modules under `UV/` |
|---|---|
| Weighted matrices and independent parameter envelopes | `WeightedBasisMixture`, `CompactWeightedGaussian`, `TauEnvelopeIntegrability` |
| Stable existence, sharp moments and endpoints | `GeneralStableLaw`, `StablePositiveMomentRange`, `StableEndpointPointMass`, `GeneralStableBranchObstruction` |
| Kernel table and support operations | `KernelSupportOperations`, `FiniteHeatNonrational`, `PowerKernelBranch`, `GeometricKernelTable`, `MassiveProfileBranchObstruction` |
| Full weak and ordinary coordinate covariance | `CoordinateWeakHeatIdentity`, `CoordinateLineAverage`, `CoordinateOrdinaryDistributionBridge` |
| Scalar coefficients and boundary distributions | `ScalarDerivativeCoefficients`, `ScalarZerothRadialCoefficient`, `StableGlobalDiscontinuity`, `GaussianFullRealBoundary` |
| Ward formulas and numerical certificates | `MasslessWardCommonCutoff`, `WardSmallQFormula`, `GaussianWardViolation`, `WardNumericalBenchmarks` |
| Actual phase space and QED reference | `ObserverTwoBodyPhaseSpace`, `QEDPhaseSpaceSpectrum`, `QEDFullSpectralAxis` |
| Graded identities and finite Grassmann logarithms | `RegulatedSlavnovTaylor`, `ReducedSlavnovTaylor`, `FiniteExteriorNilpotence`, `FiniteExteriorLogarithm` |
| Fourier locking and root continuation | `FourierLockingTempered`, `CommonBaselineContinuation` |

Independent source-scope review checked constructions, endpoint domains, exact constants, genuine integral convergence and whether any conclusion had become a premise. It exposed the additional stable, massive-profile and finite-mixture endpoints described above, which received separate proofs. Definitions, physical admissions, and the two wording issues remain visible in the inventory instead of inflating the proof count.

## Final validation

Both complete pinned Lake builds and the independent transitive axiom audits passed on the delivered proof sources. The root uses Lean 4.24.0 and reports **4,014 public theorems/lemmas and 8,380 compiled UV declarations**. The Jordan companion uses Lean 4.32.2 and separately reports **258 public theorems/lemmas, 493 UV declarations and 7,477 imported Schoenflies declarations**, including its mandatory square-extension anchor. Its port-provenance check matches the current original root sources.

Both projects use `autoImplicit = false` and treat warnings as errors. The only transitive axioms found are `propext`, `Classical.choice` and `Quot.sound`. Every cited equation and display reference resolves in its own compiled project; no compiled proof is transported across Lean versions. The unchanged manuscript hash, all 48 named environments, all 326 labeled equations, all 138 unnumbered displays and the four preceding supplemental targets pass their provenance and inventory checks.

After every root proof module compiled, the initial aggregate inventory command exceeded Lean's code-generator recursion limit on its single large array of theorem names. The auditor now checks the same complete inventory in blocks of at most 256 names. An exact comparison confirmed every source theorem is present once, the independent namespace/axiom traversal is unchanged, and the full root gates were rerun successfully. The initial failed attempt is preserved under `verification-evidence/pass3/runtime-recovery/`; the final command records report the actual successful rerun.

The coverage guards also reject a theorem relabeled as an assumption, an assumption counted as a proof, altered source metadata, omitted or altered displays, missing proof references, external obligations disguised as covered entries, and Jordan references assigned to the root environment. These checks use temporary copies and leave the manuscript unchanged.

**The full-scope completeness gate correctly fails.** For `python3 scripts/completeness.py --edition archived`, its exact remaining records are the two external theorem dependencies and the two wording/convention issues described above; the overlapping unnumbered-display gate identifies displays 051 and 055. A successful proof build is therefore not presented as an all-manuscript verification certificate. Detailed command lines, actual exit codes, elapsed times, log hashes, module hashes and the theorem-by-module inventory are in [the pass3 evidence](../verification-evidence/pass3/run-summary.json).

The execution environment was reset before the final checks. The source was recovered from its saved checkpoint, and the earlier source trees were recovered from the exact prior-delivery and original-upload archives. Their new local Git commit IDs are distinguished from the historical task-local IDs in [the recovery provenance](../verification-evidence/pass3/recovery-baselines.json), which also records the archive hashes and extracted file permissions. The recovery did not change the pinned manuscript or the new proof-module hashes.

After preparing the pinned dependencies, run `bash scripts/verify_all.sh` to repeat the proof and provenance gates. Run `bash scripts/verify_all.sh --require-complete` to additionally require every tracked source finding to be resolved; this final condition remains unsatisfied. The optional [manuscript clarification patch](proposed-manuscript-clarifications.diff) is reviewable separately. Adopting it changes the manuscript hash and requires an explicit provenance update and regeneration of every source inventory.
