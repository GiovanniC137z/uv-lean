# Archived manuscript obligations and conditional results

## Current source coverage

All 45 named mathematical results have formal proof mappings under the precise hypotheses in the [claim inventory](claims.md) and [named-result ledger](../verification.json). The manuscript also contains two explicit physical assumptions and one definition. Those three inputs remain separate from the proved-result count.

The [labeled-equation review](equation-coverage.md) now classifies all 326 equation labels as 230 covered and 96 definitions or hypotheses, with no labeled equation left in conditional scope or a proof gap. The [unnumbered-display ledger](../display-coverage.json) separately inventories the manuscript's unlabeled displayed expressions. Additional mathematical prose is recorded in the [equation and adjacent-finding ledger](../equation-coverage.json). These inventories overlap; their totals must not be added to obtain a count of independent theorems.

The remaining obligations are two cited physical reconstruction/scattering dependencies and two source wording or convention issues. Their exact source ranges, existing proof support, and limits are recorded in [remaining verification](remaining-verification.md). Consequently the complete manuscript still has unresolved findings even though its named results and labeled equations have formal coverage.

The latest additions address the previously listed weighted least-squares, Cauchy–Binet and Gaussian route; real-degree radial estimates and diagram-specific bounds; general stable-law construction and sharp moment domains; weak coordinate-space heat identities; scalar and Ward derivatives, cutoffs and numerical certificates; actual boundary distributions and phase-space normalizations; and concrete non-Abelian, graded, background, regulated and Nielsen identities. The actual finite exterior algebra now supplies positive-degree nilpotence and finite logarithm termination. These groups are navigation aids, not additional independent completeness claims.

## Two external theorem dependencies

### Physical OS reconstruction and operator locality

The source's OS-completion assumption supplies reflection positivity, Euclidean covariance, joint permutation symmetry, normalization and the original arity-linear OS II \(E0'\) growth condition for completed correlation functions. For a finite observable multiplet, these conditions concern all mixed correlations. Clustering is an additional input only where clustering or vacuum uniqueness is invoked.

The subsequent passage derives a physical Hilbert/Wightman reconstruction, the spectrum condition and local commutativity of reconstructed observables. That derivation is a cited mathematical theorem dependency. Its conclusion has not been inserted among the input assumptions or introduced as a project axiom.

The inspected external OS formalization has a matching original \(E0'\) growth interface, but its available endpoint requires clustering unconditionally, treats one scalar distribution family, and does not construct the full operator-valued observable realization needed for the manuscript's mixed-observable commutator. Closing this obligation requires the joint observable interface, the exact optional-clustering scope, and the operator reconstruction/locality bridge. A scalar distribution theorem under an extra clustering premise does not settle that source statement.

### Physical channel crossing

The source invokes crossing after physical reconstruction, stable asymptotic states and LSZ, an admissible connected analytic channel domain, suitable growth, and identification of the physical boundary values. It distinguishes the cited massive two-particle channel-domain theorem from the separately assumed physical-boundary identification.

The formal development still needs the actual scattering/LSZ objects and a channel relation derived from those exact predicates. A generic holomorphic identity theorem alone supplies neither those objects nor the required connection to physical boundary values. This remains an external cited dependency with an explicit formalization obligation; it is not a verified unconditional scattering theorem.

## Two wording and convention issues

### Bounded profile and the massless covariance multiplier

For a finite positive line measure, its nonnegative Laplace profile is bounded on the Euclidean momentum axis. At \(m=0\), the full covariance multiplier also contains \(1/|q|^2\) and need not be bounded near the origin. A positive Dirac heat law gives an explicit formally proved example.

The actual massless multiplier is locally integrable in four dimensions and defines the stated tempered Fourier covariance. The weak heat and line-average identities include zero-time atoms and require no inverse-moment hypothesis. Under the source's later no-zero-atom, inverse-first-moment and positive-scale assumptions, that same distribution is identified with its ordinary continuous covariance. The outstanding correction concerns the scope of the adjective “bounded” in the introductory sentence.

### Oriented Berezin volume and positive even measure

The signed factor \(\operatorname{Ber}(T^{-1})\) is the oriented Berezin-volume convention. For a positive real measure on the commuting block and a fixed ordering of the odd Berezin integral, an ordinary real block-diagonal change of variables has factor

\[
  |\det T_{\bar0}|^{-1}\det T_{\bar1}.
\]

The two conventions agree when the even block preserves orientation. For an orientation-reversing even block, their signs differ; the one-dimensional reflection supplies an actual integral counterexample to identifying the signed factor with a positive-measure Jacobian. The formal results establish both conventions and their relationship. The manuscript should state which volume or density convention is intended, while retaining its separate continuum determinant and measure prescription.

The [proposed manuscript clarifications](proposed-manuscript-clarifications.diff) address these two passages. They have not been applied to the pinned source. The coverage inventories continue to refer to the original manuscript and its unchanged SHA-256.

## Physical inputs and scope that remain conditional

Applying a graph estimate to a concrete completed theory still requires its complete numerator, infrared, routing, insertion and sector hypotheses. Finite-order convergence does not provide reflection positivity or the OS hierarchy growth bound for a completed correlation functional. Cut matching remains the manuscript's separate physical admission. Infinite residual-label sums require the stated summability of the derived graph bounds, and no convergence of the infinite perturbation series is asserted.

The continuum ST hierarchy retains an invariant anomaly-free expectation and a common admitted functional domain. The algebraic, finite-regulator and differentiation results do not construct an arbitrary interacting continuum measure. Background and extended-ST conclusions retain their independently stated hypotheses.

The free-source results use the spectral resolutions invoked by the source and establish the reducing graph core, domain conditions, self-adjoint normalizer and covariance identities on that realization. They do not construct spectral resolutions from bare self-adjointness or enlarge the admitted test space. Free normalization alone leaves the interacting mixed half-factor.

The operator-pole and rate results cover the constructed finite pencil and separately admitted differentiable operator root/null-vector branches. They do not construct an infinite-dimensional Fredholm realization. The Jordan-contour proof remains in its separate Lean 4.32.2 [companion project](../jordan/README.md), while the root uses Lean 4.24.0; proof objects are checked in their own environments.

## Validation and the global completeness gate

The source inventories, compiled reference checks, complete project builds and transitive axiom audits are distinct gates. Build and audit results belong in the validation evidence; this roadmap records source scope and does not certify that a particular validation run has finished.

[`scripts/verify_all.sh`](../scripts/verify_all.sh) runs the project and provenance checks. Its `--require-complete` mode also runs the global source-completeness gate. That gate must fail while either external theorem dependency or either wording/convention issue remains unresolved, even if every compiled proof passes its own audit. Definitions and physical assumptions are inputs, never additional proof successes.
