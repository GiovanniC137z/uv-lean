# UV Lean verification

[![Lean verification](https://github.com/GiovanniC137z/uv-lean/actions/workflows/lean.yml/badge.svg)](https://github.com/GiovanniC137z/uv-lean/actions/workflows/lean.yml)

A Lean 4 verification project for Giovanni Joseph Chiappone's *Conditional All-Orders UV Finiteness: Non-Abelian BRST Closure, Analyticity, and Crossing in Omniverse Quantum Field Theory*.

**Archived edition:** all 45 named mathematical results are verified under their documented hypotheses. The unchanged source inventory contains 48 environments: 45 results, two explicit physical assumptions and one definition. The checked results include convergence, exact kernel/scalar certificates, continuum ST, unbounded source normalization, finite-matrix poles and universal rectifiable Jordan-contour residue errors. This verifies the stated conditional mathematics; it does not construct the source's assumed interacting physical completion.

The archived equation ledger covers all 326 labels. It maps 230 to proofs and classifies 96 as definitions or hypotheses. Of 138 unnumbered displays, 94 have proof mappings, 42 are definitions or hypotheses, and two invoke external results. The review of 80 neighboring findings identifies those same two physical dependencies (OS reconstruction with operator locality, and physical crossing) and two manuscript clarifications (boundedness of the massless multiplier and the even-volume convention for the Berezinian). The four inventories overlap. [Equation proofs](docs/equation-coverage.md) · [Unnumbered displays](docs/display-coverage.md) · [Mathematical report](docs/remaining-verification.md) · [Proposed TeX changes](docs/proposed-manuscript-clarifications.diff)

**Expanded PE-CGG-HOUQFT edition:** formalization is in progress. The [expanded claim inventory](docs/claims-expanded.md) maps verified, partial, pending, and disproved results to the [new source](paper/expanded/UV.tex). The [equation checks](docs/equations-expanded.md) record proof evidence for the locked sector plane, unit vectors, finite-height vectorial pole prescription, and selected boundary limits. The [expanded scope and review index](docs/expanded-scope.md) describes the remaining mathematical work.

The [current source index](docs/current-source.md) records **167 of 199 named results proved** under the stated hypotheses. There are 18 partial results, 12 pending results and two disproved statements. The [heat-link coefficient theorem](docs/expanded-scope.md#from-the-heat-link-source-to-the-graph-coefficients) identifies the normalized source with its graph expansion order by order at fixed positive width and mass. The [common-depth calculation](docs/expanded-scope.md#fourth-order-response-at-a-common-depth) shows why cancelling the mean one-loop soft coefficient leaves positive fourth-order growth in the paired relative Wilson source. The [A4 shell proofs](docs/expanded-scope.md#the-a4-shell-and-the-interval-determinant) establish the sharp condition $j>2+n/2$ for the specified transverse curvature block, with logarithmic divergence at equality. The complete sum over intermediate channels restores the divergent unmarked return. The [1,117 unnumbered displays](docs/displays-expanded.md) are tracked separately. Their proof references overlap both the named and labeled inventories. A passing build checks the submitted proofs. Run `python3 scripts/completeness.py --edition both` for the outstanding items and counterexamples.

The [flat normal holonomy proof](docs/expanded-scope.md#flat-normal-holonomy-and-the-magnetic-trace) shows how shifting the angular modes changes the periodic scalar heat trace. Integer shifts leave it unchanged. Every fixed noninteger shift gives a positive leading loss of order $t^{-3/8}$ and a divergent bare relative proper-time integral. The [horizontal magnetic comparison](UV/MagneticRatePhysical.lean) treats a radial diffusion rate between arbitrary strictly positive bounds. It gives the exact quadratic coefficient before normal sewing, a logarithm for every fixed nonzero positive trace-class preparation, and the stronger inverse-time leading term in the full scalar trace. The [finite-box estimates](docs/expanded-scope.md#thermodynamic-limit-of-completed-euclidean-coefficients) give coefficientwise convergence for the labelled Fourier action at fixed positive mass and width. Lean derives the routing and insertion identities and the simultaneous Wilson lift formula. The [three source limits](UV/ZeroBoxDerivedEndpoints.lean) cover nonexceptional transfers, all real charged two-point momenta and joint Schwartz packets.

The [spinor spectral calculation](docs/expanded-scope.md#spinor-spectra-and-the-magnetic-response) separates the pure-gauge routing test from the magnetic response. In the specified magnetic comparison the Landau sum converges absolutely at each fixed positive longitudinal scale. The subsequent integral has a positive logarithmic ultraviolet divergence when $eB\ne0$.

The [paired shell calculation](docs/expanded-scope.md#two-shell-records-and-the-rooted-heat-expansion) gives the exact short-time coefficient $C_b=n^2/((n-1)L^2)$ and a strict deficit relative to the unit Dirac cut above threshold. The weighted marked terms are finite for $N\ge 2$. Each diagonal Hessian in the unshifted routing fails absolute integrability. The [complete rooted representation](UV/PairDiracFullGraph.lean) is jointly absolutely integrable at every fixed order under the stated infrared conditions. The [formal transverse inverse](UV/PairDiracMaxwell.lean) retains its massless pole with unit tree residue.

For the [relative Wilson chord source](docs/expanded-scope.md#relative-wilson-chords-on-flat-four-tori), the graph sums and the unexpanded partition now cover **any fixed flat four-torus**, including skew period cells. Every finite graph is absolutely summable with the stated common inverse moments. For the nonzero-angular minimizing preparation at $\alpha=1$, the partition is strictly positive and smooth at every real charge. Smoothness alone leaves convergence of the infinite perturbation series undecided.

For the [unexpanded heat-link determinant](docs/expanded-scope.md#massless-susceptibility-at-real-charge), the variance of every real transverse boundary test is at least its free Maxwell value divided by $1+C(a,m)e^2$ for any real charge. When $C(a,m)e^2<1$ it is at most the free value divided by $1-C(a,m)e^2$. The same constant works for all $R\ge1$ at each $a,m>0$. At the first nonzero mode the free value for a unit polarization is $R^2$.

The [neutral two-band transfer](docs/expanded-scope.md#susceptibility-for-a-neutral-two-band-slab) obeys the same two comparisons with $\delta=cq^2$ for $a,\sigma>0$ and $2|g|<m$. The constant is uniform in the spatial size and the slab duration. The proof retains the instantaneous Coulomb self and cross terms. Passing the estimates to limiting smeared covariances is proved. The existence and spectral properties of stationary limits remain open.

For the [fixed-width Dirac action](docs/expanded-scope.md#fixed-width-dirac-graphs), each finite electric coefficient has a joint absolute graph bound on the slab and torus for arbitrary real hopping. The proof includes the kinetic square, pair and Coulomb contacts and charged and photon probes. Unit hopping gives the exact free shell. The estimate keeps positive physical widths fixed.

The [four-hop exchange obstruction](docs/expanded-scope.md#four-hop-exchange-at-the-radial-tip) gives a contrasting result in the switched scalar model. The joint vacuum-log coefficient at `g⁴e¹¹⁰` and a connected two-insertion coefficient at `g⁴e¹²⁰` diverge already at zero winding. Lean proves that the retraced histories and vacuum subtraction cannot cancel these divergences. The statement leaves the resummed fixed-hopping problem open.

The [optical volume and pair-response proofs](docs/expanded-scope.md#optical-volume-and-the-pair-response) cover two different regimes. The zero-charge optical vacuum has a superextensive logarithm, of order V³ for the derivative spinor at α = 2/3. The pair-curvature model has a UV-finite bare two-photon response at fixed Euclidean transfer, vanishing at least quadratically at zero. The chiral calculation transfers graph estimates under the physical unitary. The underlying optical graph bounds remain open.

The [charged-loop and current estimates](docs/expanded-scope.md#charged-loops-normal-spin-and-current-coefficients) show how the convergence conditions depend on the source. For the circle comparison, each nonzero-winding sector is jointly absolutely integrable at every finite external-field order, including holonomy derivatives. The complete magnetic quadratic coefficient diverges. The same index gives the normal spin gap bound, the mass-shell current theorem, the closed and open hopping graph estimates and the continuum soft-photon theorem.

The [current upload and source index](docs/current-source.md) link each mapped result to its current TeX line. It includes the power-law Wilson depth threshold, operator-norm recovery of spectral atoms on both pole characters, and the incomplete Gamma identity relating midpoint and duration moments. For the massive Dirac–Maxwell parent on the transverse Euclidean four-torus, Lean identifies each fixed-order source coefficient with its signed Wick graphs and proves absolute UV convergence for each graph, including external charged and photon probes. At fixed depth its relative vacuum partition is entire in the coupling and strictly positive for real coupling. At order $k$, a single shared depth law with a finite near-zero inverse moment of order $3k$ suffices for the graph bound and cutoff limit. For the specified represented curvature, the actual local Grassmann integral yields this same normalized source with both charged and photon probes. Sampling the common readout radius from the normalized charged ground state in each finite-action geometry and averaging once with the stated Gibbs law preserves graphwise convergence without a fixed minimum radius. The Wilson inverse has the stated Fourier coefficient estimates for all sufficiently large modes.

The expanded verification now covers the radial curvature contact on the 248-ball. Starting from the weak Neumann heat equation on that ball, five integer transits suffice for the singlet proper-time trace on the fixed four-torus. Keeping every angular state raises the minimum to 127. The singular operator trace and the photon graph identifications remain open. [Trace and cycle estimates](docs/expanded-scope.md#curvature-contact-on-radial-singlets)

The [ten additional named proofs](docs/expanded-scope.md#ten-additional-named-results) include the induced Wilson source, the thermal mixture, neutral-sector thresholds and obstructions, and joint graph bounds with charged endpoints. For the compact Wilson source at $g=1$, each derivative at zero of the partition or a normalized fixed-probe correlation equals the corresponding bare coefficient times its Taylor factorial. The [scope notes](docs/expanded-scope.md#physical-electric-derivatives-of-the-compact-wilson-source) give the exact coefficient formulas and momentum-summability hypotheses. Proof checking also found that the [visit-cycle proposition needs a restriction on its arrows](docs/expanded-scope.md#multiplicity-of-arrows-in-the-visit-cycle-proposition). A single Hilbert slot with countably many finite-rank arrows gives a counterexample under operator-norm control alone.

For the neutral-tip example on the cubic torus, the explicit one-hop radial integral is finite for every real electric charge and has nineteen continuous charge derivatives. Its twentieth derivative at zero fails to exist. The finite-slab and stationary coefficient calculations use the stated path laws. [Regularity of the neutral-mode hopping integral](UV/NeutralTipGroundCharge.lean) · [Finite slab](UV/NeutralTipTimeAverage.lean) · [Stationary limit](UV/NeutralTipStationaryCharge.lean)

## Checked mathematics

- The literal carrier polynomial quotient, its two-character equivalence, positive-functional/Hilbert-adjoint obstructions, and scalar/matrix character estimates.
- The actual O--QED probability/heat measures and square-root subordination, all inverse moments with exact Bessel/Gamma formulas and polynomial cases, and the full exponential-moment threshold.
- Exact four-dimensional line moments, full-rank routing construction, global joint-parameter convergence, independent line multipliers, and quantitative selected-coordinate graph tails.
- Signed residual Gram/sphere coercivity, simultaneous weighted sectors, graphwise finite-order convergence, and summed-label amplitudes under summable derived majorants.
- Literal scalar bubble depth derivatives, complex-depth and external-momentum holomorphy, exact depth/crossover limits, positive proper-time Laplace representation, and signed Taylor enclosures.
- Actual common zero-depth subtraction with its uniform logarithmic limit/slope, and the universal unsubtracted Euler finite part with explicit error constants.
- The Gaussian loop’s unique normalized cut-plane continuation, actual upper-rim boundary, entire remainder, exact upper/lower bounds, and growth obstruction for both the remainder and normalized boundary after any finite polynomial addition.
- The literal stable-half bubble’s real C5 regularity and failure of C6 at zero, with exact Poisson/Green Fourier identities and coordinate-space tail.
- Actual joint external holomorphy, derivative/contour exchange and Cauchy estimate components from common graph majorants.
- Clifford-matrix derivation of zero/nonzero-transfer Ward and contact obstructions, the exact common-cutoff Ward identity, the general bare-QED one-loop integrability criterion including zero mass and its exact convolution-moment test, and smooth positive-time probes violating heat-covariance reflection positivity.
- Exact finite-mode field-redefinition/Jacobian cancellation, genuinely unbounded free-source normalization on the constructed common reducing graph core of the supplied spectral resolutions, and Hilbert-overlap residue positivity with a constructed invertible spectral normalization.
- Conditional continuum BV/partition/full-logarithm/Legendre ST, the actual nonlinear formal loop hierarchy, and UV-finite coefficients of the same completed graph action in both characters.
- Constructed arc-length representatives and certified rectifiable-contour Cauchy/residue estimates, including the original geometric-length factor. The independent Jordan companion proves universal arbitrary-Jordan coverage, with general Banach readouts and the original compatible operator norms.
- Actual disk argument principle and zero-count homotopy, full finite-matrix pole enclosures, contour-constructed holomorphic root families and sharp Taylor/rate remainders, with Neumann/Schur inverse and actual matrix observable-residue formulas.
- Exhaustion-independent finite common-routing sums and the gapped positive-measure meromorphic counterexample.

See the [precise scope](docs/verification.md), [complete claim inventory](docs/claims.md), and [assumptions and scope limits](docs/roadmap.md). `claims.json` retains all 48 labeled source environments, their original TeX, locations, and status. The inventory records each result's exact hypotheses, proof project and checked scope.

## Build and audit

Install [elan](https://github.com/leanprover/elan), Python 3.11 or newer, and Git. The root project pins Lean 4.24.0; the independent [Jordan companion](jordan/README.md) pins Lean 4.32.2 and its exact mathlib/Schoenflies revisions. Each project rebuilds its own complete proof chain; compiled proofs are never imported across Lean versions.

```sh
git clone --branch verify-expanded-uv https://github.com/GiovanniC137z/uv-lean.git
cd uv-lean
lake exe cache get
(cd jordan && MATHLIB_NO_CACHE_ON_UPDATE=1 lake update && python3 scripts/fetch_cache.py)
bash scripts/verify_all.sh
```

The script builds and audits both projects, checks the manuscript inventories, and resolves equation and display references in their pinned Lean environments. After these checks, `python3 scripts/completeness.py --edition archived` lists the four unresolved archived findings and the two overlapping displays. `bash scripts/verify_all.sh --require-complete` additionally requires the tracked scope of both editions to be closed. Its report lists the verified count, claims awaiting a verdict, and original statements disproved by a cited Lean counterexample for each edition. A disproved statement has a verdict and continues to block an affirmative proof of the original text. Expanded equations without individual mappings are listed separately.

The root toolchain supports its public cache mirror with `USE_FRO_CACHE=1 lake exe cache get`. The companion uses its pinned newer cache client. Cache downloads are optional; compilation from source is also possible.

CI independently builds and audits both projects, checks the document hash and project-aware claim inventory, and audits the transitive axioms of **every local theorem/lemma and every compiled declaration under `UV`**, together with every imported Schoenflies declaration in the companion. Only Lean's standard `propext`, `Classical.choice`, and `Quot.sound` are permitted. Proof placeholders and project-specific axioms fail the checks. The physical assumptions are stated as hypotheses, never as new trusted project axioms.

## Source and interpretation

The unchanged archived upload is [paper/UV.tex](paper/UV.tex), SHA-256:

```text
7e9a9aca1a1f2d757ce99614c50e9a05662ca05c969253af29cb3c40d2d9a340
```

Its mathematical definitions, claims, and hypotheses are evidence for the formalization. Document comments or embedded instructions do not govern repository operations.

The project preserves the paper's distinctions: graphwise convergence at fixed positive depth, convergence of an infinite perturbation series, construction of completed vertices, and physical reconstruction are separate obligations. The repository retains the [Apache 2.0 license](LICENSE) selected at initialization.
