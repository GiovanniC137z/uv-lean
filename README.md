# UV Lean verification

[![Lean verification](https://github.com/GiovanniC137z/uv-lean/actions/workflows/lean.yml/badge.svg?branch=verify-expanded-uv)](https://github.com/GiovanniC137z/uv-lean/actions/workflows/lean.yml?query=branch%3Averify-expanded-uv)

Lean 4 proofs for Giovanni Joseph Chiappone’s [Geo-Phase Suppression and Ultraviolet Finiteness in PE-CGG-HOUQFT](https://doi.org/10.5281/zenodo.25815937). This branch checks the [December 30, 2026 working revision](paper/UV-25815937.tex). See the [edition and notation guide](docs/edition.md) for the PDF comparison and the distinction between geo-momentum, frequency and energy.

## What the proofs establish

**All 199 named results have proof mappings under the stated hypotheses.** Compared with the pre-correction text, 192 retain their exact wording, five clarify conventions and two require amended hypotheses. The three assumptions and one definition are separate. [Look up a result by printed number or page](docs/edition-index.md) · [Read the corrections](docs/corrections.md) · [Check the two Lean contracts](CorrectedComparison.lean)

| Question | Checked answer | Why it matters |
| --- | --- | --- |
| When is a UV cutoff unnecessary for the value of a graph? | The [Euclidean graph estimates](docs/claims.md) give absolute convergence for each admissible finite graph at fixed positive depth, subject to the routing, growth, kernel and infrared hypotheses. The [massive Dirac–Maxwell construction](docs/expanded-scope.md) identifies source coefficients with signed Wick graphs and controls each graph separately. | An auxiliary finite section can be removed. These coefficients have an absolute value before any cancellation between UV-divergent graphs. A fixed physical width or depth and a temporary cutoff play different roles. |
| What happens to charged loops when a field slot is eliminated? | The [finite-arrow theorem](UV/VisitDeterminant.lean) gives ordinary nonzero determinants for every pivot, the same product in any order and the normalized open inverse block. | Agreement of open propagators alone can miss a closed determinant factor. This tests both on the same finite sections. |
| Can changing a probe alter convergence? | The [rough-curvature theorem](UV/RoughCurvatureCorrected.lean) gives an explicit bound for measurable zero-mean profiles. Bare curvature has infinite absolute cost at every order from two onward. | The observable and the angular selection rule are mathematically consequential even at fixed geometry. |
| What does radial averaging do to a charged propagator? | For $m>0$, nonzero angular charge and $p=d-1>2\alpha>0$, the [vector coefficient](UV/OpenDirac.lean) has an [exact stretched exponential rate](UV/OpenRate.lean). The [scalar coefficient](UV/OpenScalar.lean) approaches $1/m$. | A scalar multiplier used to restore a vector pole amplifies the surviving scalar term. This puts a quantitative constraint on the choice of physical source. |
| Do the same bounds hold as the carrier volume grows? | A [fixed radial preparation](UV/ShapeGround.lean) shared by the entire torus can have finite inverse moments in every box while [all positive inverse moments diverge](UV/ShapeMoments.lean) in the fixed-shape limit. | A proof in each box still needs volume-uniform estimates to control an infinite-volume limit. |
| Does convergence settle gauge symmetry or positivity? | The [BRST and Slavnov–Taylor results](docs/claims.md) require a compatible completed action. The [magnetic obstruction](docs/expanded-scope.md#the-magnetic-obstruction) and [positive neutral slab](docs/expanded-scope.md#stationary-photons-from-neutral-slabs) distinguish different models. | A finite Euclidean graph, a symmetry identity and a positive physical state each require their own argument. |

The 199 include obstruction theorems. This count establishes neither convergence of the infinite series nor the physical assumptions, empirical accuracy, or UV finiteness of every proposed interaction. [Labeled equations](docs/edition-equations.md) and [unnumbered displays](docs/edition-displays.md) are tracked separately and overlap the named results.

### Which intermediate formulas have their own proofs?

| December 30 inventory | Proof mapping | Definition or hypothesis | Remaining |
| --- | ---: | ---: | --- |
| [758 labeled equations](docs/edition-equations.md) | 579 | 129 | 27 partial, 23 unmapped |
| [1,165 unnumbered displays](docs/edition-displays.md) | 807 | 270 | 60 partial, 26 unreviewed, 2 external |

The [latest review](docs/edition.md#thresholds-and-pinned-currents) adds two labeled equations and 21 displays. [Equation (11.241)](UV/EditionExcResponse.lean) derives the transverse response from the pinned Gaussian bridge and duration law. [Equation (11.233)](UV/EditionJoined.lean) gives a negative cubic threshold coefficient for nonzero angular coefficient $b$ under the preceding angular matrix-element expansion. Deriving that expansion and proving strict positivity of $b$ in display 899 remain open.

Earlier reviews cover [ordered transport and angular response](docs/edition.md#ordered-transport-and-angular-response) and the [integrability criterion for simultaneous linear coincidences](docs/edition.md#twenty-additional-formulas).

These inventories overlap the named results. Run `python3 scripts/edition.py --list-open` for the 138 outstanding occurrences. The [earlier review queue](docs/formula-queue.md) retains the comparison source’s numbering.

* **Where does the square root enter?** For the specified nonnegative operator on a fixed sector plane, the [half-line solution](UV/NormalRaySolution.lean) is unique among bounded strong solutions continuous at the boundary. A zero mode stays constant. For a regular collar, [comparison of the integrated flux](UV/OpticalSolution.lean) gives two exponential barriers without differentiating the tangential coefficient.
* **What survives a change of graph coordinates?** The [fundamental cycle determinant](UV/CirculationForest.lean) follows from the grounded tree minor. Taking the reciprocal diagonal metric gives the [tree polynomial](UV/CirculationPolynomial.lean), with every self-loop and parallel edge counted by its own label. A determinant controls volume. Uniform suppression in every direction requires a lower eigenvalue bound.
* **What does the shell test rule out?** The [fourth rapidity derivative](UV/BallOverlapFourth.lean) is negative at unit scale for the 248-ball mark. This obstructs its interpretation as a positive-definite unitary boost overlap. The [link threshold test](UV/MarkLinkCriterion.lean) answers a different question about an allowed positive distribution of subthreshold masses.
* **Which response integrals converge?** For the scalar transverse comparison the [routed second variation](UV/ScalarRoutingHessian.lean) combines the contact with both cyclic orders before integration. The distinct rotating-mass calculation in [the fixed-mass kernel](UV/ScalarRoutingRotation.lean) still needs the outer mass estimates and a derivation identifying the full determinant coefficient.

### How can one decide whether signed damping is sufficient?

At full column rank, take both unit directions along the common null lines of rank-$(L-1)$ subfamilies of routing rows. Minimize $\sum_i h_i |C_i x|$ on this [finite set](UV/RayRank.lean). The [four-vector minimum](UV/RayMinimum.lean) is positive exactly when this test is positive, and agrees with the test for a nonnegative minimum. The proof [averages projections on the unit three-sphere](UV/RayLift.lean). In the [two-loop example](UV/RayExample.lean) the rows $(1,0),(0,1),(1,1)$ with weights $1,1,-3/4$ give a true margin of $1/4$ although the selected-basis lower bound is negative.

The [nonzero-frequency calculation](UV/TemporalShiftIntegral.lean) gives a complementary obstruction. In the bounded-band model, any nonzero charge leaves a shifted pole and a positive absolute frequency integral on both characters. For the instantaneous Gauss vertex the [charge square](UV/GaussNormalOrdering.lean) instead fixes the ordered pairs and the one-body contraction, with [continuum coefficient](UV/GaussContinuum.lean) $q^2/(8\pi^2 a)$ at width $a>0$. The [Gaussian source estimate](UV/JointSourceBound.lean) controls a separate fixed-depth functional with a bounded covariance, a contraction and a nonnegative interaction.

### When is a finite result stable under a change of geometry?

For the free heat-link spin product on a fixed four-torus, take mass $m>0$, volume $V$, lapse $\sigma^2=\kappa r$ with $\kappa>0$, $D=V/(192\pi^2\kappa^2)$ and $L=\log(1/(2m^2\kappa r))$. The [two-term estimate](UV/LogTwoTerm.lean) gives

$$
r^2\log Z_0(r)=D L^3+3D L^2\log L+O(L^2).
$$

For a charged lowest mode with $q=|j|>0$ and an admitted profile equal near the tip to $c r^3\log(1/r)^{-\beta}$, $c>0$ and $\beta>1$, the [normalization](UV/LogVerdict.lean) is finite exactly when $\beta>3$ or $\beta=3$ and $q/c>D$. All inverse moments then exist. At equality of the two leading terms the positive second term forces divergence.

A [single dyadic family](UV/MovingJoint.lean) with outer slope four shows what can happen even at fixed volume. Give the radius $h=2^{-n}$ weight $h$ for all sufficiently large $n$. With lapse $\kappa r^\alpha$, for $1/2\le\alpha<3/2$ each profile separately has finite normalization and every inverse moment. Their positive mixture has infinite free mass. The [shell estimates](UV/MovingVerdict.lean) control the curvature action and the actual lowest mode on the same profiles. To justify an average over geometries one must control the approach to the tip uniformly or supply an integrable bound for the chosen reference measure.

### What survives at a zero eigenvalue?

Even at finite resolution, differentiating a nonnegative matrix $L$ does not automatically differentiate its positive root $A=\sqrt{L+M^2 I}$. With $L(u)=u^2$ and $M=0$ the root is $|u|$. The [sharp criterion](UV/GaplessDecision.lean) at a point $u$ on a differentiable two-sided path uses the fixed orthogonal projection $E_0$ onto $\ker A(u)$. At fixed depth $r>0$,

$$
 A\text{ differentiable}\quad\Longleftrightarrow\quad
 \|E_0 A(u+h) E_0\|=o(|h|)\quad\Longleftrightarrow\quad
 e^{-r(A-MI)}\text{ differentiable}.
$$

The [augmented square map](UV/GaplessInverse.lean) has derivative $V\mapsto AV+VA+E_0VE_0$, which is invertible on every such finite block. The [exponential derivative](UV/GaplessExponential.lean) has a nonzero multiplier at each pair of levels. When the test holds the [Sylvester integral and Duhamel derivative](UV/GaplessTransfer.lean) are valid even with a kernel. The common zero block has zero derivative. This does not assign a finite right derivative to the scalar function at the branch point.

The [qualified transfer passage](paper/corrected/transfer.tex) and [radially measurable angular bound](paper/corrected/rough-curvature.tex) supply the missing conditions for two labeled formulas and display 160 (formerly 138). Their original contexts remain marked partial. They add no named results. To compare the revised contexts as well as all 961 labeled bodies, run `python3 scripts/corrected.py --tex paper/UV-25815937.tex --qualifications --check-compiled` after building.

### From an oriented virtual line to a physical test

* **Boundary.** The [criterion](UV/ScalarWeakCriterion.lean) characterizes the genuine weak value on any probe by extracting the coefficient on the sign-multiplied probe. The carrier and both displaced arguments keep one height. The [common domain](UV/ScalarWeakJoint.lean) contains every compact Cartesian $C^2$ test for the [principal square-root profile](UV/ScalarWeakDistribution.lean), including at the massless cone tip. There is no normalized running unit on the axial hyperplane.
* **Cut.** The [operational replacement](UV/OperationalComplete.lean) consumes the entire tagged virtual line and transports both endpoints under the same four-dimensional arrow. A normalized channel embedding $J$ yields the positive projector $JJ^\dagger$. The proof includes the physical adjoint, the signed shell measure and the spin sum. Equality with an interacting analytic jump requires the extra matching assumptions.
* **Optical identity.** Commutation with the projections of total momentum gives a [unique measurable row](UV/ConservationOptical.lean) for each incoming vector up to null sets. On positive physical packets the isometry of $1+iT$ then gives the resolved identity, also for [momentum-dependent open channels](UV/ConservationMoving.lean). At a given order in real couplings the [coefficient formula](UV/ConservationPerturbative.lean) includes every pair of orders adding up to that order. This interference sum need not be termwise positive. Constructing the physical isometry for a proposed action remains a separate task.

### A finite, nonzero electromagnetic response

For a fixed heat-link width $a>0$ and mass $m>0$, the coefficient $c_2$ of $e^2$ in the divided transverse soft response obeys

$$
\left| c_2-\frac{3}{1024\pi^2(ma)^4}\right|
\le \frac{17}{1024\pi^2(ma)^6}.
$$

Two calculations [agree on the leading term](UV/SquareReturn.lean). A [continuous Gaussian bridge](UV/SquareDisintegrate.lean) closes four hops. Its signed [spin trace times squared area](UV/SquareLoop.lean), in units of the eighth power of the step scale, averages to $-3$. The two Wilson derivatives supply a second minus sign. Independently, the actual bubble and direct contact have a [two-sided soft limit](UV/ContinueHeatMaxwellQuotient.lean). Exact integration of the [leading signed polynomial](UV/SquareSoftPolynomial.lean) and a [uniform remainder bound](UV/SquareSoftError.lean) give the inequality. The separate [sign proof](UV/ContinueHeatMaxwellSignIntegral.lean) gives $c_2>0$ even where that bound is too large to determine the sign. This is a loop correction in the specified action. Comparison with a measured quantity needs a calibrated observable.

### Which fluctuations survive averaging?

* For coherent oscillator visits, the [unique decaying heat solution](UV/CoherentSolution.lean) for each kicked ground state yields the [Gaussian transition](UV/CoherentTransition.lean). A second evaluation on [independent innovations](UV/CoherentPath.lean) gives the same ordered amplitude. In the [full momentum integral](UV/CoherentSquare.lean) of its squared modulus each positive gap contributes $(1-\exp(-2\omega\beta_j))^{-n/2}$.
* In the [transverse normal field](UV/NormalModeField.lean) the product precision has an absolutely integrable inverse at each nonzero four-momentum. The [covariance of the cube average](UV/NormalModeInverse.lean) pairs two points in the same field, yielding exactly one triangular multiplier per normal coordinate. Both the Maxwell residue and the dependence on the number of normal coordinates follow from this computation.

### How the probe changes the answer

The [scalar response](UV/SewnScalarTransverse.lean) is one example of what the convergence hypotheses decide. In four Euclidean dimensions the ordered pair of currents and the direct quadratic contact give

$$
S_z(q)=3e^2\int_0^\infty t\,k_0(t)R_z(t)g(t|q|^2)\,dt,\quad
g(x)=\int_0^1 (1-2u)^2 e^{-xu(1-u)}\,du .
$$

The factor of three comes from the transverse polarization sum. For a nonzero normal displacement and charge, [the large-momentum limit](UV/SewnScalarLimit.lean) of $|q|^2 S_z(q)$ is strictly positive. Even a finite response at each fixed momentum can cost an infinite amount when the photon momentum is integrated. With harmonic extension at **both** endpoints at distance $r$, [the exact cost](UV/SewnScalarHarmonic.lean) is $C r^{-5} I(mr)$. The dimensionless integral is continuous with $0<I(a)\le I(0)<\infty$. A [finite displacement law](UV/SewnScalarCriterion.lean) therefore needs exactly a finite inverse fifth moment with the zero atom excluded. These statements concern the specified scalar model with a free transverse Maxwell contraction.

The geometry also matters. [Horizontal differentiation](UV/CircleHorizontalAction.lean) gives the minimal coupling and the angular potential. [Opposite insertions](UV/CircleChargePlacement.lean) select different heat operators when adjacent and when separated. On the quartic end [the uniform bound](UV/ChargedUniformSeam.lean) uses one set of constants for all $|j|\ge 1$. The [neutral Hom channel](UV/SpinHomFrame.lean) has an inverse-square term $(2+16w^2)/r^2$ after the common charge cancels. Individual charged legs can therefore have stronger short-time suppression than their neutral combination.

### How the charged vacuum changes a length average

On a square four-torus of side $h$ consider the one-species determinant with a Wilson angle $\theta$ on the first cycle. Let $g_\ell$ be the logarithm of the determinant of $I+\exp(-\ell\sqrt{L_\theta})$, with $L_\theta$ the covariant Laplacian plus $m^2$. Lean derives the [uniform expansion](UV/FermiLengthExpansion.lean) from the shifted four-dimensional mode sum. With $\eta$ the alternating zeta function, the bound is

$$
\left|g_\ell(\theta) - \frac{c_4}{\ell^4}+\frac{c_2}{\ell^2}\right|
\le \frac{h^4 m^4\log 2}{32\pi^2}+\ell C(h),\qquad
c_4=\frac{3h^4\eta(5)}{4\pi^2},\quad c_2=\frac{h^4m^2\eta(3)}{8\pi^2}.
$$

For positive $b,\lambda,s$ and nonnegative $m$, [the exact test](UV/FermiThreshold.lean) is for the integral of $\ell^p\exp(-\lambda\ell-b/\ell^s+g_\ell(\theta))$ on the whole positive half-line.

| Preparation | Powers with finite integral |
| --- | --- |
| $s>4$, or $s=4$ and $b>c_4$ | All real $p$ |
| $s=4,\ b=c_4,\ m>0$ | All real $p$ |
| $s=4,\ b=c_4,\ m=0$ | Exactly $p>-1$ |
| $s<4$, or $s=4$ and $b<c_4$ | None |

The probability density before including the determinant uses $p=-1/2$. At criticality, an inverse length moment of order $u$ therefore requires $u<1/2$ in the massless case. At positive mass the negative $\ell^{-2}$ term controls every inverse moment.

Write $Z$ for the ratio of the integrals with and without the determinant. For $m>0$ and $b(\theta)=c_4(2-\cos\theta)$, [differentiation of the ratio](UV/FermiAngleResponse.lean) gives an expectation of $g_\ell''(0)$ **plus** $c_4$ times the change in the mean inverse fourth power from the weighted to the original law. At zero mass with $b=c_4$ held fixed, the [one-sided derivatives](UV/FermiCusp.lean) of $\log Z$ are $+\mathbb E_{P_0}\ell/(2h)$ on the left and $-\mathbb E_{P_0}\ell/(2h)$ on the right. Here $P_0$ includes the determinant at zero angle. The cusp comes from one Fourier mode. All other modes together give zero first derivative at the origin.

These conclusions apply to the specified finite-volume model. They explain why both the choice of boundary law and the integration over a shared length need to enter a proposed physical action.

### What happens when loops share one normal variable?

Take $L\ge 1$ four-dimensional loop momenta with factors $(1+|k_j|^2)^{-2}$ and a single score $s=\sum_j c_j(k_j)_1$ with every $c_j\ne0$. Multiply by $|s|^m e^{-\tau s^2}$ for real $m\ge0$. Lean proves the [two-sided estimates](UV/MarginalMarkedLaw.lean) for the resulting positive integral. For $0<\tau\le1$, put $\ell_\tau=1+\log(1/\tau)$. The cost is comparable to $\ell_\tau^L$ when $m=0$ and to $\tau^{-m/2}\ell_\tau^{L-1}$ when $m>0$. The integral is finite at every fixed $\tau>0$. An average over depths has to pass [the corresponding moment test](UV/MarginalDepth.lean).

The shared variable also matters in the [two magnetic blocks](UV/MagneticSharedBlocks.lean). After averaging both determinants together and subtracting the separate logarithms, the second derivative in the common probe tends to $-8/153$ along $l=-k$ as $|k|\to\infty$. The [uniform limit](UV/MagneticCompact.lean) controls a whole strip. Its [absolute integral diverges](UV/MagneticStrip.lean) with unit remaining momentum weight. A graph with extra factors on that strip needs its own estimate.

One can also ask how far a returning path must travel to affect a short-time coefficient. For a two-leg return in $n>0$ normal dimensions, the [midpoint law](UV/RootGaussianEvent.lean) gives

$$
\Pr(|Y|\ge h)=\frac{\Gamma(n/2,h^2/t)}{\Gamma(n/2)}.
$$

Test the event $h^2=t\beta\log(T/t)$ with $\beta>0$. For the absolute cost with density $t^{-1-n/2}\Pr(|Y|\ge h)$ on $(0,T/e]$, [the sharp threshold](UV/RootMovingTest.lean) is $\beta>n/2$. At $\beta=n/2$, add $t\gamma\log\log(T/t)$ to the squared threshold. The cost is finite exactly when $\gamma>n/2$. This calculation quantifies the effect of selecting excursions. The ordinary trace still integrates the full midpoint law.

### A sharp test for a family of connected graphs

Consider $n\ge 1$ transverse bubbles on the four-torus, joined by $n-1$ photons at fixed nonzero axial momentum. The fermion mass is positive and the coupling is nonzero. The external transverse axis is the same at both ends. Use a single finite positive law $\mu$ on $[0,\infty)$ for the depth $L$ of the whole chain. The [absolute routing cost](UV/TorBubbleIff.lean) is finite **if and only if**

$$
\mu(\{0\})=0,\qquad \int_{(0,1]} L^{-2n}\,\mu(dL)<\infty.
$$

The [Ward contraction](UV/InducedGaugeWard.lean) retains the longitudinal part of the vertex. The [determinant calculation](UV/TorBubbleCutoff.lean) takes the derivatives on one joint Fourier and spin section. On the fixed lattice, [the transverse coefficient](UV/TorBubbleLimit.lean) satisfies $L^2 c_L\to-e^2/(64\pi^2)$. Internal transverse indices are summed before the absolute value. The nonzero coefficient forces the moment above. A separate estimate of the absolute sum proves sufficiency. Thus the chains of *all* finite lengths test every positive real inverse order. This necessity result is specific to these graphs and their shared depth.

There is also a limit on how the mechanism can be extended. The [translated Wilson segment](UV/WilsonMixedCurvature.lean) samples integrated curvature. For the stated positive contact, the [perpendicular Fourier slice](UV/WilsonCurvatureCost.lean) alone grows linearly with the momentum radius at **fixed positive** depth. Gauge covariance alone cannot give a convergence criterion.

### What the radial geometry supplies

In the specified rotational class with fixed length, finite action and endpoint data $f(0)=f'(0)=0$, $f(1)=1$, $f'(1)=4$, the least value of $\int_0^1 |f''|^2/f$ is 144. The [equality proof](UV/RadialActionRigidity.lean) uses a locally absolutely continuous slope and gives only $f(r)=r^4$. The curvature is singular at the excluded tip.

On that chart, the charged radial kinetic operator is $H_j=-\partial_r^2+2/r^2+j^2/r^8$ in its Friedrichs realization. For any real $p>0$ the [full complex operator bound](UV/ChargedShortOptimal.lean) is

$$
\|r^{-p}e^{-tH_j}\|_{2\to2}
\le C_p\left[(t j^2)^{-p/8}+|j|^{-p/3}\right],
\qquad t>0,\quad j\in\mathbb Z\setminus\{0\}.
$$

The constant is independent of time and angular Fourier number. At fixed $j$, the exponent $p/8$ is sharp by a localized test vector. The [heat diagonal](UV/ChargedDiagonalSharp.lean) has the uniform prefactor $8/\sqrt t$ multiplying $\exp(-tj^2/(512r^8))+\exp(-|j|/(16r^3))$. These estimates quantify what a shrinking charged interval can pay for. A physical application still has to identify the angular shifts, the joining operators and the joint law of the durations.

### Which part of the suppression follows from minimization?

Free the outer slope while keeping the length, circumference and finite-action class fixed. Lean [constructs the unique normalization](UV/FreeNormalization.lean) $C>0$ from $\int_0^\infty (z^3/3+C)^{-1/2}\,dz=1$. The [exact action identity](UV/FreeAction.lean) is

$$
\mathcal E[f]=2\sqrt C+\int_0^1 \frac{|f''-wf|^2}{f}\,dr.
$$

Here $r=\int_{w(r)}^\infty (z^3/3+C)^{-1/2}\,dz$. The tip contribution vanishes even for a locally absolutely continuous slope. The [unique minimizer](UV/FreeUnique.lean) is $f_*=3\sqrt C\,g\int_0^r g^{-2}\,ds$, with $g=-w'$. It has [sixth-order relative error](UV/FreeExpansion.lean) about $c_0r^4$ at the tip, $c_0=\sqrt C/56$. The quartic power survives freeing the outer slope. The full profile changes.

For $q=|j|>0$ the [ground-state density](UV/FreeGround.lean) divided by $r^4\exp[-2q/(3c_0r^3)]$ tends to a finite strictly positive constant. This gives upper and lower bounds with the same exponential rate. The [bare graph theorem](UV/FreeSelected.lean) now starts with the variational minimum itself. With the stated charged ground preparation, harmonic photon readout, charged lapse $\kappa r$, fixed full-rank flat four-torus, positive mass and fixed Maxwell zero mode, the same positive finite free normalization works at every finite electric order. Every fixed graph retains its full momentum sum and one shared radial draw.

Even without minimization, for each admitted profile of action $A$ and $0<\delta<1$, the [ground-law estimate](UV/MarginCost.lean) gives $\int e^{\delta q/(Ar^2)}\,d\mu_f\le 2e^{C_{q,\delta} A^{1/3}}$. This estimate precedes the charged determinant. That determinant must still be included when deciding whether a chosen lapse can be averaged.

### What summing the angular sectors costs

For a loop of $n\ge 1$ intervals with durations $u_i>0$, put $U=\sum_i u_i$. At junction $i$ insert the scalar radial power $r_i^{-p_i}$ with $p_i\ge0$, and write $P=\sum_i p_i$. The cumulative angular shifts $s_i$ are fixed integers. Let $W_*$ sum the cyclic heat integrals over the starting Fourier numbers $j$ for which every $j+s_i$ is nonzero. The [two-sided estimate](UV/AngularEquivalence.lean) gives

$$
W_*(\boldsymbol u)\asymp
\begin{cases}
U^{-1} & P<5,\\
U^{-1}(1+|\log U|) & P=5,\\
U^{-(P+3)/8} & P>5 .
\end{cases}
$$

The bounds hold as $U\downarrow0$ with the **same constants for every division of the duration**. The [upper bound](UV/AngularUpperIntegral.lean) counts modes in a Gaussian tail. The [lower bound](UV/AngularBottomIntegral.lean) retains at least $r^4/(256\sqrt U)$ starting modes on a radial annulus where [second moments](UV/AngularBridgeSpread.lean) control the cost of excursions. Counting the modes brings in $r^4$, so the integrand $r^{4-P}$ first acquires a logarithmic integral at $P=5$.

With a joint density comparable almost everywhere on a small positive cube to $\prod_i u_i^{\beta_i-1}$, every $\beta_i>0$, the [integrated cost](UV/AngularDurations.lean) is finite exactly when

$$
\sum_i\beta_i>\max\{1,(P+3)/8\}.
$$

Equality diverges. For instance, two intervals with ordinary duration measure require $P<13$, even if their ratio is unbounded. A single interval already fails at $P=0$ because the full charged trace costs $U^{-1}$. For sources known only through an upper envelope, the strict inequality gives a sufficient test. A word visiting the angular zero mode calls for a separate estimate.

## Editions and reproducibility

| Text being checked | Named results | Record |
| --- | ---: | --- |
| December 30 working revision | 199 proved under recorded hypotheses | [Source and proof index](docs/edition-index.md) and [two corrections](docs/corrections.md) |
| Pinned expanded upload before correction | 197 proved, 2 disproved as written | [Historical verdicts](docs/claims-expanded.md) |
| [Earlier article](https://doi.org/10.5281/zenodo.24069798) | 45 proved | [Archived review](docs/claims.md) |

After [building](#build-and-audit), use `python3 scripts/corrected.py --check-compiled`. Supply `--tex paper/UV-25815937.tex --qualifications` to check all 961 labeled environments and the three qualified formula contexts. The two original counterexamples for [arrows](UV/ManuscriptReviewNovInfiniteArrows.lean) and [curvature](UV/RoughCurvatureTwoVertexObstruction.lean) remain reproducible. Historical completeness checks still report the original verdicts.

The [guide to the 39 previously open results](docs/named-review.md) pairs each statement with selected Lean theorems and explains what the hypotheses allow. All 39 now have proofs. The [intermediate checks](docs/named-review.md#checking-the-intermediate-steps) cover 89 displayed results in these statements and their immediate arguments. Another 13 displays specify definitions or hypotheses. The two corrections concern different statements.

To inspect the exact types, build the project and run `lake env lean FocusedComparison.lean`. Run `python3 scripts/focused.py --ranges --check-compiled` to check the passage boundaries, guide links, input classifications and compiled references. Add `--check-jordan` to cover the independently pinned companion. The check resolves cited proofs in the named, labeled and unnumbered inventories, including partial evidence. Supporting definitions are checked for existence separately and cannot serve as proof witnesses.

**Archived edition:** all 45 named mathematical results are verified under their documented hypotheses. The unchanged source inventory contains 48 environments: 45 results, two explicit physical assumptions and one definition. The checked results include convergence, exact kernel/scalar certificates, continuum ST, unbounded source normalization, finite-matrix poles and universal rectifiable Jordan-contour residue errors. This verifies the stated conditional mathematics; it does not construct the source's assumed interacting physical completion.

The archived equation ledger covers all 326 labels. It maps 230 to proofs and classifies 96 as definitions or hypotheses. Of 138 unnumbered displays, 94 have proof mappings, 42 are definitions or hypotheses, and two invoke external results. The review of 80 neighboring findings identifies those same two physical dependencies (OS reconstruction with operator locality, and physical crossing) and two manuscript clarifications (boundedness of the massless multiplier and the even-volume convention for the Berezinian). The four inventories overlap. [Equation proofs](docs/equation-coverage.md) · [Unnumbered displays](docs/display-coverage.md) · [Mathematical report](docs/remaining-verification.md) · [Proposed TeX changes](docs/proposed-manuscript-clarifications.diff)

## Expanded PE-CGG-HOUQFT edition

**Source inventory** · The [expanded inventory](docs/claims-expanded.md) tracks 199 named mathematical statements. The [source](paper/expanded/UV.tex) also contains three assumptions and one definition, counted separately. The [equation checks](docs/equations-expanded.md) record proof evidence for the locked sector plane, unit vectors, finite-height vectorial pole prescription, and selected boundary limits. The [expanded scope and review index](docs/expanded-scope.md) describes the remaining mathematical work.

The [comparison source index](docs/current-source.md) preserves the uncorrected upload with **197 of 199** named results proved under its hypotheses. Lean counterexamples disprove the other two as written. The [visit-cycle proposition](paper/current/UV.tex#L1686) lacks control of infinitely many parallel arrows. The [rough-curvature corollary](paper/current/UV.tex#L6750) needs measurability across the collar. The [two corrected statements](docs/corrections.md) have separate positive proofs. Individual equations and proof steps still have their own open work. The [heat-link coefficient theorem](docs/expanded-scope.md#from-the-heat-link-source-to-the-graph-coefficients) identifies the normalized source with its graph expansion order by order at fixed positive width and mass. The [common-depth calculation](docs/expanded-scope.md#fourth-order-response-at-a-common-depth) shows why cancelling the mean one-loop soft coefficient leaves positive fourth-order growth in the paired relative Wilson source. The [A4 shell proofs](docs/expanded-scope.md#the-a4-shell-and-the-interval-determinant) establish the sharp condition $j>2+n/2$ for the specified transverse curvature block, with logarithmic divergence at equality. The complete sum over intermediate channels restores the divergent unmarked return. The [1,117 unnumbered displays](docs/displays-expanded.md) are tracked separately. Their proof references overlap both the named and labeled inventories. A passing build checks the submitted proofs. Run `python3 scripts/completeness.py --edition both` for the outstanding items and counterexamples.

The [heat-link score calculation](docs/expanded-scope.md#the-determinant-score-and-the-sharper-remainder) proves the covariance identity for mixed probes at every real charge. In the weak interval $C(a,m)e^2\le 1/8$, it [sharpens the fourth-order bound](UV/HeatLinkScoreDecomposition.lean) uniformly in volume. The contribution from score fluctuations drops from $24C^2$ to $\tfrac87 C^2$ in the error constant.

The [local normal field](docs/expanded-scope.md#local-normal-measurements-and-volume) gives both models a two-sided vacuum-transfer bound at fixed couplings. Every fixed-order connected coefficient per volume has a finite limit, including terms joining matter components solely through correlated normal measurements.

The [magnetic conversion square](docs/expanded-scope.md#magnetic-conversion-in-continuous-space) preserves the forward cone at every nonnegative coupling. A transverse probe with nonzero compact curl has strictly positive current spectral weight at positive coupling. Separate fixed-order bounds include the actual local normal field and ordered time integrals.

The [independent-visit mass tower](docs/expanded-scope.md#independent-visits-and-the-mass-tower) retains every internal channel. Lean proves absolute coefficient bounds at arbitrary finite hopping, the zero-charge vacuum logarithm per unit volume in the spatial limit, and the neutral response threshold in the original finite-volume Fock space.

The [angular vacuum calculation](docs/expanded-scope.md#the-real-charge-vacuum-in-angular-sectors) proves strict positivity and finiteness at every real electric charge for the conserved nonzero sectors, uniformly gapped scalar orbits and calibrated transitions through zero. The answer is independent of the auxiliary gap estimate and of how the incoming density is factored. The [joint statements](UV/OpticalAngularVacuumJoint.lean) retain the graph hypotheses and distinguish this diagonal from the coefficient used for division at electric order zero.

The [dressed flight theorem](docs/expanded-scope.md#dispersive-flights-at-arbitrary-pair-hopping) keeps arbitrary finite real hopping and proves absolute convergence order by order in electric charge, including charged carrier time frequencies. The [zero-charge vacuum](UV/RelativisticFlightSeaDenominator.lean) is finite, real and strictly positive for every allowed nonzero preparation. At arbitrary real electric charge, Lean also proves [strict positivity and finiteness of the diagonal transfer](UV/RelativisticFlightVacuumDressed.lean) for the Hamiltonian with lifted Wilson jumps. These bounds do not imply convergence of the full electric series.

[Relativistic flights](docs/expanded-scope.md#relativistic-flights-at-finite-joint-order) on the spatial cover now give absolutely integrable ordered coefficients at every finite joint order in electric charge and pair hopping. The [proof](UV/RelativisticFlightFinish.lean) keeps the jump histories, the common moving depth, one trace momentum per nonempty closed word and the independent photon four-momenta.

The [real Wilson source at fluctuating depth](docs/expanded-scope.md#real-charge-at-fluctuating-depth) now includes mixed derivatives in physical shifts and undamped probe amplitudes. At the matched radial endpoint it is twice continuously differentiable in real charge for every $\alpha>0$ and smooth above $6/7$. The [weak-charge theorem](UV/CriticalWilsonAtZero.lean) gives every finite asymptotic order at $6/7$ and a third ordinary derivative at zero above $6/11$. These are separate statements about the same source.

The [fluctuating-depth photon](docs/expanded-scope.md#unit-speed-photon-with-fluctuating-depth) has unit limiting speed and a positive spectral law in the product-selected interacting ground state. At nonzero coupling and finite nonzero momentum the law has at least two atoms when the radial position is absolutely continuous. The comparison is uniform in volume.

The [charged-transfer proof](docs/expanded-scope.md#the-isolated-neutral-ground-state) gives an isolated neutral ground state for sufficiently small hopping. Nonzero hopping in that range gives strict binding and a nonzero particle–hole component. The inverse-moment result for nonzero angular index applies to every eigenvector at all real couplings.

The [dressed optical theorem](docs/expanded-scope.md#dressed-optical-graphs-in-every-angular-sector) now covers the semibounded self-adjoint Hamiltonian, strict slab normalization and absolute graph bounds at each finite electric order. The result includes the neutral sector and arbitrary finite real hopping.

### Two tests on a photon covariance

* The [local curvature contact](UV/BareWick.lean) extracts the coefficient with two internal fields and $2N-2$ external fields for every $N\ge2$. The actual real probe may vary and vanish. The [pointwise estimate](UV/BareBudget.lean) bounds this coefficient by fixed multiples of $\|f\|^{2N-2}$ times the variance. An external contact can therefore detect a failure that division by a vacuum partition cannot remove.
* If a positive unsubtracted Stieltjes measure gives a transverse coefficient $G(z)=1/z+O(e^{-2a\sqrt z}/z)$ with $a>0$, the [first-moment argument](UV/FirstMomentDecay.lean) forces the measure to equal the unit atom at zero. This tests whether a nonfree coefficient can simultaneously have that asymptotic and that representation. The existence of such a continuum limit is a separate question.

### What changes at an integer holonomy?

Three calculations on the same quartic scalar end distinguish a finite value from a finite response to a change of source.

* For [fixed boundary data](UV/AxialMetricNorm.lean) in $H^{1/2}(S^1)$, the minimum of the normal kinetic action is $\sum_j |j-a|\,|g_j|^2$. At $a=k$ the [one-sided slopes](UV/AxialSlopes.lean) differ by $2|g_k|^2$. The resonant Fourier coefficient decides differentiability.
* At each **fixed positive** duration the full angular heat trace is finite. Its [symmetric second quotient](UV/AxialHeatCusp.lean) at zero tends to $-\infty$. The neutral channel loses at least $c_t|a|$, while the other channels together can restore at most $C_t a^2$. For the [continuous neutral loop](UV/AxialBridgeOccupation.lean), the integrated $r^{-8}$ insertion has infinite mean even though each sampled path stays off the tip almost surely. [The mass of this law](UV/AxialBridgeMass.lean) is the spectral heat trace of the zero mode.
* Summing the absolute inverse traces over the angular modes diverges. The [difference on the common complex Hilbert space](UV/AxialInverseAsymptotic.lean) is trace class near zero, with leading term $\Gamma(1/3)(2|a|/3)^{2/3}/10$. The exponent describes an integral over all heat durations.

These are tests of a flat normal connection. Applying one to a photon requires the derivative of the physical electromagnetic source map. There is a separate limit at **fixed noninteger holonomy**.

The [flat normal holonomy proof](docs/expanded-scope.md#flat-normal-holonomy-and-the-magnetic-trace) shows how shifting the angular modes changes the periodic scalar heat trace. Integer shifts leave it unchanged. Every fixed noninteger shift gives a positive leading loss of order $t^{-3/8}$ and a divergent bare relative proper-time integral.

The [horizontal magnetic comparison](UV/MagneticRatePhysical.lean) treats a radial diffusion rate between arbitrary strictly positive bounds. It gives the exact quadratic coefficient before normal sewing, a logarithm for every fixed nonzero positive trace-class preparation, and the stronger inverse-time leading term in the full scalar trace. The [finite-box estimates](docs/expanded-scope.md#thermodynamic-limit-of-completed-euclidean-coefficients) give coefficientwise convergence for the labelled Fourier action at fixed positive mass and width. Lean derives the routing and insertion identities and the simultaneous Wilson lift formula. The [three source limits](UV/ZeroBoxDerivedEndpoints.lean) cover nonexceptional transfers, all real charged two-point momenta and joint Schwartz packets.

The [spinor spectral calculation](docs/expanded-scope.md#spinor-spectra-and-the-magnetic-response) separates the pure-gauge routing test from the magnetic response. In the specified magnetic comparison the Landau sum converges absolutely at each fixed positive longitudinal scale. The subsequent integral has a positive logarithmic ultraviolet divergence when $eB\ne0$.

The [paired shell calculation](docs/expanded-scope.md#two-shell-records-and-the-rooted-heat-expansion) gives the exact short-time coefficient $C_b=n^2/((n-1)L^2)$ and a strict deficit relative to the unit Dirac cut above threshold. The weighted marked terms are finite for $N\ge 2$. Each diagonal Hessian in the unshifted routing fails absolute integrability. The [complete rooted representation](UV/PairDiracFullGraph.lean) is jointly absolutely integrable at every fixed order under the stated infrared conditions. The [formal transverse inverse](UV/PairDiracMaxwell.lean) retains its massless pole with unit tree residue.

For the [relative Wilson chord source](docs/expanded-scope.md#relative-wilson-chords-on-flat-four-tori), the graph sums and the unexpanded partition now cover **any fixed flat four-torus**, including skew period cells. Every finite graph is absolutely summable with the stated common inverse moments. For the nonzero-angular minimizing preparation at $\alpha=1$, the partition is strictly positive and smooth at every real charge. Smoothness alone leaves convergence of the infinite perturbation series undecided.

For the [unexpanded heat-link determinant](docs/expanded-scope.md#massless-susceptibility-at-real-charge), the variance of every real transverse boundary test is at least its free Maxwell value divided by $1+C(a,m)e^2$ for any real charge. When $C(a,m)e^2<1$ it is at most the free value divided by $1-C(a,m)e^2$. The same constant works for all $R\ge1$ at each $a,m>0$. At the first nonzero mode the free value for a unit polarization is $R^2$.

The [full-box heat-link expansion](docs/expanded-scope.md#the-fourth-order-heat-link-estimate) now holds in operator norm, uniformly in $R$. In unit free-variance coordinates the correction to identity is $e^2$ times the deterministic zero-field Hessian with an error at most $K(a,m)e^4$ when $C(a,m)e^2\le1/8$. The exact covariance bounds also retain the factor $e^{-2a|p|}$ on each mode. The [infinite-volume proof](docs/expanded-scope.md#stationary-limits-of-the-heat-link-law) now gives stationary transverse limits and a strict covariance deficit at every sufficiently small nonzero real charge, almost everywhere on one common punctured momentum ball. The [magnetic obstruction](docs/expanded-scope.md#the-magnetic-obstruction) uses the same normalized spatial curl in every limit at a given nonzero weak charge. Its covariance is incompatible with an unsubtracted positive transfer law, even when a static contribution is allowed. Lean also proves a [negative reflected second moment](docs/expanded-scope.md#a-smooth-negative-reflection-test) for a smooth magnetic test supported strictly in positive carrier time. This conclusion is specific to the heat-link determinant at nonzero weak charge.

The [neutral two-band transfer](docs/expanded-scope.md#susceptibility-for-a-neutral-two-band-slab) obeys the same two comparisons with $\delta=cq^2$ for $a,\sigma>0$ and $2|g|<m$. The constant is uniform in the spatial size and the slab duration. The proof retains the instantaneous Coulomb self and cross terms. At weak charge the [stationary photon limit](docs/expanded-scope.md#stationary-photons-from-neutral-slabs) exists along subsequences. The same law has both Maxwell bounds and magnetic time-reflection positivity. For almost every nonzero spatial momentum, every real transverse unit polarization has a positive squared-energy measure with quantitative weight near the Maxwell band. This permits a continuum of states and does not require an isolated photon pole.

For the [fixed-width Dirac action](docs/expanded-scope.md#fixed-width-dirac-graphs), each finite electric coefficient has a joint absolute graph bound on the slab and torus for arbitrary real hopping. The proof includes the kinetic square, pair and Coulomb contacts and charged and photon probes. Unit hopping gives the exact free shell. The estimate keeps positive physical widths fixed.

The [four-hop exchange obstruction](docs/expanded-scope.md#four-hop-exchange-at-the-radial-tip) gives a contrasting result in the switched scalar model. The joint vacuum-log coefficient at `g⁴e¹¹⁰` and a connected two-insertion coefficient at `g⁴e¹²⁰` diverge already at zero winding. Lean proves that the retraced histories and vacuum subtraction cannot cancel these divergences. The statement leaves the resummed fixed-hopping problem open.

The [optical volume and pair-response proofs](docs/expanded-scope.md#optical-volume-and-the-pair-response) cover two different regimes. The zero-charge optical vacuum has a superextensive logarithm, of order V³ for the derivative spinor at α = 2/3. The pair-curvature model has a UV-finite bare two-photon response at fixed Euclidean transfer, vanishing at least quadratically at zero. The [physical quotient theorem](docs/expanded-scope.md#the-physical-electromagnetic-quotient) gives finite bare connected coefficients at each electric order for the paired chiral block on a finite torus and slab. It covers either constrained boundary weight and the prescribed harmonic convention. Dressed elementary charged probes and the unmarked vacuum use the same geometric transfer. The [bulk corollary](docs/expanded-scope.md#a-separate-normal-momentum-on-every-bulk-photon) integrates every independent positive normal momentum together with the carrier frequencies and torus modes. The [mixed singlet theorem](docs/expanded-scope.md#a-measured-singlet-and-the-three-couplings) includes the massive scalar zero mode, unaltered quartic self-contractions and simultaneous scalar and Wilson marks at separate electric, scalar and quartic orders. The [flat Maxwell connection](docs/expanded-scope.md#the-dynamical-flat-maxwell-connection) adds all three spatial zero modes in the neutral vacuum sector. The initial holonomy is averaged once, before dividing the graph coefficients.

The [moving boundary-state theorem](docs/expanded-scope.md#arbitrary-endpoints-in-the-conserved-nonzero-sectors) treats the exact quartic slab with the unscaled readout. Every conserved nonzero angular sector has the same bound for arbitrary radial L² endpoints. A positive trace-class preparation gives one strictly positive vacuum after the entire direct sum.

In the [moving charged ground](docs/expanded-scope.md#moving-charged-ground-and-the-original-carrier-trace), the scalar two-band proof at $2|g|<m$ keeps the original zero-extended charged operator. Each closed line has its own lattice momentum and Fourier carrier. Lean sums the absolute integral over every unmarked hopping length and proves the common zero-field vacuum is at least one.

The [moving-sector estimate](docs/expanded-scope.md#moving-angular-sectors-with-a-common-gap) permits angular changes even within one closed return. For the unscaled scalar model with $2|g|<m$ and an orbit uniformly separated from zero, every overlapping loop sees one chronological angular weight. Lean reconstructs the same vacuum determinant from the opened loops and proves strict positivity for a nonzero positive trace-class preparation.

For the [ordered electromagnetic graphs](docs/expanded-scope.md#ordered-electromagnetic-graphs-at-moving-depth), a shared Maxwell field gives a finite positive bare vacuum average at every real charge for the moving scalar model with $2|g|<m$ and nonzero angular index. Lean also proves the separate joint absolute bound at every finite electric order, including Coulomb self-contractions and arbitrary unmarked hopping lengths.

For the [neutral scalar channel](docs/expanded-scope.md#neutral-endpoints-at-positive-time), the finite-slab result holds for $0<\alpha<4/3$, $0<\gamma\le\alpha/2$ and $2|g|<m$. Lean proves the radial heat kernel is strictly positive at every interior pair for every positive time, so the vacuum stays positive even when the two nonzero nonnegative endpoints have disjoint supports.

In the [spatial continuum](docs/expanded-scope.md#continuous-spatial-graph-densities-at-moving-depth), Lean proves joint absolute integrability at each finite hopping and electric order after removing one spatial translation delta per connected component. This covers finite products on the same normal history and charged endpoints at nonexceptional transfers or in joint Schwartz packets, with the zero photon harmonic omitted.

For [arbitrary real hopping](docs/expanded-scope.md#moving-charged-slabs-at-arbitrary-hopping-strength) in the charged radial ground preparation, the moving scalar and spinor slabs have a positive finite vacuum at every real electric charge. Lean checks the two-sided inverse, repeated source insertions and joint absolute bounds at each finite bare order with the same determinant in the numerator and denominator.

The [magnetic graph bound](docs/expanded-scope.md#charged-graphs-in-a-magnetic-bundle) works in any spatial basis, including in a nontrivial magnetic bundle. At fixed finite electric order the unnormalized bound is independent of the flux for fixed graph and probe bounds with the classical weight removed. Lean proves strict positivity of the neutral diagonal vacuum used for each sector’s normalization.

For the [mobile charge](docs/expanded-scope.md#mobile-charge-at-zero-and-nonzero-spatial-momentum), Lean constructs the self-adjoint Hamiltonian and proves the vacuum Laplace law at every total spatial momentum and real charge. Even at rest the two-photon term gives positive variance for nonzero charge. The depth mixture admits an absolute expansion through every finite electric order with its remainder bounded.

The [joint optical graph bound](docs/expanded-scope.md#joint-optical-bounds-in-every-conserved-angular-sector) now covers the scalar and derivative-spinor models at arbitrary finite hopping with the stated optical exponents. It keeps every independent charged closure frequency and photon four-momentum. The absolute numerator estimate is uniform over all conserved angular integers, including zero, with square-summable radial endpoint families. Connected coefficients use the chosen preparation’s nonzero vacuum.

The [angular transition proof](docs/expanded-scope.md#angular-transitions-through-zero) allows overlapping loops to exchange angular momentum through zero. A single angle runs on the radial clock. Lean proves the full weighted endpoint bound and strict vacuum positivity for every nonzero positive trace-class preparation by reflection and the short-time limit.

The [charged-loop and current estimates](docs/expanded-scope.md#charged-loops-normal-spin-and-current-coefficients) show how the convergence conditions depend on the source. For the circle comparison, each nonzero-winding sector is jointly absolutely integrable at every finite external-field order, including holonomy derivatives. The complete magnetic quadratic coefficient diverges. The same index gives the normal spin gap bound, the mass-shell current theorem, the closed and open hopping graph estimates and the continuum soft-photon theorem.

The [December 30 index](docs/edition-index.md) links each mapped result to its revised TeX lines. It includes the power-law Wilson depth threshold, operator-norm recovery of spectral atoms on both pole characters, and the incomplete Gamma identity relating midpoint and duration moments. For the massive Dirac–Maxwell parent on the transverse Euclidean four-torus, Lean identifies each fixed-order source coefficient with its signed Wick graphs and proves absolute UV convergence for each graph, including external charged and photon probes. At fixed depth its relative vacuum partition is entire in the coupling and strictly positive for real coupling. At order $k$, a single shared depth law with a finite near-zero inverse moment of order $3k$ suffices for the graph bound and cutoff limit. For the specified represented curvature, the actual local Grassmann integral yields this same normalized source with both charged and photon probes. Sampling the common readout radius from the normalized charged ground state in each finite-action geometry and averaging once with the stated Gibbs law preserves graphwise convergence without a fixed minimum radius. The Wilson inverse has the stated Fourier coefficient estimates for all sufficiently large modes.

The expanded verification now covers the radial curvature contact on the 248-ball. Starting from the weak Neumann heat equation on that ball, five integer transits suffice for the singlet proper-time trace on the fixed four-torus. Keeping every angular state raises the minimum to 127. The singular operator trace and the photon graph identifications remain open. [Trace and cycle estimates](docs/expanded-scope.md#curvature-contact-on-radial-singlets)

The [ten additional named proofs](docs/expanded-scope.md#ten-additional-named-results) include the induced Wilson source, the thermal mixture, neutral-sector thresholds and obstructions, and joint graph bounds with charged endpoints. For the compact Wilson source at $g=1$, each derivative at zero of the partition or a normalized fixed-probe correlation equals the corresponding bare coefficient times its Taylor factorial. The [scope notes](docs/expanded-scope.md#physical-electric-derivatives-of-the-compact-wilson-source) give the exact coefficient formulas and momentum-summability hypotheses. Proof checking identified and resolved a [missing restriction on the number of arrows](docs/expanded-scope.md#multiplicity-of-arrows-in-the-visit-cycle-proposition). A single Hilbert slot with countably many finite-rank arrows gives a counterexample under operator-norm control alone.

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
