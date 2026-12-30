# A proof guide to the 39 previously open statements

[At the starting revision](https://github.com/GiovanniC137z/uv-lean/tree/0794bf039cd2761d451d09f28612d2c67ceb8f23), 27 statements had partial proofs and 12 were pending. These are the same 39 statements, in current manuscript order. Each now has a proof under the recorded hypotheses. No manuscript statement was edited to obtain a positive verdict.

Each entry links to the complete statement and selected Lean theorems. The [full ledger](../verification-expanded.json) records the wider proof chain. The numbering on this page is local. Throughout, “each finite order” allows the bound to depend on the order. It gives no convergence theorem for the infinite perturbation series. In particular, the [switched two-pair divergence](#16-the-switched-two-pair-obstruction) is a verified **obstruction**. The [magnetic obstruction](#7-bulk-magnetic-obstruction) and [neutral magnetic positivity](#39-stationary-neutral-limits-and-magnetic-positivity) concern different actions.

The [current inventory](current-source.md) has 197 named results proved and two disproved as written. Neither disproved statement was among these 39. One allows [unbounded multiplicity of parallel arrows](../paper/current/UV.tex#L1686). The other lacks [measurability across a collar](../paper/current/UV.tex#L6750). Intermediate [labeled equations](equations-expanded.md) and [unnumbered displays](displays-expanded.md) have their own verdicts.

### Why the original has 197 and the corrected edition has 199

The two exceptions were already identified when this review began. Both were corrected separately. The [revised index](corrected-named.md) and [proofs](corrections.md) keep the original verdicts visible.

- **Visit cycles.** In the [one-slot counterexample](../UV/ManuscriptReviewNovInfiniteArrows.lean#L164), the arrows have summable operator norms and the pivot is invertible. Each arrow acts on a different block and contributes trace $1/4$. The sum therefore fails to be trace class. The determinants of the finite sections tend to zero. The [qualified results](expanded-scope.md#multiplicity-of-arrows-in-the-visit-cycle-proposition) cover several additional hypotheses. The [full corrected theorem](../UV/VisitDeterminant.lean) handles all successive pivots with arbitrary real weights, provided the total number of arrows is finite.
- **Rough curvature.** The [two-vertex example](../UV/RoughCurvatureTwoVertexObstruction.lean#L169) has zero angular mean and squared norm two at every radius. Those pointwise tests cannot detect a nonmeasurable change of angular frequency with radius. The full positive heat sum fails joint almost-everywhere measurability. The [qualified trace estimate](../UV/CompletionRoughCurvatureAEMeasurable.lean#L180) uses radial almost-everywhere measurability of each angular Fourier coefficient. The [complete correction](../UV/RoughCurvatureCorrected.lean) includes the one-mark cancellation and the divergence of bare curvature on the original radial and duration space.

## How to check a statement

From the root of the verification branch, build both default targets and open the [Lean index](../FocusedComparison.lean) in an editor with Lean support. The second command below prints the types of the selected theorems, including their hypotheses, without changing any source.

```sh
lake build
lake env lean FocusedComparison.lean
python3 scripts/test_focused.py
python3 scripts/focused.py --ranges --check-compiled
```

The existing GitHub verification job also runs these checks on pushes and pull requests. The last command verifies the selection against the ordered labels open at the starting revision. It checks the links from this guide to the pinned TeX statements and selected Lean types. It also checks every displayed result and direct reference in the 39 proof passages. The printed ranges include the immediate proof. In entry 35 the argument follows the proposition in prose up to the next paragraph heading.

The 52 distinct direct references resolve to 48 proved results and four explicit inputs. Some targets also occur among the 39 statements or the displayed results. The compiled check covers these references and all root-project citations for the 199 named verdicts, including both counterexample witnesses. It checks that each name refers to a theorem in Lean. Shared citations count once in the combined total. The root log reports the 8,398 distinct theorem citations for named verdicts. Three named records also use 40 distinct theorems from the separately audited Jordan companion. The two projects have different Lean versions. A citation count measures neither the number of distinct findings nor the completeness of the surrounding prose. Run the full audit separately as described in the [repository instructions](../README.md).

To check the companion references as well, follow the [companion build instructions](../jordan/README.md) and then run the following from the repository root.

~~~sh
python3 scripts/focused.py --check-jordan
~~~

The companion check uses its own pinned Lake environment. No compiled proof is transferred between toolchains.

Compare the indicated TeX statements with the theorem types and the definitions they use. Lean checks the proofs of the formal statements. The correspondence to the text is a separate mathematical review. The default audit covers every project theorem and checks transitive axiom dependencies.

- [Heat traces, Wilson determinants and the magnetic limit](#heat-traces-wilson-determinants-and-the-magnetic-limit)
- [Ground states and moving charged sectors](#ground-states-and-moving-charged-sectors)
- [Optical and constitutive actions](#optical-and-constitutive-actions)
- [Dispersive carriers and local interactions](#dispersive-carriers-and-local-interactions)
- [Ward identities, optical inclusion and spatial limits](#ward-identities-optical-inclusion-and-spatial-limits)

## Checking the intermediate steps

The [additional Lean types](../FocusedComparison.lean#L215) include intermediate estimates that distinguish several of the claims below. Across these 39 statements and their immediate arguments the equation ledger has seven labeled results. The display ledger adds 82 proved displays and 13 definitions or hypotheses. These 89 proof mappings overlap the named proofs. They do not add to the 197 named results or close the ledgers away from these passages.

| Entries | Question to check | Proof |
| --- | --- | --- |
| 1 | Where do the two horizontal densities come from? | [Squaring the free momentum](../UV/MagneticRatePlaneMeasure.lean#L47) gives $du/(4\pi)$. [Integrating the translated modes](../UV/MagneticRatePlaneRoot.lean#L29) gives $\lvert b\rvert/(2\pi)$ per Landau level. The [error bound](../UV/MagneticRatePlaneResult.lean#L19) is uniform in field and duration. |
| 3 | What happens to a constant shift around a nonzero winding? | The [winding phase](../UV/HeatLinkCoverWinding.lean#L41) multiplies the residual field. The [magnetic estimate](../UV/HeatLinkCoverResolvent.lean#L36) controls the actual inverse. |
| 4 | Do marks on one chord count? | The [mixed contact bound](../UV/HeatLinkContactBounds.lean#L33) includes all marks on one chord. |
| 5–6 | Does differentiating along the charge curve retain its curvature term? | The [second derivative](../UV/CriticalWilsonLogSource.lean#L20) includes the first differential applied to the second marked kernel. The [exponential bound](../UV/CriticalWilsonExponentialWindow.lean#L28) covers the whole charge window. |
| 4–6 | Must one mode sum be taken first? | The [joint coefficient limit](expanded-scope.md#a-joint-limit-for-the-wilson-coefficients) permits independent finite sets. At each electric order the [vacuum section](../UV/CriticalWilsonJointVacuum.lean#L37) has a positive constant term. |
| 12 | Does the time bound cover all subintervals? | The [weights](../UV/MovingSeamMaxIntervals.lean#L37) act on the common trajectory. The [maximal and frequency estimates](../UV/MovingSeamMaxSlab.lean#L54) are uniform over the intervals. |
| 20–28, 30 | Can a different decomposition of the same preparation change a signed coefficient? | The [column criterion](../UV/OpticalStateTraceCost.lean#L28) and [common density](../UV/OpticalStateTracePath.lean#L32) explain why the results agree. The [applications](expanded-scope.md#which-normal-state-enters-an-optical-graph) include sector normalization, mixed orders, continuous space and dispersive flights. |
| 20, 23 | How large is the error from retaining finitely many columns? | The [omitted weight](../UV/OpticalStateTraceTail.lean#L24) is the least nuclear cost of the difference. The [graph bound and connected limit](../UV/OpticalStateTraceFinite.lean#L23) keep the momentum integrations intact. |
| 33–34 | Do samples at different times come from a common field? | The [common process](../UV/LocalNormalSpectrumResult.lean#L21) has the [required joint laws](../UV/LocalNormalSpectrumLaw.lean#L40). The [time-slice bound](../UV/LocalNormalSpectrumUniform.lean#L46) holds uniformly in time and region. |
| 35 | Where is the soft momentum factor for each label obtained? | Starting with the [rooted coupled square](../UV/PairPlaneMixedRoot.lean#L20), the [bound](../UV/PairPlaneMixedTotal.lean#L39) retains both labels at a contact. |
| 35 | Does the pole depend on holding the direction fixed? | The [limit](../UV/PairPlaneFrameResult.lean#L24) is uniform over the three unit directions in the test. The [change of basis](../UV/PairPlaneFrameOrigin.lean#L51) preserves the residue for two descriptions of the same transverse response. |
| 37 | Can an exceptional polarization axis meet a grid point? | Yes. The [packet comparison](../UV/ZeroBoxUniformIndependence.lean#L35) keeps every sampled value and shows the difference between two admissible choices vanishes in the limit. |
| 39 | Is a uniform spectral gap possible when the comparison parameter exceeds $1/73$? | The [wider interval](../UV/PhotonLimitWindowMass.lean#L50) and [stationary limit](../UV/PhotonLimitWindowStationary.lean#L46) rule out a positive gap for every $0\le\delta<1$. |

## Heat traces, Wilson determinants and the magnetic limit

### 1. Horizontal magnetic heat trace

For the stated uniformly bounded, strictly positive radial diffusivity, the coefficient of $b^2$ is $e^{-tH}/[6(4\pi)^2]$ on the full normal space. Every fixed nonzero positive trace-class preparation gives a logarithmic divergence against $dt/t$. In the unweighted trace the leading term is $b^2/[60(4\pi)^2t]$. Higher fixed powers are integrable at zero. The [joint limit](../UV/MagneticRatePlaneJointLimit.lean#L44) also allows a varying nonzero field with $bt\to0$ as $t\downarrow0$. For fixed $b\ne0$ the [unexpanded prepared loss](../UV/MagneticRatePlaneFixed.lean#L17) tends to $b^2\operatorname{Tr}(\rho)/[6(4\pi)^2]$.

[`prop:horizontal-magnetic-word-uv`](../paper/current/UV.tex#L7077-L7092) · [Lean types](../FocusedComparison.lean#L8-L11) · [`physical_quadratic`](../UV/MagneticRatePhysical.lean#L71) · [`state_logarithm`](../UV/MagneticRateResponse.lean#L28) · [`physical_trace`](../UV/MagneticRatePhysical.lean#L89) · [`physical_coefficients`](../UV/MagneticRatePhysical.lean#L95)

### 2. Susceptibility above the spin-kernel threshold

The integral of the spin-kernel norm is $3\sqrt{\pi}/(4a)$. Above that mass, for $\delta=C(a,m)e^2<1$, the two comparison factors for the unsampled transverse covariance are $(1+\delta)^{-1}$ and $(1-\delta)^{-1}$. A unit polarization at the first nonzero mode grows on the scale $R^2$. The source retains its real charge throughout.

[`thm:softward-real-charge-uv`](../paper/current/UV.tex#L8337-L8357) · [Lean types](../FocusedComparison.lean#L14-L16) · [`fixed_real_charge`](../UV/ZeroKuboSusceptibility.lean#L50) · [`first_mode`](../UV/ZeroKuboMonochromatic.lean#L66) · [`finite_identities`](../UV/HeatLinkScoreResponse.lean#L25)

### 3. Susceptibility at every positive mass

Localization and gauge cancellation give a bound on the second difference of the actual log determinant. It yields the lower comparison at every real charge and the upper one for $\delta<1$, uniformly in $R\ge1$. The classical Hessian also retains $e^{-2a|p|}$ inside its mode sum.

[`thm:softward-allmass-uv`](../paper/current/UV.tex#L8437-L8444) · [Lean types](../FocusedComparison.lean#L19-L22) · [`exact_second_difference`](../UV/ZeroKuboLogBound.lean#L24) · [`all_positive_mass`](../UV/ZeroKuboSusceptibility.lean#L39) · [`classical`](../UV/HeatLinkScoreDirection.lean#L43) · [`full_identities`](../UV/HeatLinkScoreResponse.lean#L38)

### 4. Real Wilson determinant at fluctuating depth

With one radial draw and one Maxwell field, the partition function is continuous, finite and at least one if $p>3\alpha$ or if $p=3\alpha$ and $B_V\le A_j$. Strict inequalities give smooth charge dependence. For fixed Fourier variations, both internal mode sets may approach their limits together at every covered order. One divides by the common vacuum after integration over the original depth. See [the mixed coefficients](../UV/CriticalWilsonJointIdentification.lean#L57).

[`thm:dualrev-uvheat-real`](../paper/current/UV.tex#L9183-L9206) · [Lean types](../FocusedComparison.lean#L25-L27) · [`real_charge`](../UV/CriticalWilsonResults.lean#L74) · [`absolute_patterns`](../UV/CriticalWilsonGraphAbsolute.lean#L56) · [`fixed_mixed`](../UV/CriticalWilsonAtZero.lean#L30)

### 5. Charge derivatives at exact matching

At $p=d-1=3\alpha$ and $V/(32\pi^2m^2)=2|j|/p$, the charged source is twice continuously differentiable for every $\alpha>0$ and smooth for $\alpha>6/7$. This includes open tests and mixed variations of the pre-readout shifts and photon probes. The latter threshold is sufficient.

[`prop:uvheat-critical-charge`](../paper/current/UV.tex#L9315-L9327) · [Lean types](../FocusedComparison.lean#L30-L32) · [`matched_critical_charge`](../UV/CriticalWilsonResults.lean#L67) · [`mixed_quotient`](../UV/CriticalWilsonInterchange.lean#L60) · [`fixed_coefficients`](../UV/CriticalWilsonOriginal.lean#L44)

### 6. Weak-charge expansion at the origin

At matching, $\alpha=6/7$ permits an asymptotic expansion at zero through each finite order. For $0<\alpha<6/7$, the proved range is $N<4(d+1)/(6-7\alpha)$ with $d=1+3\alpha$. The normalized coefficients are obtained by dividing the two integrated series, with lower orders included in the recursion. For $\alpha>6/11$ the ordinary third derivative exists at zero. At arbitrary real probe amplitudes the [original mixed source](../UV/CriticalWilsonJointIdentification.lean#L48) also admits independent truncations of external modes and external powers. No assertion about summing all electric orders is needed.

[`cor:uv-geom-charge-origin`](../paper/current/UV.tex#L9502-L9518) · [Lean types](../FocusedComparison.lean#L35-L37) · [`weak_charge_origin`](../UV/CriticalWilsonAtZero.lean#L60) · [`charge_jet`](../UV/CriticalWilsonAtZero.lean#L49) · [`quotient_three`](../UV/CriticalWilsonOrdinary.lean#L57)

### 7. Bulk magnetic obstruction

For fixed $a,m>0$ and sufficiently small charge, every sequence of box sizes tending to infinity has a subsequence with a stationary transverse limit. For small nonzero charge, all such limits obey the soft deficit $(1-ce^2)|p|^{-2}$ as an upper bound almost everywhere in a common punctured ball. A spatial curl probe excludes an unsubtracted positive spectral representation for this model. A smooth reflected test also has negative second moment.

[`thm:bulk-magnetic-uv`](../paper/current/UV.tex#L17861-L17878) · [Lean types](../FocusedComparison.lean#L40-L43) · [`bulk_magnetic_uv`](../UV/HeatBulkMagneticTheorem.lean#L50) · [`bulk_reflection_obstruction_uv`](../UV/HeatBulkMagneticConsequence.lean#L49) · [`mixed_covariance`](../UV/HeatLinkScorePair.lean#L63) · [`charge_sensitive`](../UV/HeatLinkScoreDecomposition.lean#L57)

## Ground states and moving charged sectors

### 8. Mobile charged transfer

At fixed momentum and real charge, the vacuum transfer has a probability on $[M,\infty)$. The two-photon term $3e^4\gamma_r^2/(2m^2)$ makes the variance positive even at rest when $e\ne0$. Mixing over conserved depth with all inverse moments preserves nontrivial support and gives absolute bounds at every finite order, including contacts. The measurable transverse frame keeps both unit vectors at zero momentum.

[`prop:sp-uv-mobile-transfer`](../paper/current/UV.tex#L18247-L18268) · [Lean types](../FocusedComparison.lean#L46-L49) · [`mobile_pair`](../UV/TransverseBasisMobile.lean#L27) · [`mobile_transfer`](../UV/PauliFierzResult.lean#L44) · [`borel_pair`](../UV/TransverseBasisChoice.lean#L63) · [`keeps_pair`](../UV/TransverseBasisComplete.lean#L75)

### 9. Unit limiting speed at fluctuating depth

For the product-selected ground state at any finite real charge, the normalized transverse mode has a unit-mass law in squared spectral value. The two-sided bound at nonzero frequency gives concentration at unit speed as nonzero momentum tends to zero, uniformly in volume. At nonzero charge and fixed $k>0$, absolute continuity in radial position forces at least two distinct atoms.

[`prop:closure-uv-radial-light`](../paper/current/UV.tex#L18383-L18407) · [Lean types](../FocusedComparison.lean#L52-L54) · [`unit_speed_radial_light`](../UV/OpticalEndpointLightResult.lean#L20) · [`unit_speed`](../UV/OpticalEndpointLightSpeed.lean#L38) · [`two_atoms`](../UV/OpticalEndpointLightSpread.lean#L58)

### 10. Neutral ground state and charged endpoints

At finite volume and positive $m,\kappa$ the charged Hamiltonian is semibounded and self-adjoint for all real couplings. Small hopping yields an isolated neutral ground and positive endpoint measures. Small nonzero hopping also gives strict binding and a pair component. For $j\ne0$ every eigenvector has all inverse radial moments, without a small-hopping restriction.

[`prop:cl-gauss-charge-uv`](../paper/current/UV.tex#L18872-L18883) · [Lean types](../FocusedComparison.lean#L57-L60) · [`charged_transfer`](../UV/OpticalEndpointFormTransfer.lean#L37) · [`strict_drop`](../UV/OpticalEndpointFormStrictDrop.lean#L26) · [`endpoints`](../UV/OpticalEndpointFormCorrelation.lean#L26) · [`charged_localization`](../UV/RadialLipschitzTransfer.lean#L29)

### 11. Ordered charged transfer on the slab

With the Gauss zero mode fixed and $2|g|<m$, the bare vacuum normalization is positive and finite at any real electric charge. At each finite electric order the same ordered source controls durations, charged spatial momenta, photon four-momenta and the radial law jointly, including Coulomb self-contractions.

[`prop:physical-moving-ordered-uv`](../paper/current/UV.tex#L19851-L19861) · [Lean types](../FocusedComparison.lean#L63-L65) · [`physical_moving_ordered`](../UV/OpticalEndpointOrderedPhysical.lean#L25) · [`time_connected`](../UV/OpticalEndpointOrderedConnected.lean#L54) · [`full_absolute`](../UV/OpticalEndpointOrderedExponential.lean#L56)

### 12. Carrier-frequency traces of moving lines

For the nonzero angular ground preparation, scalar hopping with $2|g|<m$, and the stated neutral endpoint tests, an absolute bound retains one spatial and one carrier-frequency trace per closure. It integrates the remaining hop times and the test packets. Individual factors need no frequency conservation along a varying radial trajectory.

[`prop:seam-moving-frequencies-uv`](../paper/current/UV.tex#L19971-L19987) · [Lean types](../FocusedComparison.lean#L68-L70) · [`seam_moving_frequencies`](../UV/OpticalEndpointHopResult.lean#L70) · [`graph_rule`](../UV/OpticalEndpointGraphs.lean#L79) · [`finite_subtraction`](../UV/OpticalEndpointConnected.lean#L50)

### 13. Arbitrary finite scalar or derivative hopping

With the nonzero angular ground preparation and the same slab tests, the bare electric graph bounds extend to any real hopping strength in the two-band scalar or four-slot derivative model. The vacuum transfer stays finite and positive at real charge. The argument controls the full ordered determinant at fixed hopping.

[`thm:seam-moving-allg-uv`](../paper/current/UV.tex#L20115-L20126) · [Lean types](../FocusedComparison.lean#L73-L75) · [`physical_moving_allg`](../UV/OpticalEndpointArbitraryResult.lean#L70) · [`arbitrary_complete`](../UV/OpticalEndpointArbitraryResult.lean#L58) · [`reference_bound`](../UV/MovingVacuumPowerTransfer.lean#L30)

### 14. Uniformity over conserved angular sectors

For the exact quartic metric and Dirichlet outer endpoint, the cost of graph $\Gamma$ between radial endpoints is at most $C_{T,\Gamma}\|v\|_2\|w\|_2$ uniformly over $|j|\ge1$. Nonzero positive trace-class preparations on the sum of these sectors have a single positive vacuum normalization.

[`cor:seam-moving-bfv-uv`](../paper/current/UV.tex#L20262-L20275) · [Lean types](../FocusedComparison.lean#L78-L80) · [`uniform_graph`](../UV/OpticalEndpointGapSample.lean#L47) · [`seam_moving_bfv`](../UV/OpticalEndpointGapResult.lean#L50) · [`moving_bfv`](../UV/OpticalAngularVacuumJoint.lean#L38)

### 15. Closed scalar returns with angular shifts

Angular labels can change inside a return on the stated orbits with a common gap from zero. At $2|g|<m$ the scalar estimates cover arbitrary square-integrable endpoints. After averaging over a nonzero positive preparation, the normalized connected coefficients retain the joint absolute bounds.

[`prop:seam-moving-shifts-uv`](../paper/current/UV.tex#L20367-L20377) · [Lean types](../FocusedComparison.lean#L83-L85) · [`seam_moving_shifts`](../UV/OpticalEndpointShiftResult.lean#L70) · [`orbit_connected`](../UV/OpticalEndpointShiftResult.lean#L53) · [`moving_orbit`](../UV/OpticalAngularVacuumJoint.lean#L45)

### 16. The switched two-pair obstruction

A contractible quadrilateral gives at least logarithmic divergence of the bare vacuum logarithm at $g^4e^{110}$ and of a normalized connected response to two smooth transverse insertions at $g^4e^{120}$. The proof tracks signs and subtractions. This concerns joint coefficients at fourth hopping order. A fixed nonzero hopping strength is a separate question.

[`prop:seam-uv-two-pair`](../paper/current/UV.tex#L20631-L20640) · [Lean types](../FocusedComparison.lean#L88-L91) · [`seam_uv_two_pair`](../UV/ExchangeDepthConclusion.lean#L61) · [`signed_vacuum`](../UV/ExchangeDepthPowersOfCharge.lean#L40) · [`signed_response`](../UV/ExchangeDepthPowersOfCharge.lean#L46) · [`logarithmic`](../UV/ExchangeDepthLogFloor.lean#L51)

## Optical and constitutive actions

### 17. Neutral scalar optical hopping

On the finite slab, the scalar range $0<\alpha<4/3$, $0<\gamma\le\alpha/2$ with $2|g|<m$ includes $j=0$. Strict positivity holds for nonzero nonnegative radial endpoints even if their supports are disjoint. The joint bounds include open chains with canonical endpoint charges, and the real-charge vacuum normalization is finite and positive.

[`prop:optical-neutral-uv`](../paper/current/UV.tex#L20902-L20916) · [Lean types](../FocusedComparison.lean#L94-L96) · [`optical_neutral`](../UV/OpticalEndpointInteriorConclusion.lean#L27) · [`physical_positive`](../UV/OpticalEndpointInteriorPhysicalEnds.lean#L48) · [`neutral_absolute`](../UV/OpticalEndpointInteriorUniform.lean#L30)

### 18. Optical Hamiltonian and ordered graphs

For scalar $\alpha<4/3$ or derivative-spinor $\alpha<4/5$, with $\alpha>0$ and $0<\gamma\le\alpha/2$, the Hamiltonian is semibounded and self-adjoint in every angular sector at all finite real couplings. Nonzero nonnegative radial endpoints give finite positive normalization. Marked contacts and endpoint phases enter the fixed-order estimates.

[`thm:optical-moving-dressed-uv`](../paper/current/UV.tex#L21073-L21090) · [Lean types](../FocusedComparison.lean#L99-L101) · [`dressed_all`](../UV/OpticalEndpointFormResult.lean#L34) · [`dressed_optical`](../UV/OpticalEndpointDressedOptical.lean#L39) · [`fixed_realized`](../UV/OpticalAngularVacuumConserved.lean#L70)

### 19. Uniform joint bound for conserved angular labels

For $b=0,1$, $(3+2b)\alpha/2<2$ and $0<\gamma\le\alpha/2$, the graph bound retains independent charged carrier frequencies as well as the spatial and photon sums. The numerator bound is uniform in all conserved integers, including zero. For square-summable packets the vacuum divisor must be nonzero and its reciprocal may depend on the preparation.

[`thm:seam-calibrated-joint-uv`](../paper/current/UV.tex#L21236-L21258) · [Lean types](../FocusedComparison.lean#L104-L106) · [`seam_calibrated_joint`](../UV/OpticalEndpointConnected.lean#L59) · [`graph_rule`](../UV/OpticalEndpointGraphs.lean#L79) · [`connected_recursion`](../UV/OpticalEndpointConnected.lean#L28)

### 20. Calibrated angular transitions through zero

Under the same exponent conditions, a common geometric path handles overlapping loops with conjugate angular shifts, including visits to zero. The unnormalized graph bound is bilinear in the endpoint norms. A positive nonzero trace-class preparation gives one finite positive vacuum normalization, even though individual angular integrands may be complex.

[`cor:seam-optical-shifts-uv`](../paper/current/UV.tex#L21386-L21400) · [Lean types](../FocusedComparison.lean#L109-L111) · [`seam_optical_shifts`](../UV/OpticalEndpointCircleConnected.lean#L43) · [`optical_shifts`](../UV/OpticalAngularVacuumJoint.lean#L66) · [`vacuum_positive`](../UV/OpticalEndpointCircleNormalize.lean#L48)

### 21. Two constitutive boundary sources

The prescribed volume and displacement laws, constrained normal measure and four-arrow pairing recover the optical spinor hopping and its adjoint. The ordinary boundary weight and the weight with the additional positive magnetic contribution both obey the joint electric-order bound on this slab and torus, at arbitrary fixed finite hopping.

[`prop:constitutive-source-uv`](../paper/current/UV.tex#L21595-L21611) · [Lean types](../FocusedComparison.lean#L114-L117) · [`displacement_spin`](../UV/OpticalEndpointSourceDisplacement.lean#L43) · [`constitutive_source`](../UV/OpticalEndpointSourceApplication.lean#L41) · [`source_graph`](../UV/OpticalEndpointSourceApplication.lean#L34) · [`constitutive_vectorial_pole`](../UV/ContinueConstitutiveMagnetic.lean#L161)

### 22. Transport of the retained chiral block

On the paired charge space with the specified onsite mass and filled negative eigenspace, a unitary map transports the physical block, adjoints, source insertions and reference vacuum to the optical spinor. It preserves the signed graph coefficients in both conserved and shifting angular sectors. Source-limit identities apply on their stated domains.

[`prop:omega-chiral-uv`](../paper/current/UV.tex#L21835-L21851) · [Lean types](../FocusedComparison.lean#L120-L123) · [`omega_weyl_charge_identification`](../UV/ContinueOmegaResultChiral.lean#L125) · [`physical_coefficient_identity`](../UV/OpticalEndpointWeylResult.lean#L51) · [`physical_conserving`](../UV/OpticalEndpointWeylResult.lean#L26) · [`physical_shifting`](../UV/OpticalEndpointWeylResult.lean#L39)

### 23. Bare coefficients on the Abelian quotient

For the amended $\Omega_\alpha$ action, massive paired matter, prescribed harmonic mode and positive nonzero trace-class preparation, the connected electromagnetic and elementary dressed charged coefficients have absolute bounds at each finite electric order without momentum cutoffs or UV counterterms. These include exchange, contact terms and simultaneous short durations on the finite slab and torus.

[`thm:omega-quotient-uv`](../paper/current/UV.tex#L21930-L21946) · [Lean types](../FocusedComparison.lean#L126-L128) · [`omega_quotient`](../UV/OpticalEndpointQuotientResult.lean#L26) · [`physical_gauss_hamiltonian_reduction`](../UV/MovingGaussReductionTheorem.lean#L41) · [`dressed_value`](../UV/OpticalEndpointQuotientEdges.lean#L38)

### 24. Dynamical flat connection

For the trivial bundle, constant normalized holonomy endpoints and zero total charge, the bound includes the dynamical spatial Maxwell zero modes. The three rotor coordinates have the required heat and Wick moments. One common holonomy cell and normal history give the vacuum logarithm and connected nonzero-mode transverse responses.

[`cor:constitutive-holonomy-uv`](../paper/current/UV.tex#L21984-L21994) · [Lean types](../FocusedComparison.lean#L131-L133) · [`constitutive_holonomy`](../UV/OpticalEndpointRotorResult.lean#L27) · [`neutral_projection`](../UV/OpticalEndpointRotorOrders.lean#L71) · [`rotor_positive`](../UV/OpticalEndpointRotorVacuum.lean#L43)

### 25. Magnetic line bundles

For each flux sector the marked numerator bound, with the classical factor removed, is uniform in the flux at fixed graph, matrix and test bounds. It permits bounded source-independent intertwiners with the adjoint lower block and equivariant endpoint sections. The inverse vacuum used in normalization can depend on the sector.

[`prop:constitutive-magnetic-uv`](../paper/current/UV.tex#L22072-L22089) · [Lean types](../FocusedComparison.lean#L136-L139) · [`constitutive_magnetic_uv`](../UV/OpticalEndpointBundleResult.lean#L51) · [`magnetic_sectors`](../UV/OpticalEndpointBundleSector.lean#L37) · [`sector_strict`](../UV/OpticalEndpointBundleTraceVacuum.lean#L82) · [`sector_ratio`](../UV/OpticalEndpointBundleClassical.lean#L38)

### 26. Massive singlet and mixed contacts

For the selected optical source, each joint electric, scalar-character and quartic order at zero coupling has an absolute bound at arbitrary fixed finite hopping. The graph measure retains quartic self-contractions, mixed Wilson contacts and smooth singlet insertions with the common diagonal preparation.

[`thm:omega-singlet-uv`](../paper/current/UV.tex#L22232-L22242) · [Lean types](../FocusedComparison.lean#L142-L144) · [`omega_singlet`](../UV/OpticalEndpointSingletOrders.lean#L57) · [`optical_quartic`](../UV/OpticalEndpointSingletOptical.lean#L33) · [`optical_contact`](../UV/OpticalEndpointSingletOptical.lean#L23)

### 27. Independent transverse bulk photons

For either constitutive boundary choice, the sine transform adds a normal momentum for each bulk line. The estimate is joint in those variables, carrier frequencies and spatial momenta. It covers open and closed charged graphs under the stated finite-slab preparations and includes both conserved and moving angular data.

[`cor:constitutive-bulk-uv`](../paper/current/UV.tex#L22358-L22367) · [Lean types](../FocusedComparison.lean#L147-L149) · [`constitutive_bulk`](../UV/OpticalEndpointBulkResult.lean#L28) · [`paired_physical`](../UV/OpticalEndpointBulkVacuum.lean#L34) · [`bulk_graph`](../UV/OpticalEndpointBulkOrders.lean#L38)

### 28. Continuous spatial graph densities

At finite joint hopping and electric order, remove one spatial translation delta per connected component. Densities and finite products on one normal history are then absolutely integrable against square-integrable endpoints. Charged endpoints require nonexceptional transfers or joint Schwartz packets. A forced zero spatial photon bridge follows the stated omission convention.

[`prop:omega-continuum-uv`](../paper/current/UV.tex#L22437-L22451) · [Lean types](../FocusedComparison.lean#L152-L154) · [`omega_continuum`](../UV/OpticalEndpointInfiniteConclusion.lean#L51) · [`continuous_normal_graph`](../UV/OpticalEndpointInfiniteEndpoints.lean#L56) · [`graph_joint`](../UV/OpticalEndpointInfiniteJoint.lean#L46)

## Dispersive carriers and local interactions

### 29. Massive flights at finite joint order

With the harmonic photon fixed to zero, compensation of the lifted magnetic current gives absolute bounds on the ordered transfer at finite joint hopping and electric order. Each nonempty closed word retains a spatial trace momentum. This result uses flight histories and hop times. The next theorem addresses the charged time-frequency trace.

[`prop:carrier-flight-uv`](../paper/current/UV.tex#L23205-L23218) · [Lean types](../FocusedComparison.lean#L157-L159) · [`carrier_flight_uv`](../UV/RelativisticFlightGraph.lean#L67) · [`moving_depth_flights`](../UV/RelativisticFlightFinish.lean#L52) · [`raised_transport`](../UV/RelativisticFlightFinish.lean#L32)

### 30. Dressed flights and the real-charge diagonal

At any finite real pair hopping, the graph proof retains charged space and time modes and independent photon four-momenta at each finite electric order. The physical Hamiltonian with lifted magnetic jumps has strictly positive finite diagonal transfer for the nonzero positive preparation at every real charge. Order-by-order division uses the zero-charge vacuum. Equality with a resummed electric series is a separate question.

[`thm:carrier-flight-dressed-uv`](../paper/current/UV.tex#L23394-L23403) · [Lean types](../FocusedComparison.lean#L162-L165) · [`carrier_flight_real_and_orders`](../UV/RelativisticFlightVacuumDressed.lean#L64) · [`carrier_flight_dressed_uv`](../UV/RelativisticFlightSeaResult.lean#L71) · [`vacuum_positive`](../UV/RelativisticFlightVacuumTrace.lean#L29) · [`flight_independent`](../UV/OpticalAngularVacuumIdentified.lean#L71)

### 31. Independent mass visits and neutral thresholds

The normalized graph bound includes the infinite internal tower at each electric order, and at zero charge the slab vacuum logarithm per spatial volume has a finite limit. At zero hopping the continuum threshold is $\sqrt{|P|^2+(m_i+m_j)^2}$. At arbitrary fixed hopping and zero charge, the nonzero-momentum neutral response lies at least $\sqrt{|P|^2+4m^2}$ above the ground energy.

[`prop:carrier-mass-visits-uv`](../paper/current/UV.tex#L23701-L23714) · [Lean types](../FocusedComparison.lean#L168-L171) · [`carrier_mass_visits_uv`](../UV/RelativisticFlightTowerResult.lean#L31) · [`all_modes`](../UV/RelativisticFlightTowerIntegrable.lean#L40) · [`bulk_log`](../UV/RelativisticFlightTowerPressure.lean#L48) · [`neutral_response`](../UV/RelativisticFlightTowerResponse.lean#L58)

### 32. The fixed-width Dirac action

For the prescribed harmonic mode and onsite vacuum endpoints, the bound retains independent carrier and photon integrations with kinetic, hopping and Coulomb contacts, including the endpoint Gauss phases. Any finite real hopping multiplier is allowed in the graph estimate. The free mass-shell identity uses multiplier one.

[`prop:repair-dirac-uv`](../paper/current/UV.tex#L24016-L24028) · [Lean types](../FocusedComparison.lean#L174-L177) · [`fixed_width`](../UV/PairDiracRepairAllOrders.lean#L56) · [`graph_bound`](../UV/PairDiracRepairWiring.lean#L50) · [`quotient_value`](../UV/PairDiracRepairRecursion.lean#L53) · [`repair_hamiltonian_shell`](../UV/ContinueRepairResultDirac.lean#L42)

### 33. Local normal measurements and spatial volume

For $0<\delta<3/5$, finite slab duration and nonnegative scalar quartic coupling, both finite-region Hamiltonians are semibounded and $|\log Z_D(T)|\le C_T V$ for cubes of volume $V\ge1$. Integrability in relative centers gives volume limits at each fixed order, in hopping at zero electric charge for the first model and jointly in $(g,y,\lambda)$ for the second.

For the [spatially smeared normal field](expanded-scope.md#one-gaussian-field-for-all-the-local-measurements), Lean now derives the covariance from the proper-time integral. On real $L^2(D)$ it has trace $V$ and norm at most $L=\sup_k|\widehat h(k)|^2/(2\sqrt{|k|^2+M^2})$. For $0\le4\epsilon L\le1$ and $\epsilon\ge0$ the [exact logarithmic formula](../UV/LocalNormalSpectrumMoment.lean#L48) gives $\log \mathbb E \exp(\epsilon\int_D X_t(x)^2\,d^3 x)\le 2\epsilon V$. The [connected coefficients](../UV/LocalNormalSpectrumComponents.lean#L77) use this same process. The Hamiltonian proof also needs the canonical identities on the free core.

[`prop:replacement-local-normal-uv`](../paper/current/UV.tex#L25099-L25112) · [Lean types](../FocusedComparison.lean#L180-L182) · [`replacement_local_normal_uv`](../UV/LocalNormalResult.lean#L27) · [`joint_extensive`](../UV/LocalNormalJointLimit.lean#L44) · [`rooted`](../UV/LocalNormalRooted.lean#L28)

### 34. The conversion Hamiltonian and the forward cone

At every nonnegative conversion strength, the full-space Hamiltonian is nonnegative and self-adjoint with invariant vacuum and joint spectral support $E\ge|\mathbf P|$. At positive strength a nonzero transverse curl test has positive current weight. Connected source coefficients are absolutely integrable at fixed order with the local normal measurements. In a contact both incidences read the same normal variable. The [conversion calculation](../UV/LocalNormalSpectrumConversion.lean#L64) retains the full moment table and gives the joint slab integral before integrating out relative centers.

[`prop:replacement-conversion-cone-uv`](../paper/current/UV.tex#L25400-L25412) · [Lean types](../FocusedComparison.lean#L185-L188) · [`replacement_conversion_cone_uv`](../UV/MagneticConversionResult.lean#L28) · [`joint_cone`](../UV/MagneticConversionSpectrum.lean#L32) · [`positive_current`](../UV/MagneticConversionMatrixElement.lean#L50) · [`magnetic_sum`](../UV/TransverseBasisMagnetic.lean#L30)

## Ward identities, optical inclusion and spatial limits

### 35. Complete rooted heat vertices and the perturbative pole

On the specified four-dimensional sector plane, complete vertices have a rooted absolute bound, even at simultaneous short durations. Closed vertices absorb both ends of each massless photon denominator. Tested charged chains retain the [infrared prescription](../paper/current/UV.tex#L27714-L27720). The transverse two-point function has a formal massless pole. At each order the [uniform limit](expanded-scope.md#a-uniform-limit-on-the-unit-sphere) allows the transfer direction and both unit probes to vary. Its tree residue is the transverse projector. No absolute bound on individual unrooted pieces is claimed.

[`prop:ward-normal-graphs-uv`](../paper/current/UV.tex#L27595-L27603) · [Lean types](../FocusedComparison.lean#L191-L193) · [`maxwell_graphs`](../UV/PairDiracFullGraph.lean#L40) · [`mixed_graphs`](../UV/PairDiracFullGraph.lean#L32) · [`photon_pole`](../UV/PairDiracMaxwell.lean#L24)

### 36. The inclusive optical obstruction

For a common parity-even determinant, a charged mass atom of rank $r\ge1$, a shared nonzero transverse readout and the stated positive inclusive cut, the bare quadratic coefficient at nonzero transfer diverges logarithmically. The lower bound has coefficient $r/(12\pi^2)$. Positivity and inclusion of the pair channel are physical hypotheses.

[`prop:parity-optical-log-uv`](../paper/current/UV.tex#L28354-L28367) · [Lean types](../FocusedComparison.lean#L196-L198) · [`determinant_obstruction`](../UV/ParityAnalyticObstruction.lean#L19) · [`physical_jump`](../UV/ParityAnalyticJump.lean#L27) · [`optical_of_physical`](../UV/ParityAnalyticOptical.lean#L47)

### 37. Euclidean coefficients in the spatial box limit

After the overall translation delta is removed, completed closed components converge at moving nonexceptional transfers, with continuous external polarizations near nonzero momenta. The elementary charged two-point result allows all real momenta. Joint Schwartz packets converge with the same volume normalization at each finite electric order. The [polarization calculation](expanded-scope.md#external-polarizations-in-the-box-limit) also treats compact nonexceptional families and the exceptional axes of a measurable frame.

[`cor:seam-uv-open-boxlimit`](../paper/current/UV.tex#L43905-L43918) · [Lean types](../FocusedComparison.lean#L201-L203) · [`source_fixed`](../UV/ZeroBoxDerivedEndpoints.lean#L46) · [`source_two_point`](../UV/ZeroBoxDerivedEndpoints.lean#L70) · [`source_packets`](../UV/ZeroBoxDerivedEndpoints.lean#L58)

### 38. Unexpanded neutral slab covariance

At positive widths with $2|g|<m$, the exact connected transverse covariance is at least $C_T/(1+cq^2)$ for all real $q$ and at most $C_T/(1-cq^2)$ when $cq^2<1$. A single $c$ works for all admitted radii and slab lengths. The inequalities pass to limiting smeared covariances.

[`thm:closing-uv-positive-susceptibility`](../paper/current/UV.tex#L44204-L44216) · [Lean types](../FocusedComparison.lean#L206-L208) · [`neutral_susceptibility`](../UV/ZeroKuboVacUniformForm.lean#L43) · [`physical_form`](../UV/ZeroKuboVacUniformForm.lean#L27) · [`limiting_form`](../UV/ZeroKuboVacUniformForm.lean#L33)

### 39. Stationary neutral limits and magnetic positivity

In the weak-charge range of the preceding theorem, send slab length to infinity before spatial radius. Subsequences give stationary limits with both Maxwell comparisons and magnetic reflection positivity. Outside a common null set at nonzero spatial momentum, every transverse unit polarization has a positive squared-energy measure and the stated unnormalized band estimate. The [additional lower bound](expanded-scope.md#where-the-photon-band-must-carry-weight) rules out a common positive spectral gap and a common positive exponential decay rate throughout $0\le\delta<1$. It does not require a photon atom. This neutral preparation differs from the heat-link determinant in entry 7.

[`cor:closing-uv-pair-bulk`](../paper/current/UV.tex#L44349-L44360) · [Lean types](../FocusedComparison.lean#L211-L213) · [`closing_uv_pair_bulk`](../UV/PhotonLimitPairBulk.lean#L46) · [`pair_bulk_at`](../UV/PhotonLimitPairBulk.lean#L39) · [`magnetic_positive`](../UV/PhotonLimitMagneticHistory.lean#L38)
