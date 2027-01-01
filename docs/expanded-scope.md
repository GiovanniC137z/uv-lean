# Expanded manuscript verification

The expanded upload is [paper/expanded/UV.tex](../paper/expanded/UV.tex). Its title is *Geo-Phase Suppression and Ultraviolet Finiteness in PE-CGG-HOUQFT: The Curvature Action, Raw O-QED, and the Induced Electromagnetic Sector*. The upload identifies this version as DOI `10.5281/zenodo.24407735`. The [archived manuscript](../paper/UV.tex), its [45-result inventory](claims.md), and its preferred citation refer to the earlier edition.

The [expanded inventory](claims-expanded.md) covers 203 labeled environments, including 199 mathematical results, three assumptions, and one definition. Of the mathematical results, 154 have new labels. The 48 retained environments include revisions to both statements and referenced definitions. Each checked result in this edition has a separate scope note. Source provenance is checked against both upload hashes.

The [corrected edition](corrected-named.md) has **199 proved named results**. The [correction guide](corrections.md) pairs each of the two original counterexamples with its proved replacement.

The [current source index](current-source.md) records 197 proved named results and two statements disproved as written. All 199 named results have a verdict. The two counterexamples concern [parallel arrows](#multiplicity-of-arrows-in-the-visit-cycle-proposition) and [measurability in the rough-curvature corollary](../paper/current/UV.tex#L6750). They count separately from proofs. The individual equation and display inventories remain incomplete. The 45 named results from the archived edition overlap this inventory. In the expanded edition the closed scalar normal word, averaged normal-spin vacuum, Maxwell–Dirac graph theorem and both represented-curvature Dirac corollaries have full proofs under their source hypotheses. The bare magnetic gauge-root response also has a full proof, including its logarithmic divergence. The [named ledger](../verification-expanded.json) gives the hypotheses and proof declarations for each verdict.

The [proof guide to the 39 previously open statements](named-review.md) links the source statements to selected Lean declarations. The [companion file](../FocusedComparison.lean) prints the theorem types and checks the declarations.

### Differentiating the full trace deficit

Write $M=T/m$ on the physical plane, $X=M^*M$ and $f(x)=x-\log(1+x)$. For every skew-adjoint Hilbert–Schmidt matrix, the [two-block determinant comparison](../UV/CriticalWilsonLogPairing.lean) and [spectral theorem](../UV/CriticalWilsonLogSpectrum.lean) give

$$
Q(M)=\operatorname{Tr} f(X)
=\|M\|_2^2-2\log|\det_2(1+M)|.
$$

The proof constructs a complete singular basis and sums over it. Zero singular values are allowed. For the [physical Wilson matrix](../UV/CriticalWilsonLogPhysical.lean) the modulus equals the original positive real determinant, so this recovers the [display in the critical-charge proof](../paper/current/UV.tex#L9334).

The right side gives a real differentiable extension near each skew matrix in the ambient Hilbert–Schmidt space. A [product formula with its trace correction](../UV/CriticalWilsonLogProduct.lean) identifies the derivative without differentiating a choice of eigenvectors. For skew variations $B$ the [trace formula](../UV/CriticalWilsonLogIdentity.lean) is

$$
\mathrm dQ[M](B)=2\operatorname{Re}\operatorname{Tr}(G^*B),
\qquad G=MX(1+X)^{-1}.
$$

All diagonal sums are absolutely convergent. With $R=(1+M)^{-1}$, the [second derivative](../UV/CriticalWilsonLogHessian.lean) along $M+tB$ equals $2\|B\|_2^2+2\operatorname{Re}\operatorname{Tr}(RBRB)$ at $t=0$. It lies between zero and $4\|B\|_2^2$ at every skew base point because $\|R\|\le1$. Since $Q$ is nonnegative on the whole line, its quadratic upper bound must also be nonnegative. [Minimizing that quadratic](../UV/CriticalWilsonLogBound.lean) gives

$$
|\mathrm dQ[M](B)|\le 2\sqrt{2}\,\sqrt{Q(M)}\,\|B\|_2,
\qquad \|G\|_2^2\le 2Q(M).
$$

The second inequality follows by [taking the gradient itself as the direction](../UV/CriticalWilsonLogSize.lean). The [charge curve](../UV/CriticalWilsonLogSource.lean) uses the two actual marked kernels. Its second derivative includes the additional term $\mathrm dQ[M](M'')$ and obeys the [printed bound](../paper/current/UV.tex#L9372) before any Maxwell averaging.

### The exponential estimate on the charge interval

The [weak-charge proof](../paper/current/UV.tex#L9558) bounds an entire interval of charges at each depth $r$. Let $F$ include the radial probability density and Maxwell average of the unnormalized action with its determinant, any fixed finite open minor and a charge-independent probe insertion $J$. For the matched radial coefficients with $0<\alpha\le 2$, $K\ge 0$, $\lambda\ge 0$ and $7\alpha-6+4\lambda>0$, [the supremum](../UV/CriticalWilsonExponentialWindow.lean) satisfies

$$
\sup_{|e|\le K r^\lambda}|\partial_e^n F(r,e)|
\le C_n\exp(-c r^{-\gamma}),\qquad
\gamma=\tfrac13\min(3\alpha,7\alpha-6+4\lambda).
$$

Here $0<r\le1$. The [rate calculation](../UV/CriticalWilsonExponentialPowers.lean) gives this exponent directly. The constant $c>0$ works simultaneously for every finite order. The prefactor may depend on the order. Both can be chosen uniformly for $J$ in a bounded subset of $L^2$ of the Maxwell law. This includes the source polynomials and exponentials after translation to the Gaussian density. With $\lambda=0$ this covers each fixed compact interval if $\alpha>6/7$. The quartic chart $\alpha=1$ then has $\gamma=1/3$. At $\alpha=6/7$ the argument uses a shrinking interval. It gives no positive rate at $\lambda=0$ there.

To see why the bound is uniform, take $R=2r^{-\gamma/2}$. The [projection estimate](../UV/CriticalWilsonExponentialSpend.lean) costs at most a constant times $R^4 r^{3\gamma}$ in the reciprocal of the determinant saving. Meanwhile the bad set has probability at most $\exp(-R^2)$. Both exponents therefore grow like $r^{-\gamma}$. The [same measurable set](../UV/CriticalWilsonExponentialRoom.lean) works for all charges in the interval. [Weighted products](../UV/CriticalWilsonExponentialYoung.lean) control its contribution using a fourth moment of the polynomial sample bound and only the second moment of $J$. The [averaged bound](../UV/CriticalWilsonExponentialFinal.lean) applies even with the norm inside the Maxwell integral. It concerns each finite derivative order and supplies no convergence radius for the infinite Taylor series.

### Sharp Maxwell and Fourier estimates

The [charge derivatives](../paper/current/UV.tex#L9342) and the [input gradient](../paper/current/UV.tex#L9409) give different moment problems. All lifted chords see one Maxwell sample. The [Gaussian estimate](../UV/CriticalWilsonMixedNormGauss.lean) treats every real exponent $h\ge1$, including zero variance. [Minkowski's integral inequality](../UV/CriticalWilsonMixedNormMinkowski.lean) carries the moment bounds through the unit chord, all windings and the spin cell. At $h=2$ the final integral uses Tonelli.

Every differentiation in charge inserts the same uncharged chord integral. For $M=T/m$, [strong measurability and differentiation in Hilbert–Schmidt norm](../UV/CriticalWilsonMixedNormFamily.lean) and the [common charge envelope](../UV/CriticalWilsonMixedNormCharge.lean) give

$$
\big\|\|\partial_e^k M\|_2\big\|_{L^h}\le C_{k,h}\sigma^{k-3}r^{-k}
\qquad(k\ge1,\ h\ge2).
$$

The constant is uniform in charge and in $0<r,\sigma\le1$ at fixed cell, mass and Maxwell normalization. Taking the moment of order $kh$ of the line readout suffices. This proves both orders used in the manuscript and all higher finite orders.

For an input derivative, the first Wilson term samples the field on the segment. The second contains the derivative of the field weighted by the segment parameter. Its [normalized readout](../UV/CriticalWilsonMixedNormBends.lean) retains the displacement factor at zero. The [charge factor](../UV/CriticalWilsonMixedNormLift.lean) multiplies the differentiated phase. The Gaussian kernel derivative has a charge-independent term.

Write $K$ for the charge radius and set $S^2=\sigma^{-2}+K^2(r^{-2}+\sigma r^{-3})$. The [common random majorant](../UV/CriticalWilsonMixedNormSobolev.lean) satisfies

$$
\|\nabla_y T\|_2\le Y,\qquad
\|Y\|_{L^h}\le C\sqrt h\,\sigma^{-3}S\quad(h\ge2).
$$

The same $Y$ covers all $|e|\le K$ and all smooth deterministic shifts with a common bound on values and first derivatives. [Compact families](../UV/CriticalWilsonMixedNormCompact.lean) have such a bound when the shifts and their first derivatives depend jointly continuously on the parameters and position. The [fixed-range estimate](../UV/CriticalWilsonMixedNormStationary.lean) absorbs a fixed $K$ into the constant. Setting $K=r^\lambda$ retains the small-charge gain. Applying [Markov at moment order $R^2$](../UV/CriticalWilsonMixedNormException.lean) gives probability at most $\exp(-R^2)$ of exceeding $C'R\sigma^{-3}S$, for $R\ge2$.

The [difference quotients](../UV/CriticalWilsonMixedNormIntegrate.lean) converge in the squared kernel integrals. [Parseval for each physical coordinate](../UV/CriticalWilsonMixedNormParseval.lean) then bounds finite weighted column sums by the actual integrated gradient. The [exact Fourier ball](../UV/CriticalWilsonMixedNormProjection.lean) $P_L$ includes spin and every mode of norm at most $L\ge1$. It has rank at most $C_D L^4$. For $X=M^*M$ the [sum over excluded columns](../UV/CriticalWilsonMixedNormTail.lean) obeys

$$
\operatorname{Tr}((1-P_L)X)\le m^{-2}L^{-2}Y^2 .
$$

The projection appears only in this comparison. The operator, its determinant and its marked derivatives retain the complete mode space.

### Mixed contacts and the relative determinant

In the [strict-case estimate](../paper/current/UV.tex#L9269), a mark differentiates the real connection along a smooth periodic direction $a_i$. A list of marks retains repeated labels and permits all of them on one chord. With $n$ marks write $L_J=\prod_i |e|\sup_x\|a_i(x)\|$. The [line factors](../UV/HeatLinkContactList.lean) arise by differentiating the Wilson exponential. They multiply before periodization. A [quadratic remainder](../UV/HeatLinkContactRemainder.lean) justifies the [derivatives in both norms](../UV/HeatLinkContactVariations.lean). For $0<\sigma\le1$ the [two estimates](../UV/HeatLinkContactBounds.lean) are

$$
\|\partial_J T\|_{\mathrm{op}}\le C_n L_J\sigma^{n-1},
\qquad
\|\partial_J T\|_2\le C_{n,V} L_J\sigma^{n-3}.
$$

The Hilbert–Schmidt norm is the square root of the sum of squared column norms in the full spin basis. The [mass-scaled source](../UV/HeatLinkContactSource.lean) $U=m^{-1}T$ is skew, and the zero chiral trace identifies its regularized determinant with the real weight $\mathcal D_m$.

Here is a direct way to keep that weight on the right of the derivative estimate. Bound $\|U\|_2$ by $J_0/\sigma^3$ and take $r=\sigma^3/(1+J_0)$. In a finite section write $A$ for the unperturbed matrix and $W=(1+A)^{-1}\Delta$ with $\|\Delta\|_2\le r$. Skewness gives $\|W\|_2\le r$. The [cross trace](../UV/HeatLinkContactTrace.lean) has real part at least $-1$ because $r\|A\|_2\le1$. The regularized determinant product formula then bounds the modulus on the [whole complex ball](../UV/HeatLinkContactSections.lean) by $\exp(2)$ times its value in modulus at the center. This relative estimate is uniform in the section.

A first marked source has Hilbert–Schmidt cost of order $\sigma^{-2}$ times its direction factor. Dividing by the ball radius costs a further $\sigma^{-3}$. [Complex derivative bounds](../UV/HeatLinkContactCompose.lean) and the [ordered product rule](../UV/HeatLinkContactProduct.lean) give the power $\sigma^{-5n}$. At fixed width, a bound one order higher gives [uniform quadratic remainders](../UV/HeatLinkContactTaylor.lean) for each preceding derivative. The [limit argument](../UV/HeatLinkContactLimits.lean) identifies the derivatives of the infinite determinant. This proves the [relative mixed estimate](../UV/HeatLinkContactEstimate.lean)

$$
|\partial_J\mathcal D_m(b)|\le C_{n,V,m}\,L_J\,\mathcal D_m(b)\,\sigma^{-5n}.
$$

The argument accommodates arbitrary real charges and smooth periodic backgrounds. No claim of a bound uniform in the derivative order or convergence of a perturbation series is needed.

### Wilson phases at nonzero winding

In the [polygon estimate](../paper/current/UV.tex#L8362-L8381), the steps $z_i$ add to a lattice period $w$, which need not vanish on the cover. Write $\ell=\sum_i\|z_i\|$ and let $J_b(x)$ be the sum of the oriented line integrals at base point $x$. Subtracting $b(x)$ [splits the current](../UV/HeatLinkPolygonCurrent.lean) into a residual and $w\cdot b(x)$. [Parseval on the physical cell](../UV/HeatLinkPolygonParseval.lean) gives the translation estimate with constant one. Each translated point of the polygon lies at distance at most $\ell$ from its start. The residual therefore costs at most $\ell^2\|\nabla b\|_2$.

For a zero-mean direction, [the first nonzero frequency](../UV/HeatLinkPolygonPoincare.lean) gives $\|b\|_2\le R\|\nabla b\|_2$. The constant term vanishes for $w=0$. Otherwise $2\pi R\le\|w\|\le\ell$, so $R\|w\|\le \ell^2/(2\pi)$. Adding the two contributions gives the [uniform bound](../UV/HeatLinkPolygonWinding.lean)

$$
\|J_b\|_2\le \left(1+\frac{1}{2\pi}\right)\ell^2\|\nabla b\|_2 .
$$

The [second derivative](../UV/HeatLinkPolygonPhase.lean) of the product of all the phases for $B+t b$ is the product times $-e^2J_b(x)^2$. Squaring the sum retains marks on distinct sides and marks on the same side. The [integral of its absolute value](../UV/HeatLinkPolygonVariation.lean) is at most $e^2(1+1/(2\pi))^2\,\ell^4\|\nabla b\|_2^2$ at every real charge and background.

### The magnetic inverse on the cover and the torus

The [all-mass argument](../paper/current/UV.tex#L8445-L8500) uses an inverse on the cover before imposing periodicity. Let $T_B$ be the straight Wilson heat hop at width $a>0$ on $L^2(\mathbb R^4;\mathbb C^4)$. The [infinite-volume Schur estimate](../UV/HeatLinkCoverSchur.lean) controls this operator using both its rows and its columns. [Reversing the chord](../UV/HeatLinkCoverWilson.lean) proves skew adjointness. For $v\ge m>0$, write $R=(vI+T_B)^{-1}$. The exact identity

$$
R-v^{-1}I=v^{-2}(-T_B+T_B R T_B)
$$

expresses the last product through a row, the bounded inverse and a column. [Absolute integrability against every square-integrable input](../UV/HeatLinkCoverAction.lean) identifies the resulting kernel $L$. [Norm continuity of the rows](../UV/HeatLinkCoverContinuous.lean) gives a jointly continuous representative, including the diagonal. This matters for taking a winding trace.

For a bounded real $\eta$-Lipschitz exponent $\phi$, the conjugation multiplies the kernel by $e^{\phi(x)-\phi(y)}$. The [explicit rate](../UV/HeatLinkCoverRate.lean) depends only on $a,m$. The [perturbation bound](../UV/HeatLinkCoverPerturb.lean) and [conjugated inverse bound](../UV/HeatLinkCoverConjugate.lean) give a cost of at most $2/v$ for the inverse, uniformly in the cap on $\phi$. Taking $\phi(t)=\eta\min(\|t-y\|,\|x-y\|)$ proves the [four-spin operator estimate](../UV/HeatLinkCoverResolvent.lean)

$$
\|L(x,y)\|_{\mathrm{op}} \le C(a,m)v^{-2}e^{-\eta(a,m)\|x-y\|}.
$$

At fixed base point $x$, the direction $b(\cdot)-b(x)$ subtracts a constant on the cover. [Conjugation by a unit character](../UV/HeatLinkCoverWinding.lean) gives

$$
L_{B+\lambda b}(x,x+w)=
 e^{ie\lambda\,w\cdot b(x)}
 L_{B+\lambda(b-b(x))}(x,x+w).
$$

At $w=0$ the phase is one. The multiple of the identity has zero variation and is never evaluated as a continuous kernel. For period $2\pi R$ with $R\ge1$, the [absolute image bound](../UV/HeatLinkCoverPhysical.lean) allows all windings. Lean [unfolds the convolution](../UV/HeatLinkCoverConvolution.lean), proves the [right-inverse equation](../UV/HeatLinkCoverTorus.lean), and identifies $v^{-1}I$ plus the image sum with the same massive inverse used for the finite-cell source. These checks hold at every real charge. The upper bound for the interacting photon covariance still requires the separate smallness condition on $C(a,m)e^2$ in the susceptibility theorem.

### Flat normal holonomy and the magnetic trace

The [relative heat-trace proposition](../paper/current/UV.tex#L6960-L6973) is verified for the periodic scalar Friedrichs realization. An integer shift just relabels the angular modes. For a fixed noninteger shift $a$, write $D_t(a)=T_t(0)-T_t(a)$. Lean proves

$$
\lim_{t\downarrow 0} t^{3/8}D_t(a)
=\frac{\Gamma(5/8)}{8\pi^{5/4}}
  \sum_{w=1}^{\infty}\frac{1-\cos(2\pi wa)}{w^{5/4}}>0.
$$

The [improper integral proof](../UV/ZeroCollarImproper.lean) gives the sign of the divergence. For every $T>0$, the integral of $D_t(a)/t$ from $\varepsilon$ to $T$ tends to $+\infty$ as $\varepsilon\downarrow0$. This is a scalar determinant response to a flat normal connection. Applying it to a physical photon would require the source to vary that holonomy and would require accounting for the other terms of the coupled action.

The proof works directly with the spectrum. For $x=(j-a)^2$, the [radial channels](../UV/ZeroCollarPeriodic.lean) use the neutral and charged Green inverses of the Dirichlet operator with potential $2/r^2+x/r^8$. Each channel has a complete eigenbasis. The trace is independent of that choice, and the sum over all signed angular modes converges absolutely for each positive duration.

The main difficulty is taking a limit after summing over infinitely many modes. Write $t=s^8$ and let $K_t(x)$ be the radial trace. The [bracketing estimate](../UV/ZeroCollarScale.lean) gives, for $0<s\leq1$ and every $x\geq0$,

$$
s^3\left|K_t(x)-\frac{1}{\sqrt{4\pi t}}\int_0^1 e^{-tx/r^8}\,dr\right|\leq 9s.
$$

Summing this bound over all integers would give an infinite upper bound. Instead, [convexity in the squared shift](../UV/ZeroCollarConvex.lean) controls successive differences. After reducing $a$ modulo one, the [paired tail estimate](../UV/ZeroCollarAngular.lean) bounds the remainder of each scaled relative trace after $N$ pairs by $540/\sqrt N$, uniformly in $s$. The finite part can now be compared before sending $N$ to infinity. [Rescaling the radial variable](../UV/ZeroCollarRescale.lean) and using the winding integral gives the coefficient in [quartic_holonomy](../UV/ZeroCollarHolonomy.lean). No Brownian bridge identity is a premise of this proof.

For the absolute trace, combining the spectral error with a Gaussian bound allows the full angular sum. The [multiplicity theorem](../UV/ZeroCollarMultiplicity.lean) proves $tT_t(0)\to\tfrac{1}{2}\int_0^1 r^4\,dr=1/10$. The [canonical mode calculation](../UV/ZeroFieldCanonical.lean) identifies that sum with the heat trace in the complex mode space. For every constant $\kappa>0$ and fixed magnetic parameter $b$, the [field calculation](../UV/ZeroFieldProduct.lean) gives the limit $b^2/[60(4\pi)^2]$ for the heat loss multiplied by $t$. It also proves a convergent expansion near $b=0$ with all terms of degree four and above individually integrable against $dt/t$ at zero.

For variable $\kappa(r)$, the [spectral moment expansion](../UV/ZeroFieldExpansion.lean) identifies the quadratic norm limit for any Banach-valued sequence with $\lVert A_n\rVert\le C K^n$ and $0<K<M$. Applying this result requires constructing the normal coefficients for the specified evolution, proving the bound and controlling their full trace. The [horizontal magnetic proposition](../paper/current/UV.tex#L7077-L7094) stays partial.

### Thermodynamic limit of completed Euclidean coefficients

The [box-limit corollary](../paper/current/UV.tex#L43905-L43918) treats a fixed positive mass and width, the same Schwartz hopping and the same harmonic multiplier in every box. The spatial photon zero mode is absent. The three [limits for the source coefficients](../UV/ZeroBoxDerivedEndpoints.lean) cover moving nonexceptional transfers, the elementary charged two-point function at every real external momentum, and joint Schwartz packets. The order in the electric charge is arbitrary and finite.

**From the action to the closed derivative.** Give the two ends of each photon separate [labels](../UV/ZeroBoxDerivedIncidence.lean), including the ends of a self-edge. To extract this mixed derivative, keep the product of the source coordinates on each subset of labels. [Differentiation at zero](../UV/ZeroBoxDerivedMonomials.lean) selects the specified subset with coefficient one. Subsets carrying the same momentum contribute to the same entry of the [Fourier pencil](../UV/ZeroBoxDerivedPencil.lean). This preserves multiplicity when two transfers agree. After extraction of the external factors, a low temporal mark contributes $-I$ to the inverse pencil. Each ordinary spatial hopping contact carries the interpolation parameter. The distinguished final hop is differentiated with respect to that parameter and carries no such factor. It may have no photon mark.

Write $Q(B)=\sum_{i\in B}q_i$ in the chosen Euclidean sector plane. If $A$ labels a contact and $B$ labels the remaining factors to its right, the [carrier shift](../UV/ZeroBoxDerivedTravel.lean) is $Q(A)+Q(B)$. The spatial hopping symbol sees the spatial part of $Q(B)+\sum_{i\in A}s_iq_i$, where each $s_i$ is a chord fraction. These identities follow from the operator multiplication. At conserved total transfer the output row equals the input column. [Stabilization](../UV/ZeroBoxDerivedTrace.lean) identifies the traced density with the based derivative of the logarithm of the determinant divided by its onsite determinant. The [required finite restriction](../UV/ZeroBoxDerivedRestriction.lean) can be taken entirely on the reciprocal grid.

**Why the order of the operations matters.** Fix all the fractions and distinguish one photon. Differentiating the inverses, differentiating each eligible Wilson contact and translating every preceding carrier give [all the insertion positions](../UV/ZeroBoxDerivedInsertion.lean). Symmetry of mixed derivatives allows any incident label to be distinguished. It never interchanges matrices in the word. Thus both [affine routing](../UV/ZeroBoxDerivedLinear.lean) and [assembly](../UV/ZeroBoxDerivedAssembly.lean) follow before applying the soft cancellation.

Integrating over one [product of uniform fractions](../UV/ZeroBoxDerivedAverage.lean) gives the ordered product of Wilson multipliers. Each spatial contact uses its own lifted displacement with transport attached before summation. The [joint sum over the lifts](../UV/ZeroBoxDerivedImages.lean) is absolutely convergent at each sampled charged momentum. The [joint integral bounds](../UV/ZeroBoxDerivedMeasure.lean) justify interchanging the fraction and charged integrations for the continuum and the sampled word. In the [normalized formula](../UV/ZeroBoxDerivedNormalization.lean), spatial integration $(2\pi)^{-3}\int d^3 k$ becomes $(2\pi R)^{-3}\sum_k$. The geometric-time momentum remains continuous.

Finally the [image estimate](../UV/ZeroBoxWinding.lean) gives a uniform $C_N R^{-N}$ correction for each chosen power. The [graph limit](../UV/ZeroBoxThermodynamic.lean) controls the remaining soft photon regions and tails. The new source theorems take the marked graph data and the stated external tests as inputs. No integrated Ward bound or convergence of a closed component is assumed. This is a result about Euclidean coefficients. Construction of a limiting interacting state and continuation to a physical mass shell are separate questions.

#### External polarizations in the box limit

The [corollary](../paper/current/UV.tex#L43905-L43918) requires only local continuity near a fixed nonzero spatial momentum. Given a prescribed real transverse unit vector $b$ at $\mathbf p_0$, put

$$
v_b(\mathbf p)=b-\frac{\langle\mathbf p,b\rangle}{\|\mathbf p\|^2}\mathbf p,
\qquad
e_b(\mathbf p)=\frac{v_b(\mathbf p)}{\|v_b(\mathbf p)\|}.
$$

The displayed formula is used where both denominators are nonzero. There $e_b$ is transverse and unit. At $\mathbf p_0$ it equals $b$. Lean constructs a [local choice](../UV/ZeroBoxUniformAxes.lean#L89) through every prescribed polarization and proves the [moving limit](../UV/ZeroBoxUniformResult.lean#L42) for any such local choice. The direction is an independent parameter of the coefficient, evaluated at the actual external momentum. This avoids imposing a global continuous polarization on the spatial two-sphere.

For box parameter $R$ the spatial mesh is $d=1/R$. Only independent coordinates are rounded. In the four-component Euclidean chart, $\|\operatorname{sample}_d Q-Q\|\le 4d$ and the [geometric-time component](../UV/ZeroBoxUniformMesh.lean#L32) is exact. The return transfer is the negative sum of the rounded inputs. The [internal routing](../UV/ZeroBoxUniformRoute.lean#L55) preserves the spatial grid and balance in all four coordinates. On a compact family of nonexceptional data, [all marked cuts](../UV/ZeroBoxUniformCuts.lean#L36) stay away from zero once $R$ is sufficiently large. The [completed coefficient](../UV/ZeroBoxUniformMarked.lean#L30) converges uniformly on that family. This follows by allowing both the parameter and the box to move in the convergence theorem. The rounded functions themselves can be discontinuous.

For a joint Schwartz packet, the grid can meet a singular axis even though that axis has zero continuum measure. The [weighted packet estimate](../UV/ZeroBoxTested.lean) allows a measurable multiplier bounded by one and continuous almost everywhere in the continuum variables. The [polarized version](../UV/ZeroBoxUniformPacket.lean#L35) permits a product of components of transverse unit vectors at surjective linear spatial readings, including repeated readings. Each exceptional set lies in a proper linear subspace. The proof keeps the chosen values at every grid point and applies the integrable bound before taking the limit. If two measurable choices agree off the singular axes, the [difference of their grid integrals](../UV/ZeroBoxUniformIndependence.lean#L35) tends to zero. This does not identify choices differing on a set of positive measure or remove a physical zero-mode condition.

### Covariant scattering on the full channel space

The [invariant mass proposition](../paper/current/UV.tex#L25737-L25809) puts
the interaction in the rest mass before defining boosts. Its Hilbert space
contains all spinless rest channels. In the code, channel index $j$ has
$j+2$ constituents and $j+1$ independent relative momenta. The
[prepared vector](../UV/ZeroShellWave.lean) has norm one with the ordinary
Lebesgue measures, even if some of the $c_n$ vanish. The argument works
for scalar Jacobi combinations and any rotation-invariant unit packet.

Let $D=D_0+\lambda|\chi\rangle\langle\chi|$ with $\lambda\ge0$. The
[graph construction](../UV/ZeroMassGraph.lean) treats $D_0$ and $D$ as
unbounded operators. Surjectivity of $D+t$ for $t\ge0$ and the gap
$4m^2$ give bounded injective inverses with dense range and the adjoint
identity on the exact domain. On the inverse spectrum the frequency
at a nonzero point $z$ is $\mu=|z|^{-1/2}$. Multiplying the translation
phase by $z$ first makes a continuous function at zero. Its isometric
action on the range of the inverse [extends by density](../UV/ZeroMassCharacter.lean).

For a future unit velocity $v$ write $J_v$ for the involution exchanging
rest and $v$. On a rest vector the induced rotation $W(A,v)$ is the
spatial part of $J_{Av} A J_v$. Writing $S(R)$ for pullback by $R$ on
every Jacobi momentum, the [induced action](../UV/ZeroShellAction.lean) is

$$
 (U(a,A)f)(v)=e^{i(a\cdot v)\sqrt D}
 S\!\left(W(A^{-1},v)\right) f(A^{-1}v).
$$

The dot is the Lorentz form [pulled back from the sector plane](../UV/ZeroShellMotion.lean).
The Hilbert measure on the unit sheet is the pushforward of four-volume
on a fixed future radial band. Its overall normalization is immaterial.
[Frame composition](../UV/ZeroShellRotation.lean), rotational invariance
of the interacting inverse and the translation law imply the group
law and two-sided inverses. [Strong continuity](../UV/ZeroShellStrong.lean)
holds in joint parameter charts, also for varying packets.
For each spectral point the physical four-momentum is $k=\mu v$, so
$k^2=\mu^2\ge4m^2$ and $k^0=\sqrt{|\mathbf k|^2+\mu^2}$.
The [joint spectrum test](../UV/ZeroShellSupport.lean) shows that every
integrable test whose Fourier transform vanishes on this future region
annihilates every translation matrix coefficient.
[The synthesis theorem](../UV/ZeroShellInduce.lean) instantiates these
facts for the actual interacting channel graph.

For $\zeta<4m^2$, the [full inverse](../UV/ZeroShellBelow.lean) is the
free inverse minus its rank-one correction with denominator
$1+\lambda B(\zeta)$. The $N$ independent internal factors integrate
to $B(\zeta)^N$ with absolute bound $(4m^2-\zeta)^{-N}$. Off the real
axis the corresponding bound uses $|\operatorname{Im}\zeta|^{-N}$.
The [boundary calculation](../UV/ZeroShellAbsorption.lean) is separate.
In the distinguishable two-body channel with $w=|c_2|^2$ the
[density in squared mass](../UV/ZeroShellDensity.lean) is
$w\,3\,\mathrm{vol}(B_1)\,r\,\widehat f(r)^2/8$ for
$r=\sqrt{s/4-m^2}$ and is zero below threshold. At every $s>4m^2$
the real part has its symmetric principal value and the imaginary
part is $\pi$ times that density. For positive weight and coupling the
imaginary part of $\lambda/(1+\lambda B)$ is strictly negative.
The scalar mass resolvent does not change the charged vectorial pole
prescription.

Finally take $q=|\mathbf q|^2$ and $E_3=\sqrt{m_3^2+q}$.
[Subtracting the roots on their common mass domain](../UV/ZeroMassSubtract.lean)
cancels the large terms before integrating. The resulting operator
$K_q=\sqrt{D+q}-\sqrt{D_0+q}$ extends to a positive bounded operator.
For any finite orthonormal family $(u_i)$, the
[trace estimate](../UV/ZeroMassBessel.lean) and the
[recoil estimate](../UV/ZeroMassBudget.lean) give

$$
 \sum_i \langle u_i,K_q u_i\rangle
 \le \frac{\lambda}{2\sqrt{4m^2+q}},\qquad
 2 E_3\sum_i\langle u_i,K_q u_i\rangle
 \le \lambda\left(1+\frac{m_3}{2m}\right).
$$

[Squaring the cluster generator](../UV/ZeroMassCluster.lean) gives the
extra term $2E_3 K_q$ exactly. This is one separated partition. Combining
several interacting partitions, identifying a local Gauss generator and
constructing a crossed charged vacuum remain separate physical questions.

### A common soft coefficient for the continuum and the torus

The [two-point proposition](../paper/current/UV.tex#L8231-L8250) asks for
an order-by-order statement. The charge weights, graph signs and symmetry
factors enter linearly. Lean treats an arbitrary finite weighted family.
Each [proper routing](../UV/ZeroRotationOrder.lean) specifies the charged
loops, all incidence slots, the independent photon chords, the remaining
tree momenta and the conservation equations. A nonzero scalar integer
coefficient of a chord on each tree line [ensures properness](../UV/ZeroRotationRoute.lean).
Scalar linear combinations commute with simultaneous rotations.

Put $d=R^{-1}$. Both the charged sums and the independent photon sums use
$d^4/(2\pi)^4$. The omitted Maxwell zero mode contributes zero to every sewn
term. On the other modes the gap is at least $d$. For a charged trace $F$
the [quadrature argument](../UV/ZeroGridQuadrature.lean) proves, at each
fixed integer $N\geq 0$,

$$
\left|d^4\sum_{k\in\mathbb Z^4}F(dk)-\int_{\mathbb R^4}F(z)\,d^4z\right|
\le C_N d^N.
$$

The constants are uniform in the photon transfers and the unit incidence
vectors. The mean of the translated sum over a period cell equals the
integral. Iterating the cell error reduces it to finite differences of
massive inverses and marked links. The bounds keep the complete trace,
including several marks on a common link. With $I$ internal photons take
$N=2I+3$. The bare denominators and the external division together cost
at most $d^{-2I-2}$. The [remaining error](../UV/ZeroTorusLoss.lean) is
bounded by $C d$ times an integrable envelope with uniformly bounded chord sums.
These polynomial rates suffice here. The exponential Poisson estimate
in the manuscript would be stronger.

There are still two limits to identify. In the continuum, the two external
slots vanish separately at zero by the integrated Ward bounds. Mixed
differences through order three yield [a unique divided limit](../UV/ZeroSlotSigns.lean)
along each ray. The chord estimates then [control moving offsets](../UV/ZeroContinuumLimit.lean).
The full contraction sums over an orthonormal frame at each internal end.
On the reference axis, sign flips kill the off-diagonal transverse entries
and coordinate swaps give equality of the three diagonal entries.
[Rotation of the charged traces and the chords](../UV/ZeroRotationIntegral.lean)
transports this coefficient to every unit direction.

The [joint theorem](../UV/ZeroRotationJoint.lean) uses the physical transfer
on the tree lines in **both** expressions. For $p_R\ne0$, $p_R\to0$ and
$p_R/|p_R|\to v$, the continuum expression and the torus expression on its
reciprocal grid converge after division by $|p_R|^2$ to the same
$c_j(I-vv^{\mathsf T})$ on the transverse space. The
[first-mode specialization](../UV/ZeroRotationCoordinate.lean) includes
each coordinate axis. That coefficientwise argument leaves summability in the electric charge open.
The next result compares the exact weights directly.

### The fourth-order heat-link estimate

The [operator estimate](../UV/HeatBulkUniformOperator.lean) concerns the heat-link source at $a,m>0$ and period $2\pi R$, $R\ge1$. Write $Q_R$ for the zero-mean transverse Maxwell operator. In coordinates of unit free variance the [exact covariance](../UV/HeatBulkCoefficient.lean) is $Q_R^{1/2}G_RQ_R^{1/2}$. For $\delta=C(a,m)e^2\le1/8$, Lean proves the [display at line 17985](../paper/current/UV.tex#L17981-L17986),

$$
\left\|Q_R^{1/2}G_RQ_R^{1/2}-I-e^2 Q_R^{-1/2}B_RQ_R^{-1/2}\right\|
\le K(a,m)e^4 .
$$

The norm is taken on the full real space of square-summable Fourier coordinates. Both constants are fixed before choosing $R$ or the probe. The [anisotropic comparison](../UV/HeatBulkForms.lean) on the original unsampled field keeps $e^{-2a|p|}$ inside each of the two denominators $1\pm\delta e^{-2a|p|}$. The [lower bound](../UV/HeatBulkLower.lean) holds at every real charge. The upper bound needs $\delta<1$.

**Why the error is fourth order.** The [Gaussian midpoint argument](../UV/HeatBulkCorrection.lean) controls the connected response by an averaged central difference of the log determinant, up to a term quadratic in $\delta$. [Charge reversal](../UV/HeatBulkReversal.lean) follows from the signed permutation of the four spin indices under conjugation. To compare with zero background, one can therefore take a second difference in the background as well as one in the test.

* [Line moments](../UV/HeatBulkLineMoment.lean) follow from the earlier all-mass bound and [four-dimensional mode counting](../UV/HeatBulkMass.lean). The tilted law need not factor over modes.
* At every root, [all winding images](../UV/HeatBulkWinding.lean) use the same gauge. Two marked insertions and the contact term are bounded together with the [variations of the radial inverses](../UV/HeatBulkGap.lean). The widened kernel is used only for bounds. [One common translation](../UV/HeatBulkChoose.lean) per quadrature suffices to [pass to the true determinant](../UV/HeatBulkExact.lean).
* The [finite-direction estimate](../UV/HeatBulkUniform.lean) survives removal of the projection. Comparing the scaled covariances at two weak charges cancels the deterministic Hessian. Polarization gives [convergence in operator norm](../UV/HeatBulkNormLimit.lean). The limit is the [unique symmetric extension](../UV/HeatBulkIdentity.lean) from all finite directions of the ordinary log determinant's [unit-charge Hessian](../UV/HeatBulkHessian.lean).

### The determinant score and the sharper remainder

The [ordinary logarithm](../UV/HeatLinkVariationSmooth.lean) is smooth on real lines through every background. Here $W_e$ includes the harmonic readout. Write $S_u=D_u W_e$ for its first derivative and $H_u=D_u^2W_e$ for its second derivative in unit free-variance coordinates. For $h$ transverse, the [physical direction](../UV/HeatLinkScoreDirection.lean) uses $u_k=|p_k|h_k$ in the active real slots. The determinant sees $e^{-a|p_k|}h_k$. For a boundary probe $f$ the [inverse Maxwell insertion](../UV/HeatLinkScoreCovariance.lean) instead gives $e^{-a|p_k|}|p_k|^{-2}f_k$. Only the determinant is sampled.

Let $X_u$ be the linear Maxwell reading in direction $u$. Under the normalized tilted measure, $X_u$ and $S_u$ are centered. The score of the **negative log density** is $X_u-S_u$. The [two integrations by parts](../UV/HeatLinkScoreResponse.lean) give

$$
\mathbb E[X_u(X_u-S_u)]=\|u\|^2,\qquad
\mathbb E[(X_u-S_u)^2]=\|u\|^2-\mathbb E H_u
 \le (1+\delta)\|u\|^2 .
$$

These hold for every real charge. The proof [translates the projected Gaussian](../UV/HeatLinkScoreTranslate.lean) and differentiates its integrals. [Uniform derivative estimates](../UV/HeatLinkScoreJets.lean) control shifts of the same determinant. [Convergence with changing weights and probes](../UV/HeatLinkScoreTransfer.lean) gives the identities without a Fourier cutoff.

The [mixed covariance theorem](../UV/HeatLinkScorePair.lean) proves, for every pair of real directions,

$$
\mathbb E[X_u X_v]=\langle u,v\rangle+
\mathbb E\left[\frac{H_{u+v}-H_u-H_v}{2}\right]+\mathbb E[S_u S_v].
$$

This is the [source identity](../paper/current/UV.tex#L17909-L17931) in free coordinates. Lean checks [linearity of the projected score](../UV/HeatLinkScoreProjectedLinear.lean) and [passes it to the normalized law](../UV/HeatLinkScoreHilbert.lean). For $\delta=C(a,m)e^2<1$ the [score covariance operator](../UV/HeatLinkScoreRepresentation.lean) is positive semidefinite with norm at most $\delta^2/(1-\delta)$. The proof [tiles a parallelogram](../UV/HeatLinkScoreRectangle.lean) and [optimizes the ratio](../UV/HeatLinkScoreSharp.lean) in a finite Gaussian comparison. It does not assume a bound on the score variance.

For $\delta\le1/8$ the [mean Hessian estimate](../UV/HeatLinkVariationExpected.lean) costs at most $L(a,m)e^4$ in operator norm after subtracting the quadratic term. The [coefficient identification](../UV/HeatLinkScoreOperator.lean) holds on all square-summable directions. Together the [two separate errors](../UV/HeatLinkScoreDecomposition.lean) give

$$
\left\|Q_R^{1/2}G_RQ_R^{1/2}-I-e^2Q_R^{-1/2}B_RQ_R^{-1/2}\right\|
\le L(a,m)e^4+\frac{\delta^2}{1-\delta}
\le\left(L(a,m)+\tfrac87 C(a,m)^2\right)e^4.
$$

The [comparison of constants](../UV/HeatLinkScoreFourth.lean) keeps the same $L$ and $C$ as the finite-difference proof. Its score contribution to the uniform constant was $24C^2$. This improvement concerns a bound on the error. Determining the sign at soft momentum still requires the one-loop coefficient and control of the large-volume limit.

### Stationary limits of the heat-link law

The [soft-limit theorem](../UV/HeatBulkSoftLimit.lean) fixes $a,m>0$ and obtains a radius $r$, a strength $c$ and a charge window $\varepsilon$, all positive. For each real $|e|<\varepsilon$ and each sequence of radii tending to infinity, the exact normalized laws have a subsequence converging as random tempered distributions. Every limit is stationary and centered. Almost surely it annihilates every gradient simultaneously. No uniqueness of the limit is required.

For a real four-component Schwartz test $F$, write $\widehat F(p)=\int e^{-i\langle p,x\rangle} F(x)\,dx$ and $\delta=C(a,m)e^2$. The [exponential estimate](../UV/HeatBulkMomentBound.lean) bounds the moment generating function of the real reading at source $s$ by $\exp(s^2 V_R/2)$, where

$$
V_R=\frac{1}{(1-\delta)(2\pi R)^4}
\sum_{p\in R^{-1}\mathbb Z^4\setminus\{0\}}
\frac{\|\widehat F(p)\|^2}{\|p\|^2}.
$$

The [lattice bound](../UV/HeatBulkFreeSum.lean) and [Schwartz estimate](../UV/HeatBulkGaugeProxy.lean) control $V_R$ uniformly for $R\ge1$. The extraction proof uses an auxiliary smoothing multiplier. It [cancels exactly](../UV/HeatBulkFourierCancel.lean) in the periodized test. The [weak convergence](../UV/HeatBulkConverges.lean) is against every bounded continuous observation on the weak dual. A [further subsequence](../UV/HeatBulkLimitLaw.lean) identifies arbitrary convergent laws with a realization of this construction. Equality of two-dimensional marginals transfers [integrability and covariance](../UV/HeatBulkAgreeMoments.lean), including to realizations on other probability spaces.

The [density representation](../UV/HeatBulkSpectral.lean) pairs the cosine and sine amplitudes against the same even real covariance matrix $G(p)$ with measure $d^4p/(2\pi)^4$. Almost everywhere away from the origin, $G(p)p=0$. On $p^\perp$ the bounds are, almost everywhere,

$$
\frac{I}{\|p\|^2(1+\delta e^{-2a\|p\|})}
\preceq G(p)\preceq
\frac{I}{\|p\|^2(1-\delta e^{-2a\|p\|})},
\qquad
G(p)\preceq\frac{1-ce^2}{\|p\|^2} I
\quad(0<\|p\|<r).
$$

Here the last bound is strict relative to free Maxwell on nonzero transverse vectors when $e\ne0$. Its sign comes from the [one-loop Hessian](../UV/HeatBulkWirePhase.lean), [moving nonzero lattice momenta](../UV/HeatBulkGainLimit.lean) and the uniform fourth-order bound. The rotational reduction concerns the continuum Hessian. Translation and inversion of the exact law suffice for the [diagonal expansion](../UV/HeatBulkGramPair.lean). One common sequence of [positive tail averages](../UV/HeatBulkSelectDensity.lean) controls all sixteen entries on one conull set. The [mixed-test identity](../UV/HeatBulkAverageDensity.lean) shows these averages represent the covariance of the specified limit. No rotational invariance of that state is assumed.

### The magnetic obstruction

The [joint theorem](../UV/HeatBulkMagneticTheorem.lean) covers the [bulk photon statement](../paper/current/UV.tex#L17861-L17877). In the exact transverse heat-link determinant law, a two-sided comparison with the free Maxwell covariance and a low-momentum deficit can coexist with failure of a positive transfer representation. This conclusion concerns that particular construction at fixed $a,m>0$ and sufficiently small **nonzero** real charge. It does not extend to every interacting model in the manuscript.

**One magnetic observable across limits.** Fix the charge after choosing the preceding constants. Put $b=r^2/4$ and $\eta=ce^2 b/2$. The [window construction](../UV/HeatBulkMagneticAnnulus.lean) chooses one real even smooth bump $g$ in $b<|\mathbf k|^2<b+\eta$. For the unit spatial axes $\hat e_1,\hat e_2$, the [curl test](../UV/HeatBulkMagneticCurl.lean) has real sine amplitude $v(\mathbf k)=g(\mathbf k)(k_2\hat e_1-k_1\hat e_2)$. Its [physical-space probe](../UV/HeatBulkMagneticMeasured.lean) is the curl of a third-axis potential, with a [separate time factor](../UV/HeatBulkMagneticPulse.lean). It is transverse for every carrier frequency $q$. Its spatial weight $w=\|v\|^2/(2\pi)^3$ has integral one. This fixes $B=\int |\mathbf k|^2 w(\mathbf k)\,d^3\mathbf k\in[b,b+\eta]$.

**From the random field to the scalar reading.** For a real even smooth compactly supported frequency window $u$, [the measured second moment](../UV/HeatBulkMagneticSmeared.lean) equals

$$
\int_{\mathbb R}\frac{u(q)^2}{2\pi}G_f(q^2)\,dq,\qquad
G_f(x)=\int_{\mathbb R^3}
\frac{v(\mathbf k)^\top G(\sqrt{x},\mathbf k)v(\mathbf k)}{(2\pi)^3}\,d^3\mathbf k.
$$

[Simultaneous bounds](../UV/HeatBulkMagneticInterval.lean) hold for almost every $x>0$. In particular, the [tail estimate](../UV/HeatBulkMagneticTail.lean) and [soft estimate](../UV/HeatBulkMagneticUpper.lean) give

$$
\left|x^2 G_f(x)-x+B\right|\le
\frac{(b+\eta)^2}{x}+2\delta x e^{-a\sqrt{x}},
\qquad
G_f(x)\le\frac{1-ce^2}{x+b}<\frac1{x+B}\quad(0<x<b).
$$

**Why positivity fails.** Suppose a positive measure $\rho$ on $s\ge0$ produced the readings through the unsubtracted transform $H(x)=\int (x+s)^{-1}\,d\rho(s)$. The [extended-integral proof](../UV/HeatBulkMagneticRaw.lean) starts with no assumption of finite mass or moments. A single finite nonzero-window test yields integrability at some positive frequency. [Local continuity](../UV/HeatBulkMagneticPositive.lean) and [localization](../UV/HeatBulkMagneticBarrier.lean) force the same continuous envelopes on $H$ at every positive frequency. The [two tail coefficients](../UV/HeatBulkMagneticCoefficients.lean) then give

$$
xH(x)\longrightarrow 1,\qquad
x(1-xH(x))\longrightarrow B .
$$

[Monotone convergence](../UV/HeatBulkMagneticSumRules.lean), applied first to $x/(x+s)$ and then to $sx/(x+s)$, gives $\rho([0,\infty))=1$ and $\int s\,d\rho=B$. The [tangent inequality](../UV/HeatBulkMagneticJensen.lean) forces $H(x)\ge1/(x+B)$, contradicting the soft estimate already at $x=b/2$ for this continuous candidate. No prescribed value of the original measurable covariance on an exceptional slice is used.

The proof excludes both [almost-everywhere equality and equality on all such time windows](../UV/HeatBulkMagneticObstruction.lean). A [positive transfer measure](../UV/HeatBulkMagneticTransfer.lean) with parameter $E\ge0$ would give $\rho$ by pushing $2E\,d\mu(E)$ through $E\mapsto E^2$. The tests vanish in a neighborhood of zero frequency, so an additional static term cannot change the contradiction. The argument requires neither uniqueness nor rotational invariance of the limiting law.

#### A smooth negative reflection test

There is a further [time-domain consequence](../UV/HeatBulkMagneticConsequence.lean) for the same family. The Fourier obstruction can be detected using a smooth magnetic measurement supported strictly in positive carrier time. This is a consequence of the preceding theorem and adds no new entry to the named count.

For each limit set $C(t)=\int_{\mathbb R} G_f(q^2)\cos(qt)\,dq/(2\pi)$. The [rational estimates](../UV/HeatBulkMagneticRational.lean) bound $G_f(q^2)$ almost everywhere between $1/[2(q^2+b+\eta)]$ and $2/(q^2+b)$. Hence [the lag covariance](../UV/HeatBulkMagneticLag.lean) is bounded, continuous and even with $C(0)>0$. Its pairings against inverse transforms of squared time windows recover the actual second moments.

Suppose that every matrix with entries $C(t_i+t_j)$ for $t_i\ge0$ were positive semidefinite. The [positive time-kernel theorem](../UV/PhotonLimitLaplace.lean) would give a finite positive mixture of $\exp(-E|t|)$ with $E\ge0$. Lean [transforms one rate](../UV/HeatBulkMagneticOneRate.lean), including the static case, then [integrates the mixture](../UV/HeatBulkMagneticLaplace.lean). The result is the forbidden transfer law. Thus there are finitely many **strictly positive** times and real coefficients such that

$$
\sum_{i,j} w_i w_j C(t_i+t_j)<0 .
$$

[Continuity](../UV/HeatBulkMagneticHankel.lean) permits a common positive translation if the initial witness includes zero. Replace each point time by a smooth, even, unit-integral [bump](../UV/HeatBulkMagneticApproximate.lean) centered at $t_i$, with common support radius $1/(n+1)$. The cosine transform of the unshifted bump is bounded by one and converges pointwise to one. Reflection in the chosen carrier coordinate [fixes the spatial unit axes](../UV/HeatBulkMagneticMirror.lean). As a result the exact [reflected covariance](../UV/HeatBulkMagneticReflected.lean) contains the phase $\cos(q(t_i+t_j))$. The [integrable majorant](../UV/HeatBulkMagneticLagReading.lean) passes the negative sum to a sufficiently narrow but finite collection of bumps.

The weighted sum is one [real Schwartz test](../UV/HeatBulkMagneticNegative.lean). Its third-axis potential $F$ is a product of the time profile and the original spatial profile. Write $J=\operatorname{curl}(F\hat e_3)$, with zero carrier component, and $\theta J$ for its time reflection. Both $F$ and $J$ vanish for $t<d$ for some $d>0$. For the actual limiting random field $Y$,

$$
\mathbb E[\,Y(\theta J)\,Y(J)\,]<0 .
$$

The spatial mode can be fixed before the limiting law is chosen. The proof gives existence of the time profile for each limit and supplies no universal numerical times or coefficients. This failure of magnetic reflection positivity concerns the specified heat-link determinant at nonzero weak charge. The positive-transfer results for other constructions have their own assumptions.

### Massless susceptibility at real charge

For the [two susceptibility theorems](../paper/current/UV.tex#L8338-L8445)
the observable is the **unsampled** real transverse boundary field of zero mean
on the torus of side $2\pi R$. Only the connection in the determinant receives
the harmonic factor $e^{-a|p|}$. For a square-summable real transverse Fourier
probe $f$ put

$$
M_R(f)=\sum_{k\ne0}\frac{\|f_k\|^2}{|k/R|^2}, \qquad
V_R(f)=\operatorname{Var}_{e,R}\langle f,A^T\rangle .
$$

The [joint conclusion](../UV/ZeroKuboSusceptibility.lean) fixes one
$C(a,m)>0$ for $a,m>0$ **before** choosing $R\ge1$, the real charge $e$ or $f$.
Writing $\delta=C(a,m)e^2$, it gives

$$
V_R(f)\ge\frac{M_R(f)}{1+\delta}
\quad\text{for all real }e,\qquad
V_R(f)\le\frac{M_R(f)}{1-\delta}\quad\text{if }\delta<1.
$$

For a unit transverse polarization at the first mode the numerator is exactly
$R^2$. The proof also [evaluates the spin-kernel integral](../UV/ZeroKuboSpinMass.lean)
in operator norm, $A_0=3\sqrt\pi/(4a)$. The assertion for $m>A_0$
then follows by specialization.

**Controlling the unexpanded determinant.** The alternate proof works with
[finite matrices of weighted samples](../UV/ZeroKuboStepDet.lean). Their
determinants converge to the [same charged determinant](../UV/ZeroKuboBackground.lean)
used for the positive heat-link measure. The chiral diagonal vanishes.
[Convergence of the logarithms](../UV/ZeroKuboRecover.lean) holds even when
the common shift of the sample sites changes with the partition.

For a skew matrix $A$ the derivative of $\log|\det(I+tA)|$ is
$\operatorname{Re}\operatorname{tr}((I+tA)^{-1}A)$. Exponential weights
and the [inverse estimate](../UV/ZeroKuboLocalized.lean) control the rows
and columns uniformly for $0\le t\le1$. At each trace root $x_i$ a periodic
primitive with components $R\sin((x_j-x_{i,j})/R)$ removes the constant
part of a perturbation there by a diagonal change of phase. Its
[residual on the lifted link](../UV/ZeroKuboLink.lean) includes the mismatch
between a displacement and its periodic primitive. [Averaging the square](../UV/ZeroKuboMarkCost.lean)
over a common shift uses translation and zero-mean bounds. Periodized
Gaussian estimates retain every winding. The shift average controls the
full trace without a growing volume factor. A [choice of shift](../UV/ZeroKuboAnchored.lean)
on each mesh suffices because the determinant limit is independent of it.

The resulting [centered second difference](../UV/ZeroKuboLogBound.lean) of
the log determinant is bounded in absolute value by a constant times $e^2$
times the translation and zero-mean budget. In [standard normal coordinates](../UV/ZeroKuboFiniteProof.lean)
this gives $|L(x+h)+L(x-h)-2L(x)|\le\delta\|h\|^2$ for the log weight
on every finite set of modes.

**From curvature to the measured field.** A [one-dimensional transport argument](../UV/ZeroKuboLine.lean)
and [induction on dimension](../UV/ZeroKuboMarginal.lean) prove the midpoint
integral inequality needed for the upper estimate. Opposite linear tilts
give bounds on $Z(t)Z(-t)/Z(0)^2$ with exponents
$t^2\|u\|^2/(1\pm\delta)$. The lower estimate uses a translation and
an integrated arithmetic–geometric mean inequality and requires no small-charge condition. Taking the
[second derivatives at zero](../UV/ZeroKuboComparison.lean) of these
generating functions yields the centered variance. This route avoids
assuming a score identity, a range approximation or a continuum Hessian bound.

The [projected weights converge](../UV/ZeroKuboFourierLimit.lean) almost surely.
The fixed-volume determinant bound and positive normalization pass the comparison
to [all square-summable Gaussian tests](../UV/ZeroKuboFull.lean).
Lean checks [orthonormality and the sampling factor](../UV/ZeroKuboPhysicalModes.lean),
the [negative Laplacian eigenvalue](../UV/ZeroKuboLaplacian.lean) and the
[limit of the finite boundary readings](../UV/ZeroKuboObserve.lean).
These bounds concern finite-volume Euclidean susceptibility. A thermodynamic
limit and a positive physical spectral representation would require further results.

### Susceptibility for a neutral two-band slab

The [neutral preparation](../paper/current/UV.tex#L44193-L44218) has two
different free covariances. The transverse photon lives on the full carrier
line. The instantaneous scalar Gaussian implements the zero-mean Coulomb
inverse. For each nonzero spatial mode $p=k/R$, write $\kappa=|p|$.
The [oscillator source](../UV/ZeroKuboVacOscillator.lean)
$h_t(s)=\mathbf 1_{s\le t}e^{\kappa(s-t)}$ satisfies

$$
\langle h_t,h_u\rangle
=\frac{\exp(-\kappa|t-u|)}{2\kappa}.
$$

The Coulomb source of a vertical leg is instead its [signed time interval](../UV/ZeroKuboVacGate.lean).
Each segment goes first along that interval at the departure position and
then along the lifted straight spatial segment at the arrival time. Both
readouts entering a link have spatial factor $e^{-a\kappa}$. The external
transverse test has no such suppression. The [Fourier identification](../UV/ZeroKuboVacTransverse.lean)
uses the physical cell of side $2\pi R$, both real quadratures, both signs
of the momentum and the orthogonal projections of the three unit axes.

For $a,\sigma>0$ and $2|g|<m$, the [uniform theorem](../UV/ZeroKuboVacUniformForm.lean)
chooses one $c>0$ before the charge $q$, the slab, $R\ge 1$ and the probe.
For $\delta=cq^2$ and free quadratic form $M=\langle f,C_T f\rangle$ it proves

$$
\frac{M}{1+\delta} \le \operatorname{Var}_{q,g;R,L} A_T(f),
\qquad
\operatorname{Var}_{q,g;R,L} A_T(f) \le \frac{M}{1-\delta}
\quad(\delta<1).
$$

Only the second inequality needs small charge. The proof gives both
estimates on the whole Gaussian Hilbert space of probes with finite free
variance. For ordinary test functions Lean [integrates the actual projected field](../UV/ZeroKuboVacSmear.lean)
and identifies the [double time integral](../UV/ZeroKuboVacMaxwell.lean)
against this Green kernel for integrable time coefficients and summable
free quadratic form. The scalar test components vanish.

**Why the constant stays bounded.** In a closed charged word, subtracting
the scalar potential at the same carrier time and the root spatial position
gives a telescoping time primitive. Subtracting the vector potential at the
root leaves the [total spatial winding](../UV/ZeroKuboVacCurrent.lean).
On a winding path of length $\ell$, the nonzero lift has length at least
$2\pi R$ and at most $\ell$. The zero-mean estimate therefore absorbs the
factor of $R$ into a length moment. The [joint measure change](../UV/ZeroKuboVacUnroll.lean)
retains all lifts and the [two-insertion estimate](../UV/ZeroKuboVacBounds.lean)
pays a finite polynomial length moment instead of a growing slab volume.
The cosine inequality
$|\cos(t+h)+\cos(t-h)-2\cos(t)|\le h^2$
gives the [centered second-difference bound](../UV/ZeroKuboVacCurvature.lean)
directly at real charge.

**Which weight is compared.** The oriented signs and phases recover the
[ordinary relative determinant](../UV/ZeroKuboVacDeterminant.lean) in each
projected background. Each limiting current is [jointly measurable](../UV/ZeroKuboVacJoint.lean)
and the projection converges in mean square for every polygon.
[Gaussian integration](../UV/ZeroKuboVacCharges.lean) of any finite
collection of phases gives the factor
$\exp[-q^2\sum_{k\ne0,r}\|\rho_{k,r}\|_{L^2}^2/(2|k/R|^2)]$,
where $\rho$ combines all the signed, sampled intervals before squaring.
This includes the [self and cross terms](../UV/ZeroKuboVacNeutral.lean).
The [logarithms converge in mean](../UV/ZeroKuboVacRemove.lean) at fixed
volume. A [common subsequence of actual determinants](../UV/ZeroKuboVacPreparation.lean)
then converges almost surely to the positive weight used to take
[normalized centered moments](../UV/ZeroKuboVacSusceptibility.lean).
The comparison passes to every limit in which the two tested forms converge.

### Stationary photons from neutral slabs

The [bulk corollary](../paper/current/UV.tex#L44350-L44360) has a [joint Lean theorem](../UV/PhotonLimitPairBulk.lean). Its input is the same two-band system with $a,\sigma>0$ and $2|g|<m$. A [uniform price bound](../UV/PhotonLimitPacket.lean) $C$ fixes the sufficient weak-charge range $\delta=52192\,Cq^2<1$. The conclusion holds for any such bound. The [slab exponential estimate](../UV/PhotonLimitSlabMGF.lean) holds for every real tilt $t$ and every source $u$ of finite free norm. The source variance in the free vacuum is $\|u\|^2$. Reversing **both** Gaussian fields makes the opposite source integrals equal and the product estimate gives

$$
\mathbb E\exp(t A(u))\ \le\ \exp\!\left(\frac{t^2\|u\|^2}{2(1-\delta)}\right).
$$

**One law and two ordered limits.** The [first extraction](../UV/PhotonLimitFirstLimit.lean) lets the half-duration $L$ diverge at fixed $R$. The [second extraction](../UV/PhotonLimitSecondLimit.lean) lets $R$ diverge. The selected sequences work simultaneously for all the test fields. Lean constructs [samplewise continuous functionals](../UV/PhotonLimitTemperedVector.lean) on spatial-vector Schwartz tests of spacetime, annihilating all spatial gradients off a single null event. [Both weak limits](../UV/PhotonLimitOrder.lean) hold for every bounded continuous observation in the topology of pointwise convergence on the tests. The finite characteristic functionals are those of the original normalized neutral preparations. The [stationary law](../UV/PhotonLimitStationaryLaw.lean) is invariant under spacetime translations. No ground eigenvector assumption enters the limit.

**Which field is measured?** In the extraction the smoothed coordinates have multiplier $(1+|k|^2)^{-3}$. The [inverse differential operation](../UV/PhotonLimitUndo.lean) on the tests cancels this multiplier on each leg. The [torus sum](../UV/PhotonLimitBoxTest.lean) and [continuum Maxwell comparison](../UV/PhotonLimitExactForms.lean) concern the original field. The limiting law has zero mean. Its variance on $f$ lies between $\langle f,C_T f\rangle/(1+\delta)$ and $\langle f,C_T f\rangle/(1-\delta)$ with $C_T$ the free transverse covariance. The [reflected slab inequality](../UV/PhotonLimitSewLimit.lean) passes to magnetic readings by spatial curl. [Density of characters and countable dependence](../UV/PhotonLimitAllPositive.lean) give $\mathbb E[F(B_{-})\overline{F(B_{+})}]\ge0$ for every measurable function of the positive-time test readings that is square-integrable on both histories. Here $B_-$ denotes the readings after time reflection.

**Where the spectral weight sits.** The [spatial Fourier identity](../UV/PhotonLimitSpectralForm.lean) identifies the kernel of this same tested covariance. [One exceptional null set](../UV/PhotonLimitPolarized.lean) works for every real unit polarization perpendicular to $k\ne0$. The time kernel for each such mode is the Laplace transform on $t\ge0$ of a finite positive measure $\mu$ on $E>0$. Pushing $2E\,d\mu$ forward by $E\mapsto E^2$ gives $\rho$. Its Stieltjes transform at every $x>0$ obeys the Maxwell bounds with free value $1/(x+|k|^2)$. The [unnormalized estimate](../UV/PhotonLimitBand.lean) is

$$
\frac{1}{1+\delta}\le \rho([0,\infty))\le\frac{1}{1-\delta},
\qquad
\rho\!\left\{z:\left|z/|k|^2-1\right|\ge\eta\right\}
\le \frac{(2+\eta)(3+\eta)}{\eta^2}\frac{6\delta}{1-\delta^2}
\quad(\eta>0).
$$

At $\delta<1/73$ the measure has strictly positive weight below $2|k|^2$, down to arbitrarily soft modes. The narrower band and the next estimate have different uses. The exceptional-weight bound tends to zero at fixed relative width when the charge goes to zero. The lower bound below remains positive throughout the comparison regime.

#### Where the photon band must carry weight

This additional consequence of the same hypotheses applies at every $0\le\delta<1$. Write $k>0$ for the spatial momentum norm, $u=k^2$, and set

$$
a_\delta=\frac{1-\delta}{12(1+\delta)},\qquad
m_\delta=\frac{1}{4(1+\delta)}.
$$

These are dimensionless comparison constants. For $a=a_\delta$ and $s\ge0$ the [pointwise estimate](../UV/PhotonLimitWindowPoint.lean#L18) is

$$
\frac{u}{u+s}\le
\mathbf{1}_{(au,u/a)}(s)+a+\frac{2au}{au+s}.
$$

On the low side the last fraction is at least one. On the high side the left side is at most $a$. Integrate against $\rho$. The lower Maxwell comparison at $u$ gives $1/[2(1+\delta)]$ on the left. The total-mass upper bound and the comparison at $au$ bound the last two terms together by $3a/(1-\delta)$. Subtraction gives the first inequality below. Pulling it back through $s=E^2$ and using $2E\le 2k/\sqrt a$ in the interval gives the second.

$$
\rho((ak^2,k^2/a))\ge m_\delta,
\qquad
\mu((\sqrt a\,k,k/\sqrt a))\ge\frac{\sqrt a\,m_\delta}{2k}.
$$

The [Laplace bound](../UV/PhotonLimitWindowMode.lean#L33) holds for any finite positive representing measure supported on nonnegative spectral values. For each threshold $B>0$, the upper endpoint is below $B$ whenever $0<k<B\sqrt a$. In [every ball about zero](../UV/PhotonLimitWindowRegion.lean#L24), a set of spatial momenta of positive volume has positive weight in $(0,B)$ for all transverse unit polarizations. This [excludes a uniform gap](../UV/PhotonLimitWindowRegion.lean#L42) even if the polarization and the representing measure may vary with momentum.

There is also a direct test in Euclidean time. For the limiting mode covariance $F$ in any such polarization, retain the same interval in the Laplace integral for the lower bound and use $F(0)$ for the upper bound. [For all $\tau\ge0$](../UV/PhotonLimitWindowCovariance.lean#L52),

$$
\frac{\sqrt a\,m_\delta}{2}\exp(-\tau/\sqrt a)
\ \le\ k F(\tau/k)\ \le\ \frac{1}{2(1-\delta)} .
$$

The [stationary theorem](../UV/PhotonLimitWindowStationary.lean#L46) uses the same ordered extraction and the same law as the manuscript corollary. A single exceptional null set suffices for all directions and all scaled durations. A [common exponential decay rate](../UV/PhotonLimitWindowStationary.lean#L31) is impossible even with a different finite prefactor and onset time at each mode. These estimates allow continuous spectral weight. They supply neither an isolated photon pole nor uniqueness of the stationary limit.

### Fixed-width Dirac graphs

The [fixed-width proposition](../paper/current/UV.tex#L23965-L24113)
uses a prescribed harmonic mode on a finite spatial torus and the particle,
hole and photon vacuum boundary conditions on a slab of duration $T>0$.
Keep $a,\tau,m>0$ fixed. On the selected sector plane the spatial mode $k$
enters the Hamiltonian through

$$
 h_g(k)=\beta c(k)+g\boldsymbol\alpha\cdot k\, e^{-\tau |k|^2},
 \qquad c(k)^2=m^2+|k|^2\bigl(1-e^{-2\tau |k|^2}\bigr).
$$

[Unit hopping](../UV/PairDiracRepairAllOrders.lean) gives
$h_1(k)^2=(m^2+|k|^2)I$. The convergence proof works for every finite
real $g$. The Clifford entries in this formula are Hamiltonian coefficients.
The real angular frequency conjugate to carrier time remains independent
of $k$. The Euclidean estimate uses no deformation of the pole prescription.

**Which terms occur in the vacuum?** The
[slab evolution](../UV/PairDiracRepairEvolution.lean) yields the exact
[compressed determinant](../UV/PairDiracRepairVacuum.lean). Its logarithm
after division by the empty evolution is nonnegative, bounded at each mode
by twice $T$ times the hopping norm, and summable over the full lattice.
Consequently the zero-charge vacuum factor is finite and at least one.
For marked times the [retarded transfer](../UV/PairDiracRepairPulses.lean)
has triangular interior elimination. The
[boundary determinant](../UV/PairDiracRepairTransfer.lean) splits into
the background determinant and the determinant of the Green matrix with
the insertions. This calculation fixes the value just before a jump.

Write $D,S$ for the full and empty slab Green functions and $C,P$ for
the nonempty kinetic and off-diagonal contacts. The
[relative source](../UV/PairDiracRepairVariationSeries.lean)
has the Taylor germ of $\det(1+D(C+P))/\det(1+SC)$ on finite sections.
[Expanding into ordered words](../UV/PairDiracRepairElectric.lean) gives
only finitely many lengths at a fixed electric degree. Before integrating,
[telescope](../UV/PairDiracRepairRemoval.lean) the two trace powers with

$$
 D(C+P)-SC=(D-S)(C+P)+SP.
$$

The single $SP$ term has zero spin trace. The [resolvent
identity](../UV/PairDiracRepairSplit.lean) replaces $D-S$ by $-S K_0 D$
with a genuine time integral and an unmarked pair hop $K_0$. The jump is
identical in both inverses. Every surviving closed word therefore has at
least two segments and a summable hop. This removal of pure diagonal
cycles uses the empty particle–hole normalization in the action.

**Why the integration is absolute.** The derivative estimates on
$l=\sqrt{c-m}$ include the small-momentum extension and the
[order-one-half symbol bound](../UV/PairDiracRepairWeight.lean).
The [kinetic contact](../UV/PairDiracRepairChords.lean) uses both halves of
$l_A^*l_A$ with their common intermediate momentum. Each temporal difference
is integrated along a straight segment with a unit direction and a separate
factor $|p|$. The [contact bounds](../UV/PairDiracRepairCertificates.lean)
absorb these transfer costs into half of the optical width. Translated
vector Gaussian derivatives supply a summable hop even at order zero.

For a closed word of length $r\ge2$, [angular Parseval and
Cauchy–Schwarz](../UV/PairDiracRepairCycle.lean) retain all $r$ real
carrier integrations. The signed integral divided by $(2\pi)^r$ is the
[sewn operator trace](../UV/PairDiracRepairSew.lean). For
[open words](../UV/PairDiracRepairPath.lean) the two square-summable
endpoint amplitudes suffice even when every marked vertex is diagonal.
The endpoint scalar phase keeps its own time primitive. A
[spatial torus basis](../UV/PairDiracRepairSpaceTests.lean) and
[slab Parseval](../UV/PairDiracRepairSlabTests.lean) include smooth tests.

In the [graph theorem](../UV/PairDiracRepairWiring.lean) the input is
a finite [diagram](../UV/PairDiracRepairDiagrams.lean) with a matching of
its individual ends to the two ends of each Wick pair. The matching records
mode, orientation up to sign in the norms, frequency and photon kind.
It supplies no integrability bound. After the two matter ends are attached,
the [line majorants](../UV/PairDiracRepairLight.lean) at $p\ne0$ are

$$
 \frac{e^{-a|p|}}{\nu^2+|p|^2},\qquad
 \frac{e^{-a|p|}}{|p|^2(1+|\nu|)^2}.
$$

Pairs involving one or two photon tests use the same positive covariances
and an $L^2$ estimate. The [coefficient result](../UV/PairDiracRepairAllOrders.lean)
takes finite lists of these contractions, with all carrier and photon
variables still present. It also proves absolute bounds after formal
vacuum division and for the logarithmic derivative. The small variation
used to extract the finite-section Taylor coefficients places no
smallness condition on $g$. Neither a uniform limit as a width vanishes
nor convergence of the infinite electric series follows from this result.

### An observable change in the magnetic channel

[The magnetic corollary](../paper/current/UV.tex#L17801-L17848) asks for one nonzero
spatial mode on every sufficiently large box. The obstruction concerns the
positive unsubtracted frequency law for that observable. It makes no assumption
about a static atom and gives no infinite-volume charge interval.

Fix the real transverse polarization $e_2$ and a spatial wave along $e_1$.
The carrier direction is $e_0$. Write $x=\omega_n^2$, $b=|\mathbf k|^2$
and $q=\sqrt{x+b}$. Both real temporal quadratures are included.
For each normalized standing wave, let $Z(t)$ denote the
[averaged determinant](../UV/ZeroHeatObservation.lean) with a shift of
the phase by $t$ times its profile. The exact connected variance satisfies

$$
G_e-q^{-2} =
\left(e s\,e^{-a q}q^{-2}\right)^2
\left(\frac{Z''(0)}{Z(0)}
-\left(\frac{Z'(0)}{Z(0)}\right)^2\right).
$$

Here $s$ is the nonzero field normalization. The [translation proof](../UV/ZeroHeatIdentity.lean)
includes the mean subtraction. Variation bounds on the determinant use the
supremum of a unit wave, so they are uniform in the carrier frequency.
Consequently the averaged error decays faster than every inverse power of $x$.
A positive representation of $bG_e$ would force the free values at every
nonzero sample by [spectral rigidity](../UV/ZeroHeatMagnetic.lean).

To show the change at the first carrier frequency, the
[finite determinant identity](../UV/ZeroMatrixPath.lean) keeps both the
twice-marked contact and the returning pair of single marks. Both charged
momentum cutoffs are retained [until the limit](../UV/ZeroReturnLimit.lean).
A small $t>0$ works for both signs of the native continuum response.
With spatial label $\lfloor tR\rfloor+1$, the spatial momentum approaches
$t$ while $\omega_1=1/R$ stays nonzero on each box. All four signed waves
therefore give the same strict sign in the limit. Continuity of the connected
variation gives a change for every sufficiently small nonzero charge
on that box. [The resulting theorem](../UV/ZeroSpatialMagnetic.lean) uses
periodic charged spinors.

The [first-mode proof](../UV/ZeroLowestMagnetic.lean) now also takes **both**
the first spatial and first carrier labels exactly as in the manuscript.
For the four signed waves, $|p|^2=2/R^2$ and $p\perp e_2$.
The continuum connected variation has a strictly negative quadratic
term. The finite-mesh error is at most $C/R^3$, uniformly under
[translations of the charged loop](../UV/ZeroRotationFirst.lean). It
therefore preserves the strict sign at sufficiently large $R$.
The normalized determinant argument is for periodic charged spinors.
The translated sum bound alone does not identify a second determinant.

### The charged open covariance on both carrier grids

For [the relative spectral test](../paper/current/UV.tex#L10265-L10376), use the actual
inverse on the retained spinor space. On each momentum fibre the free inverse is
$(m+i\gamma\cdot q)^{-1}$. The [Cayley construction](../UV/ZeroFreeRotation.lean)
and [bounded skew perturbation](../UV/ZeroRelativeInverse.lean) give the
open line $R=R_0(1+Y R_0)^{-1}$ and
$\operatorname{Re}\langle f,Rf\rangle=m\|Rf\|^2$.
Here $Y$ is the difference of the two chord operators with and without
the fluctuating phase. The shift of the charged grid is the same in both terms.

* The [weak matrix test](../UV/ZeroRestLaw.lean) puts the carrier gamma
  matrix on the right. It even allows different scalar measures for different
  test spinors. One unit spinor with carrier eigenvalue $+1$ suffices.
  [A fourth-power bound](../UV/ZeroSpinMoment.lean) on $Y R_0 f$
  has integrable coefficient under the positive joint law. The resulting
  free asymptotics fix the mass and first two moments of a hypothetical
  positive measure on the entire real line. Zero variance forces the
  atom at $m$. This argument needs only the indicated finite rate.
* [Resolvent variance](../UV/ZeroLineMoment.lean) then forces
  $Y R_0 f=0$ almost surely at one carrier frequency.
  [Support in the uniform norm](../UV/ZeroProfileSupport.lean) and
  [a real transverse cosine](../UV/ZeroMaxwellPulse.lean) transfer that
  equality to a family of deterministic fields. The two Fourier
  sidebands are orthogonal. The [actual first variation](../UV/ZeroBandOrthogonal.lean)
  contains a nonzero transverse Clifford entry times a strictly positive
  Gaussian chord average. This contradicts the equality whenever the
  real phase coupling and its fixed scale are both nonzero.
* The [periodic law](../UV/ZeroPeriodicRest.lean) uses the same normalized
  density as the measured photon. For [antiperiodic spinors](../UV/ZeroAntiRest.lean),
  the half-grid trace is compared with **two** neighboring periodic
  traces using [an exact inverse identity](../UV/ZeroHalfStep.lean).
  Its three-inverse remainder is square summable. This yields the
  [ordinary determinant bound](../UV/ZeroTwistDet.lean)
  $\exp(C/\sigma^4)$, with positivity from [chiral pairing](../UV/ZeroTwistPositive.lean).
  Both laws cover fixed widths and the [strict radial tip](../UV/ZeroStrictDepth.lean).

This is an obstruction for the specified charged source at rest and the
unsubtracted positive spectral test. It makes no inference about the
spectral law of an arbitrary dressed observable or a different completion.

### Spectral rigidity of the measured transverse photon

For the [measured-photon proposition](../paper/current/UV.tex#L17711-L17785) the observable is the **connected** covariance in the relative Wilson law at real charge. Put $a=\|\mathbf k\|^2>0$, $x=(2\pi n/\beta)^2$ and $\ell=\sqrt{x+a}$. The [carrier calculation](../UV/ZeroCarrierShape.lean) writes each product of normalized spatial and carrier standing waves as two real modes on the same reciprocal shell. The polarization is a unit vector perpendicular to both directions. [Averaging the two temporal quadratures](../UV/ZeroCarrierResponse.lean) gives the measured Fourier covariance. Their variances need not be assumed equal.

Here is a direct argument for the decay statement which avoids differentiating the determinant with respect to the external field.

1. Let $F$ denote either **undamped** boundary quadrature and $W$ the full determinant. Set just its two Maxwell modes to zero in the determinant, obtaining $W_-$ at the same depth. Under the free law both $F$ and $F^2-\ell^{-2}$ have [zero mean](../UV/ZeroStanding.lean). For either test $H$, [independence](../UV/ZeroMeasuredMean.lean) gives $\mathbb E[HW]=\mathbb E[H(W-W_-)]$. The denominator stays $\mathbb E W>0$.
2. Write $w=\exp(-r\ell/16)$ and $T=r^{-12}S(X)$ where the Gaussian size $S$ has moments of all finite orders. The [damped readout](../UV/ZeroDeletedField.lean) changes by at most a constant times $Tw^{12}$. The [full determinant comparison](../UV/ZeroGibbsComparison.lean) then gives $|W-W_-|\le A\exp(B/r^2)T^{15}w^4$. The proof combines a uniform small difference with sixth-order summable Fourier decay and controls the restored trace. The constants may depend on the real coupling.
3. The [two centered tests](../UV/ZeroWaveEstimate.lean) cost at most two powers of $w^{-1}$. The remaining $\exp(-r\ell/8)$ controls any power of $\ell$ after taking the [joint moments](../UV/ZeroMeasuredDepth.lean). This gives the [variance estimate](../UV/ZeroMeasuredResponse.lean) with its squared mean included. The [fixed-width and minimizing cases](../UV/ZeroMeasuredPhoton.lean) use a single depth atom with $\kappa=\sigma^2/r$ and the normalized minimizing eigenfunction, respectively.

Consequently $G(x)-(x+a)^{-1}=O(x^{-N})$ for every real $N>0$. The sampled positive Stieltjes law would have unit mass, mean $a$ and zero centered variance, hence $\rho=\delta_a$. A single changed nonzero-frequency sample would rule that law out. Establishing a change in a particular box is a separate question.

### From the heat-link source to the graph coefficients

The [fixed-width theorem](../paper/current/UV.tex#L7856-L7866) has two distinct conclusions concerning graphs. The [absolute summability proof](../UV/HeatLinkSourceResults.lean) controls every admitted finite bare graph at $a,m>0$. The [coefficient proof](../UV/ZeroHeatAllOrders.lean) identifies the expansion of the actual normalized source on the zero-mode-fixed period-$2\pi$ torus. Its inputs include finite Fourier photon tests and arbitrary finite charged minors tested against spinor $L^2$ vectors. The width stays positive throughout.

For an electric order $\ell$, write $[e^\ell]f=f^{(\ell)}(0)/\ell!$. Take a finite charged set $Q$ with all four spin components. A [bordered determinant](../UV/ZeroHeatBorder.lean) represents the ordinary determinant times a charged inverse minor. Its [polynomial coefficient](../UV/ZeroSpinBox.lean) expands into closed permutations and open chains, including the free vacuum scalar. The [Fourier matrix](../UV/ZeroPlaneMatrix.lean) uses the positive incoming character. The zero-mark case recovers the free spin symbol. At positive order all ordered assignments to a straight link occur, including repeated momenta at one contact.

For a finite real photon set $S$, include both orientations. The [quadratures](../UV/ZeroSignedWick.lean) combine the cosine and sine coefficients of variance $1/2$ with their prescribed normalization. The [pair value](../UV/ZeroSignedField.lean) for unit vectors $u,v$ is

$$
  \mathbf 1_{p=-q}\,\frac{\langle u,\Pi_p^T v\rangle}{\|p\|^2}\, .
$$

Each interaction occurrence carries its own $e^{-a\|p\|}$. A [boundary insertion](../UV/ZeroProbeWindow.lean) uses the original Maxwell coordinate. The [Wick evaluation](../UV/ZeroWickWords.lean) sums over positional pairings and gives the same expectation for every valid finite expansion. The [packet proof](../UV/ZeroWickPacket.lean) constructs one from the matrix products, with the source and normalization evaluated on the same field.

Let $W_{Q,S;k,\ell}$ denote this finite sum with $k$ boundary occurrences. The [two convergence theorems](../UV/ZeroGraphWindows.lean) give

$$
 A_\ell(t)=\sum_{k=0}^\infty\frac{t^k}{k!}
     \lim_{Q}\lim_{S} W_{Q,S;k,\ell}.
$$

The limits run over finite subsets ordered by inclusion. The inner one uses the [uniform approximation of the field](../UV/ZeroWindowSource.lean). The outer one uses [integrable bounds independent of the section](../UV/ZeroSectionMean.lean). The [entire series](../UV/ZeroProbeSeries.lean) is in the additional complex photon amplitude $t$. Both Fourier windows disappear. For the vacuum coefficients $B_\ell$ take no charged or photon insertions. With $B_0\ne 0$ the [quotient rule](../UV/ZeroNormalize.lean) gives the normalized coefficient

$$
 C_\ell(t)=\frac{A_\ell(t)-\sum_{j=0}^{\ell-1} C_j(t) B_{\ell-j}}{B_0}.
$$

This is a statement at each finite electric order. Convergence of the electric series, uniformity as the width tends to zero, and exchange of differentiation with radial integration require separate arguments.

### Full heat-link determinant and real charge derivatives

For the [fixed-width source](../paper/current/UV.tex#L7834-L7865), the interacting covariance is evaluated on one Maxwell field. First take $a,m>0$ and a smooth periodic real background. Write $T$ for the actual four-spin heat hop. On the normalized [cell modes](../UV/ZeroCellBasis.lean) with spin, $-\Delta$ acts by $\|k\|^2$. Repeated integration by parts gives a bound of arbitrary inverse power in the incoming frequency. Skew-adjointness supplies the outgoing estimate. The [two Hilbert–Schmidt operators](../UV/ZeroHeatFactor.lean) have Fourier rows

$$
 (P f)_k=(1+\|k\|^2)^{-2} f_k,\qquad
 (Q f)_k=(1+\|k\|^2)^2 (T f)_k .
$$

The proof gives $T=PQ$ on the entire Hilbert space. Separately, summability of the column norms gives a [nuclear expansion](../UV/ZeroHeatNuclear.lean). Its [ordinary determinant](../UV/ZeroHeatDeterminant.lean) for $I+T/m$ agrees with the paired chiral product, including the multiplicities. Chiral symmetry gives zero trace on the spin diagonal at each Fourier index.

For real $e$, each derivative of the straight Wilson phase inserts one line integral. All lifts of a chord are retained. [The derivative estimates](../UV/ZeroHeatSmooth.lean) use a wider Gaussian to absorb powers of the lift length. For the period-$2\pi$ Maxwell sample $X$, a [single field bound](../UV/ZeroMaxwellRate.lean) $W(X)\ge1$ has every positive integer moment. A derivative of order $j$ of the hopping matrix is bounded in Hilbert–Schmidt norm by $C_j W(X)^j$, uniformly over the charge axis. The [inverse derivatives](../UV/ZeroMassiveRate.lean) keep the order of operator products, starting with $R'=-RT'R$. The mass bound $\|R\|\le m^{-1}$ controls all [finite inverse minors](../UV/ZeroMinorRate.lean).

The [determinant bound](../UV/ZeroVacuumRate.lean) uses the zero-trace Hilbert–Schmidt representation. Each fixed order costs at most a polynomial in $W$. For a real photon probe $Y$, every insertion $Y^k \exp(tY)$ with complex $t$ has an integrable product with these powers. The [integral theorem](../UV/ZeroJetIntegral.lean) derives measurability of the derivatives by difference quotients. The [normalized result](../UV/ZeroSmoothSource.lean) differentiates numerator and partition separately before dividing by the same positive partition. At every fixed complex probe amplitude, all photon derivatives are smooth in real charge. This statement neither asserts convergence of the electric Taylor series nor exchanges electric differentiation with a subsequent depth average.

### A single outside charge normalization

[The comparison](../paper/current/UV.tex#L9973-L10002) involves one common depth law. The [Laplace transforms](../UV/ZeroLaplaceContact.lean) of the displayed densities $a,b$ are $B_x,A_x$ respectively. Their masses are $4,1$. Translating $b$ by one gives the density of $e^{-x}A_x$. In the difference the positive part is at $t\le7$ and the negative part at $t\ge7$. Thus the decreasing exponential tilt gives $B_x-e^{-x}A_x\ge3e^{-7x}$. With $x=m^2\sigma^2$ the exact weight $\sigma^{-2} A_x$ decreases with the width, as does $e^{-x}$. Pairing two independent depths proves the [covariance inequality and the full chain](../UV/ZeroLaplaceCovariance.lean). The obstruction concerns the specified single multiplier outside the Wilson phase.

### Fourth-order response at a common depth

[The proposition](../paper/current/UV.tex#L10105) asks whether tuning the mean one-loop soft coefficient can remove the fourth-order growth. Write $K(r)=z^2 [e^2]H_m(\sqrt{\kappa r^\alpha})$ with the charge already stripped, and take $z=1$ for the unscaled phase. For a fixed probability law on $0<r<1$, the answer is negative when the law charges every interval at zero and has all inverse moments. The [proof on the actual reciprocal grid](../UV/ZeroBareSource.lean) gives

$$
\lim_{R\to\infty} R^{-2} \sum_{j=1}^{4} w_j [e^4]\Pi_{22}(j e_1/R)
= \frac{25}{48}\operatorname{Var}_{\nu_0} K>0,\qquad w=(1,-3,3,-1).
$$

1. The [Wilson exponential](../UV/ZeroWilsonIntegral.lean) supplies the labelled mixed derivatives of each straight chord. The [sum over ordered partitions](../UV/ZeroContactTrace.lean) includes the single four-mark contact. Each word has a real Dirac trace, and its sum over the entire charged grid converges absolutely. Moving the inverses around a closed trace uses cyclicity, with the transferred momentum carried through every block.
2. All momenta use the same locked Euclidean sector plane. The [three unit polarizations](../UV/ZeroMaxwellFrame.lean) resolve the transverse projector at nonzero momentum. The dynamical zero mode gives zero. [Signed permutations of the grid](../UV/ZeroAxialGrid.lean) reduce the transverse Hessian on the ray to a scalar. Each [photon contraction](../UV/ZeroWickSums.lean) has covariance $C(p)/V$ and each traced charged loop carries its own volume normalization.
3. The charge series is used through degree four. [Two labelled probes](../UV/ZeroTwoSlots.lean) applied to the shifted exponential give one quartic term and one product of quadratic terms. Separating the probes between the two factors produces the link at the external momentum. Dividing by the single averaged vacuum series and then inverting the averaged photon covariance yields
   $$[e^4]\Pi_{22}(te_1)=\mathbb E_0 u_r(t)+\operatorname{Cov}_0(v_r,k_r(t))+\operatorname{Var}_0(k_r(t))/t^2.$$
   The [fixed-volume integrability proof](../UV/ZeroAnyTransfer.lean) allows every positive axial lattice transfer.
4. The [uniform bound](../UV/ZeroRaySupremum.lean) controls the one-loop contraction, $|v_r|/V$, and the derivative suprema through order three on $[0,4]$. The positive-ray extension agrees with the measured kernel at nonnegative transfer. The third difference costs $O(R^{-3})$, so the extensive vacuum covariance is $O(R)$ after averaging. Both remainders vanish after scaling by $R^{-2}$.
5. The charged lattice sum converges to the continuum coefficient at each depth. An inverse-moment envelope controls the [second moments](../UV/ZeroRayVariance.lean). The surviving factor is $\sum_j w_j/j^2=25/48$. The small-depth behavior and the support condition force positive variance.

The [fixed-mode consequence](../UV/ZeroSoftObstruction.lean) selects a single $j$ among the four probes. Along infinitely many positive integer radii its absolute coefficient exceeds $R^2$ times one sixteenth of the positive limiting constant. At a matching mass the variance equals the second moment.

The unboundedness is a soft, growing-volume effect at a fixed perturbative order. Each finite box still has finite coefficients. The calculation uses the ordinary Wick expansion at zero charge, and makes no claim about convergence of the all-orders series or a nonperturbative infinite-volume source.

### Susceptibility and the magnetic spectral obstruction

The [score and Bochner comparison](../UV/ZeroMeanSusceptibility.lean) separates two different uses of the Hessian estimates in the [massive heat link](../paper/current/UV.tex#L8338), [arbitrary positive mass](../paper/current/UV.tex#L8438) and [neutral slab](../paper/current/UV.tex#L44205) results. In free covariance coordinates, let $f$ be the centered observable, $u$ its constant gradient and $s$ its score. The identities $\langle f,s\rangle=\|u\|^2$ and $\|s\|^2\le(1+\delta)\|u\|^2$ imply the lower bound for every $\delta\ge0$. For the upper bound, approximate $f$ by weighted Laplacians $g_n$ with corresponding gradients $p_n$. Integration by parts and the integrated Bochner identity give $(1-\delta)\langle f,g_n\rangle^2\le\|u\|^2\|g_n\|^2$. Taking the limit and treating the zero observable separately gives the other inequality when $\delta<1$. For both heat-link and neutral slab susceptibilities the proofs above use a direct comparison of exponential tilts. They avoid assuming these score identities for the interacting densities.

The [magnetic test](../UV/ZeroMagneticObstruction.lean) uses only the three resolvents at $x,y,2y$. Write $a=y/(y+s)$ and $b=2y/(2y+s)$ for squared carrier spectral parameter $s\ge0$. Then $0\le a\le b$ and $(x+s)ab=x(2a-b)+2y(b-a)$. Completing a square gives $(x+s)^{-1}\ge 2ta-t^2(x+s)ab$ for every real $t$. After integration, $yG(y)\to1$ and $y(1-yG(y))\to B$ give $G(x)\ge1/(x+B)$ by choosing $t=1/(x+B)$. This contradicts the annular bound in the [bulk theorem](../paper/current/UV.tex#L17862) when the spread is smaller than the stated deficit. The bulk estimates and the construction of the limit remain separate obligations.

### Mobile charge at zero and nonzero spatial momentum

The [mobile-charge proposition](../paper/current/UV.tex#L18248-L18313) concerns one spinless charge at fixed total spatial momentum $P$. The [result](../UV/PauliFierzResult.lean) separates a real-coupling spectral statement from an asymptotic expansion at charge zero. The former holds for every real $e$. The latter holds through each prescribed finite order.

**Spatial source and photons.** At conserved depth $r>0$ the [source](../UV/PauliFierzDisplacement.lean) is the sum of independent harmonic and Gaussian displacements in the same spatial plane. Its [characteristic function](../UV/PauliFierzCharacter.lean) is $F_r(k)=\exp(-\sigma(r)^2|k|^2-r|k|)$. The two [unit polarization vectors](../UV/PauliFierzPolarization.lean) are orthogonal to $k$. Lean uses the one-photon measure $d^3k/(2(2\pi)^3|k|)$ summed over both polarizations, absorbing the squared normalization of $g_i$ into the measure. On $n$ ordered modes the [symmetric space](../UV/PauliFierzSymmetric.lean) uses weight $1/n!$. Summing over each choice of the created slot gives the [adjoint relation](../UV/PauliFierzAdjoint.lean). The [commutator](../UV/PauliFierzContractions.lean) retains the coincident contraction. Two creation operations evaluate two separate form factors.

**The choice of polarization.** The [explicit frame](../UV/TransverseBasisChoice.lean) reflects the first coordinate vector onto the unit momentum direction for $k\ne0$. It leaves the standard frame in place at $k=0$. This is a Borel choice. Conversely, given **any** two orthonormal transverse directions, the [completion](../UV/TransverseBasisComplete.lean) uses their cross product as its auxiliary axis at zero. Both supplied vectors are retained pointwise. The [mobile transfer](../UV/TransverseBasisMobile.lean) therefore applies directly to the measurable pair in the manuscript.

**The operator.** The [annihilation estimate and creation identity](../UV/PauliFierzEnergyBound.lean) control the field on the field-energy form domain. Lean proves [both norm comparisons](../UV/PauliFierzCompare.lean) and identifies the [closed form domain](../UV/PauliFierzIntersection.lean) with $D(H_f^{1/2})\cap\bigcap_i D(P_{f,i})$. Simultaneous cutoffs in particle number, field energy and wave-function magnitude approximate vectors in these four graph norms. For the form embedding $J$, the bounded [inverse](../UV/PauliFierzResolvent.lean) $R=JJ^*$ is positive, injective and has dense range. Its norm is at most $1/M$. Its inverse graph is self-adjoint and agrees on the invariant core with the full kinetic square including $e^2c_r$.

**The law and its fluctuations.** The continuous functional calculus gives a positive spectral measure of $R$ in the vector $Hv$. There is [no atom at zero](../UV/PauliFierzNoAtom.lean). Weighting by the square of the spectral parameter and inverting it yields the [vacuum probability](../UV/PauliFierzLaw.lean) on $[M,\infty)$. Its Laplace transform equals the full complex matrix element. The [three-component square](../UV/ZeroPhotonTransfer.lean), [transversality](../UV/PauliFierzRest.lean) and [isotropic Gram matrix](../UV/PauliFierzGram.lean) give

$$
\mathbb E E=M+\frac{|P|^2}{2m}+e^2\left(c_r+\frac{3\gamma_r}{2m}\right),\qquad
\operatorname{Var} E=\frac{e^2\gamma_r |P|^2}{m^2}+\frac{3e^4\gamma_r^2}{2m^2}.
$$

At rest only the second variance term survives. It is strictly positive at nonzero charge, forcing at least two support points. They need not be atoms. The [measurable family](../UV/PauliFierzMeasurable.lean) permits an arbitrary probability on positive depths with all inverse moments and measurable positive width squared. The [mixed variance](../UV/PauliFierzVariance.lean) equals the mean of the fibre variances plus the variance of the fibre means. For the open-line [frequency kernel](../UV/PauliFierzTail.lean), multiplying by the squared frequency and taking the high-frequency limit gives twice the mean.

**Finite electric orders.** The [exact Duhamel identity](../UV/PauliFierzDuhamel.lean) differentiates the product of the interacting and free transfers on finite-particle test vectors. The [linear and quadratic insertions](../UV/PauliFierzPolynomial.lean) retain both the transverse contact and the Coulomb term. The [bounds on the words](../UV/PauliFierzProducts.lean) use polynomials in $\max(1,r^{-1})$ and allow zero transfer intervals. After integration the [remainder](../UV/PauliFierzExpansion.lean) through order $j$ is at most $C_{j,t}|e|^{j+1}$ for $|e|\le1$. This does not assert convergence of the infinite series, a charged mass-shell pole or a pair-producing vacuum.

### Charge density on the internal mass tower

[Displays 509 and 510](../UV/TowerPolarization.lean) use the measurable filled projection at each momentum in the intrinsic spatial plane. For each onsite basis vector the spectral sign bounds its component in the opposite band by the norm of the hopping column divided by the mass gap. Squaring and summing preserves the full tower. The preceding hopping estimate then gives an integrable bound in three spatial dimensions.

For the stated one-body density, summing occupied-to-empty transition strengths gives the optical modulus squared times the integrated Hilbert–Schmidt square. The latter is at most 4L for every transfer. Adding opposite unmeasured transfers gives the integrated square of the projection difference. [The translation limit](../UV/TowerTranslation.lean) gives 2L for this sum as the transfer norm tends to infinity. A finite positive spectral band with squared masses in [0,S] would instead contribute at least its mass times |P|/4 for |P|² ≥ S and |P| positive.

The theorem `polarization_positive` proves L > 0 when an opposite-slot hopping entry is nonzero on a positive-measure set and the filled projection commutes with the Hamiltonian in matrix elements. The indices may depend on momentum. The theorem `band_exceeds_bound` proves that a bounded positive spectral band of nonzero weight exceeds any fixed bound at some finite transfer.

The comparison requires nonzero spectral weight. These proofs use the band projections and hopping envelope of the manuscript. They leave the construction of the interacting tower, the origin of nonzero weight for the particular spinor hop and the full many-body reduction open.

### One-body translation test and free transport

[Display 827](../UV/PairTranslation.lean) isolates the translation obstruction for two unitary one-body factors. Their momentum shifts must be opposite. For a nonzero shift, translating one constituent to pick up a phase of −1 gives two unit pair vectors whose squared displacements sum to four. Thus a product action within operator-norm distance √2 of the identity must have zero shift. Applying this test to a general CAR lift still requires the one-body factorization.

[Display 845](../UV/OpenScalarInverse.lean) solves the constant-source equation on the scalar velocity space. [Display 849](../UV/SignedVelocity.lean) computes the signed spectral average and solves the rank-one equations away from poles. [Display 858](../UV/SpinOrbitMinima.lean) minimizes both spin-orbit potentials on the open polar chart given the two eigenvalue branches.

### Sharp first-trace criterion

[Display 818](../UV/PhotonReservoirSharp.lean) characterizes absolute integrability of the first projected radial trace. A finite third moment suffices, but the exact test is finiteness of the integral of (s−b)² log(1+s/b) against the pair measure. The proof compares the tail in both directions and bounds the entire low-momentum interval separately. This test concerns the projected photon trace. The microscopic two-insertion vacuum graph has its own ultraviolet behavior.

### Rotated source and prescribed mass variation

[Display 821](../UV/PairNormalization.lean) proves normalization of the unit-charge light-pair law for every positive mass with Lm = 1. The change of variable s = m²t cancels the density scaling and preserves the bound 12π² k₀ > 1.08.

[Display 820](../UV/ReservoirRotation.lean) evaluates the same rotated unit-mode combination in the free resolvent and the charged projection. The proof uses the supplied spectral measure of the free pair packet. It computes the exponential action and proves unitarity from the dyad generator.

[Display 812](../UV/MassVariation.lean) minimizes the prescribed transverse quadratic energy over massive profiles. The minimizing response in each normalized fiber is −√s P(k)c/(|k|²+s) times the prescribed amplitude. The integrated coefficient is positive for nonzero c when the finite Fourier power measure charges nonzero momentum and the positive-mass measure is nonzero. For the dynamical order-six expression, deriving the covariance by Wick contraction remains open.

### Moving and fixed massless directions

[Displays 808 and 815](displays-expanded.md) use the finite-rank trace on a common algebraic domain. The [trace calculation](../UV/VisitRotationTrace.lean) evaluates the diagonal sum in every basis for the finite-rank terms. This avoids subtracting two potentially undefined traces of the full mass operator.

[Displays 813 and 814](../UV/MovingNull.lean) give the order-four remainder for a first-order admixture in the smeared curls and the two weak derivative identities for a moving null direction. These local formulas leave the full photon contraction and its integration as separate questions.

### Optical covariance and the opened excursion

The [one-excitation calculation](../UV/ExcitationCovariance.lean) uses a unit photon and orthogonal pair row. The free pair energy and the rotation determine the optical covariance. Differentiating the spectral response retains both polynomial contact terms.

For the [original scalar opening](../UV/OpenedScalar.lean) the exact frequency moments imply a negative reflected determinant at sufficiently short positive times. Smooth time probes preserve this failure at fixed spatial momentum. The [endpoint calculation](../UV/OpenedSpectral.lean) takes the pinned magnetic heat-kernel formula as given and integrates the gamma duration law. Applying the shifted operator at both ends changes the inverse power from 5/2 to 1/2. The latter has a positive resolvent representation on every gapped spectral test measure. This leaves the source-dependent reclosure and its multi-current cuts separate.

### Two-pulse reflection test

[Displays 801–804](displays-expanded.md) cover the temporal projection, the explicit decay estimate, the short-time sign and the Gaussian second-moment bound. The time axis and transverse polarization are unit vectors in a fixed Euclidean sector plane. A nonzero charge is required for strict positivity of the scalar polarization. At zero charge the prefactor vanishes.

The reflected combination at separations 2ε, 3ε and 4ε divided by ε² converges to minus the second frequency moment for a finite positive cosine weight with finite second moment. Positive weight away from zero makes the form strictly negative at sufficiently short times. The separate duration estimate proves finiteness of the second moment from a finite unmarked vacuum for measurable weights between zero and one and nonzero mass. These displays concern the temporal current test. They do not construct the interacting state or prove every localization step.

### Pair thresholds and photon records

The six intervals in the manuscript now suffice for the open-pair bound. Integration over the 248-ball gives the exact radial second moment, which sharpens the cosine estimate. A separate four-dimensional calculation normalizes the Wilson profile and evaluates its squared integral. The marginal radial estimate includes zero scale.

For a commuting record effect, positivity and purity of the marginal imply factorization. A filter inserted between photon operators instead contributes a double commutator on the finite packet domain. These identities assume the indicated state and packet relations. They do not construct an interacting vacuum.

### Spinor spectra and the magnetic response

The [spinor test](../paper/current/UV.tex#L1276-L1402) starts with a finite positive vector spectral measure of nonzero mass $M$ supported on $[0,\infty)$. Lean writes the signed scalar data as $d\rho_S=a\,d\rho_V$ with a measurable real density satisfying $|a(s)|\le\sqrt{s}$ almost everywhere. This expresses the given domination in density form. The estimates allow an atom and a continuum and use no finite positive spectral moment. The reference argument $x_*$ is positive.

* [Differentiation under both integrals](../UV/SpinorSpectralJet.lean) gives the vector and scalar limits for every natural order. Combining them yields $xg(x)\to M^2$, $xf'(x)\to1$ and $x^2 f''(x)\to-1$ for the [normalized logarithm](../UV/SpinorSpectralSlope.lean).
* At zero transfer the [unnormalized Laplacian integral](../UV/SpinorSpectralFlux.lean) is exactly $8\pi^2 [r^4 f'(r^2)]_{r_0}^{R}$, asymptotic to $8\pi^2 R^2$. The [operator norm bound](../UV/SpinorSpectralAnnulus.lean) and the [spectral limit](../UV/SpinorSpectralWeight.lean) show that a compensating tensor making the sum absolutely integrable must have scaled shell cost with liminf at least $4e^2 |S^3|\log 2$.
* For fixed nonzero transfer $q$, the [weighted Fourier orbit](../UV/SpinorSpectralOrbit.lean) has all modes $k+nq$ with $n\in\mathbb Z$. The two [cosine exponentials](../UV/SpinorSpectralGauge.lean) act before and after the traced free symbol in the prescribed invertible infrared sector. The second derivative of the diagonal at zero has factor $e^2/2$. The [uniform asymptotic](../UV/SpinorSpectralTransfer.lean) and [perpendicular cone estimate](../UV/SpinorSpectralCone.lean) exclude absolute integrability of the centered difference on every exterior. This pure-gauge test concerns the stated routing. It places no lower bound on a transverse observable.
* For the magnetic test, [the cell identity](../UV/SpinorSpectralCell.lean) pairs the two endpoints with the continuum on the same interval. [Summing the errors](../UV/SpinorSpectralMagnetic.lean) gives an absolutely convergent series at each $u>0$, yet its density times $u$ tends to $(eB)^2/(24\pi^2)$. The [tail fails absolute integrability](../UV/SpinorSpectralFlux.lean) for every $eB\ne0$. The Lean parameter $B$ denotes the product $eB$. The result evaluates the displayed series with its stated multiplicities and density normalization. It does not reconstruct the magnetic spectral decomposition of the Dirac operator.

### Two shell records and the rooted heat expansion

The [paired representation](../paper/current/UV.tex#L27408-L27452) has two independent shell records. Their projected distance can be arbitrarily short. This changes the order of the small-time suppression and also affects the optical comparison.

* **Normalization.** The [coordinate split](../UV/PairPlaneDisk.lean) uses two orthonormal axes in the auxiliary plane and $d+1$ residual axes. Thus $n=d+3$ covers the stated $n\ge 4$. For $L>0$ the [disk law](../UV/PairPlaneDensity.lean) gives the exact scaled density and its squared integral. [Gaussian rescaling](../UV/PairPlaneHeat.lean) and [Fourier integration](../UV/PairPlaneMass.lean) give $\lim_{t\downarrow0}W(t)/t=\int_0^\infty b(v)\,dv=n^2/((n-1)L^2)$. Coincident records have probability zero. The [angular average](../UV/PairPlaneAngle.lean) uses unit directions and the [Green integral](../UV/PairPlaneGreen.lean) identifies the expected $K_0$ with both transforms for $x>0$.
* **Optical test.** The [argument bound](../UV/PairPlaneArgument.lean) controls the upper half-plane. The [boundary limit](../UV/PairPlaneRim.lean) yields the [absorptive density](../UV/PairPlaneCut.lean) for the stated scalar polarization before the external multipliers. For $m,L>0$ and $S>4m^2$, [strict comparison](../UV/PairPlaneStrict.lean) gives $0<\rho_{\rm pair}(S)<\rho_{\rm D}(S)$. If a proposed inclusive cut must contain a unit Dirac pole pair with this same readout, this scalar density falls short. The calculation does not identify the physical channel or establish a complete Stieltjes measure for the open propagator.
* **Order of integration.** In the [unshifted routing](../paper/current/UV.tex#L27721-L27736), [differentiation of the Stieltjes integral](../UV/PairPlaneAsymptotic.lean) gives the leading Hessian on every unit ray. On balls centered at $r e_i$ of radius $r/8$, the [diagonal lower bound](../UV/PairPlaneObstruction.lean) gives a fixed positive absolute cost at arbitrarily large $r$. Each diagonal component fails absolute integrability.
* **Rooted terms.** The [Gaussian derivative estimate](../UV/PairPlaneGaussian.lean) includes derivatives hitting an orbital numerator. For a placement of marks with $j$ insertions and $c$ contacts, the [simplex integral](../UV/PairPlaneSimplex.lean) and [momentum estimate](../UV/PairPlaneRoot.lean) give $t^{j+c-2}$ uniformly in all translations. The [proper-time bound](../UV/PairPlaneTime.lean) integrates these terms for $N=j+c\ge 2$. The [photon estimate](../UV/PairPlanePhoton.lean) integrates the squared rank-four shell factors on independent chords and bounds the remaining routed factors by one. The locked sector-plane and vectorial pole prescription are unchanged.
* **Complete coefficients.** The [graph proposition](../paper/current/UV.tex#L27595-L27602) is proved by an alternative integral representation. It keeps the spin matrix, a charged circulation on each closed component and one independent proper time for each such component. This avoids any inference from absolute convergence of a selected placement to convergence of the full source.

#### From the charged operator to a diagonal root

Write $D=-i d_B$, so $H_B=m^2+D^2$. On each Hermitian Fourier section the [determinant identity](../UV/PairDiracLogDet.lean) recovers the trace of $\Phi(H_B)$ and the [open inverse](../UV/PairDiracKinetic.lean) from one and the same kinetic matrix. The parameter called `halfMass` is $m/2=1/(2L)$. Lean [differentiates along real directions](../UV/PairDiracDifferentiate.lean) under the full proper-time integral, then [polarizes in each label](../UV/PairDiracOrders.lean). Differentiating $D^2$ includes $UV+VU$ for two variations $U,V$. Distinct labels can have identical momentum or polarization.

For each labelled derivative it suffices to include the starting row and all its translates by subset sums of the column increments. The [entry is then exact](../UV/PairDiracSector.lean) on every larger Fourier section. An incoming plane with exponent $+iQ\cdot y$ has column increment $q=-Q$. The [diagonal identity](../UV/PairDiracBasepoint.lean) takes out the character at the root and replaces each relative plane factor by its difference from one. It follows by [integrating a constant insertion](../UV/PairDiracWard.lean) at fixed positive time. The Fourier transfer at the root is unchanged. A one-leg closed vertex has zero transfer and vanishes.

#### Direct calculation on the heat simplices

The [rooted heat bound](../paper/current/UV.tex#L27669) has a second proof using the variables of the manuscript. Fix the sector plane and unit polarizations. A column increment $q_i$ corresponds to a plane with exponent $-iq_i\cdot y$. The [source operator](../UV/PairPlaneMixedCharacter.lean) acts on a Fourier row $F$ by

$$
c_L(q_i)e^{-iq_i\cdot x}\,\not\!\epsilon_i
\big(F(k+q_i)-F(k)\big).
$$

Only the relative translation is subtracted. The outside phase has modulus one and its product is one if $\sum_i q_i=0$. The coefficient [extracted from the squared coupled slash](../UV/PairPlaneMixedRoot.lean) is the cube integral of the marked density times this product of phases. Lean derives the [coefficient recurrence](../UV/PairPlaneMixedRepresent.lean) from polynomial evaluation at arbitrary complex source amplitudes. It proves [linearity in each distinct label](../UV/PairPlaneMixedLinear.lean) and [sums all independent switches](../UV/PairPlaneMixedModes.lean). This keeps the original conservation condition outside the differentiated factors.

At a one-source slot the [Clifford identity](../UV/PairPlaneMixedSpin.lean) splits the symbol into $2\langle\epsilon_i,p\rangle I$ and $\not\!\epsilon_i\not\!q_i$. The second term is half the commutator for transverse polarization. A contact has the ordered product $\not\!\epsilon_i\not\!\epsilon_l$ with both label orders retained. There are $o$ orbital slots, $f$ spin slots and $c$ contacts, hence $j=o+f+c$ intervals with insertions and one last free interval. A [bijection of labels](../UV/PairPlaneMixedOrdering.lean) leaves exactly $d=o+2c$ potential translations after the spin factors are taken out. Even coincident momenta have separate labels.

The [cube identity](../UV/PairPlaneMixedDifference.lean) integrates the full mixed derivative. It allows each mark to hit the orbital numerator as well as every later Gaussian. The [multinomial bound](../UV/PairPlaneMixedLeibniz.lean) gives $t^{d/2}$ times the product of the orbital inverse square roots. The [shifted momentum integral and simplex mass](../UV/PairPlaneMixedVolume.lean) contribute at most $(2\pi)^2 t^{-2}$ and a finite constant times $t^{j-o/2}$ respectively. Thus $j+(d-o)/2=j+c=N$. The [trace and translation norms](../UV/PairPlaneMixedPieceBound.lean) give one momentum per external label.

The [summed estimate](../UV/PairPlaneMixedTotal.lean) integrates the absolute density over the product of the cube, the positive simplex and the charged momentum space for each $0\le j\le N$. Higher lengths have no square-free term. Its constant depends only on $N$. The [joint proper-time proof](../UV/PairPlaneMixedProper.lean) includes the moving simplex indicator, the Duhamel sign, the mass exponential and the weight $W(t)/(2t)$. It requires $N\ge2$ and $L,m>0$. This is an estimate on the complete rooted density. It gives no absolute estimate for separately unrooted summands.

#### The independent contour proof and graph bounds

For the dimensionless matrix $\sqrt t\,D$ the [strip formula](../UV/PairDiracContourHeat.lean) uses the weight $(i-z)^5 e^{-z^2}$, one resolvent on $z=w\pm i$ and five resolvents at $i$. All six vary with the background. These auxiliary Euclidean spectral lines leave the physical vectorial pole prescription unchanged. Telescoping the [subtracted walks](../UV/PairDiracNormalized.lean) extracts one signed transfer length per label. The five fixed factors give a [uniform absolute integral](../UV/PairDiracUniform.lean) in four dimensions even when their translates separate.

For $N\ge2$, the $N$ source variations supply $t^{N/2}$, the $N$ differences supply another $t^{N/2}$ and the [charged change of variables](../UV/PairDiracJacobian.lean) supplies $t^{-2}$. The resulting [fixed-time estimate](../UV/PairDiracEstimate.lean) is bounded by

$$ C_N e^{-m^2t}t^{N-2}\prod_i \|q_i\|\,|c_L(q_i)|. $$

The [joint density](../UV/PairDiracClosed.lean) includes $W(t)/(2t)$ and is integrable down to zero. In a closed graph the two gains cancel the Maxwell denominator on each internal line. The [product over chords](../UV/PairDiracChords.lean) includes self-loops and controls simultaneous hard regions. The [incidence equations](../UV/PairDiracConservation.lean) restore every original balance, including the omitted row. The [mixed estimate](../UV/PairDiracPackets.lean) retains square-integrable endpoint tests. A fixed infrared prescription may bound the soft photon factor in this case. For example, $1/\max(r,\|q\|)^2$ agrees with the Maxwell denominator for $\|q\|\ge r>0$. Closed graphs use the massless line itself.

#### The perturbative pole

For a proper two-point graph, deleting any edge leaves a connected graph. Thus internal projectors have well-defined [limits almost everywhere](../UV/PairDiracRoute.lean) in chord momentum at zero external momentum. On a fixed unit ray $Q=r e$, both external factors survive. Each [proper contraction](../UV/PairDiracTwoPoint.lean) is $r^2$ times a function continuous at zero. After any finite sum at each order, the [three-component transverse matrix](../UV/PairDiracMaxwell.lean) divided by $r^2$ has tree coefficient $I$. Its two-sided formal inverse has finite directional coefficients and unit tree residue. This establishes the massless pole coefficient by coefficient. It makes no claim of convergence of the coupling series, positivity of all cuts or absolute integrability of the unrooted Hessian.

#### A uniform limit on the unit sphere

The [soft limit in the proof](../paper/current/UV.tex#L27694-L27712) can be strengthened. Write $Q=r e$ in the four-dimensional Euclidean sector chart, with $\|e\|=1$ and $r>0$. Let $p_1(e),p_2(e),p_3(e)$ be the three unit vectors obtained by right multiplication of the unit quaternion $e$ by the three imaginary basis elements. Lean checks the [orthonormality](../UV/PairPlaneFrameResult.lean#L50) and [continuity](../UV/PairPlaneFrameQuaternion.lean#L85) of this real frame. For any orthonormal completion of $e$ and real probes $x,y$,

$$
\sum_{i=1}^{3}\langle x,p_i\rangle\langle y,p_i\rangle
=\langle x,y\rangle-\langle x,e\rangle\langle y,e\rangle.
$$

This [identity](../UV/PairPlaneFrameProjector.lean#L55) recovers the projector on nonzero transfers. The separate convention at $Q=0$ keeps the omitted mode zero. The frame stays on the unit sphere. The limit tracks the direction $e$ even at $r=0$.

For a proper diagram and a fixed external parameter, the set on which an internal routed transfer vanishes has measure zero. Its location can depend on the parameter. [Dominated convergence](../UV/PairDiracGraph.lean#L49) uses the same integrable chord bound at every parameter and needs no common exceptional set. Thus the [actual finite diagram sums](../UV/PairPlaneFrameProper.lean#L38) have the form $\Pi_n(r,e)=r^2 F_n(r,e)$ with $F_n$ jointly continuous in radius and angle. Write

$$
B(g)=I+\sum_{n\ge 1} g^n F_n,\qquad
R_n=[g^n]B(g)^{-1}.
$$

Here $g$ is a formal variable. The [inverse](../UV/PairPlaneFrameAlgebra.lean#L60) is taken over matrices of continuous functions and restricts on each ray to the earlier inverse. Testing a block $A$ means contracting it with $\langle x,p_i\rangle$ on the left and $\langle y,p_j\rangle$ on the right. This kills the longitudinal vector on [both sides](../UV/PairPlaneFrameTensor.lean#L23). For each fixed $n$, the [tested coefficient](../UV/PairPlaneFrameResult.lean#L24) of the pole multiplied by $r^2$ approaches the tested $R_n(0,e)$ **uniformly** over $e,x,y$ on the product of three unit spheres. The tree term $R_0=I$ therefore gives exactly the projector above. The angular dependence survives. There is no assertion of a direction-independent tensor value at the origin.

The [basis comparison](../UV/PairPlaneFrameOrigin.lean#L51) assumes the two sets of components agree as undivided transverse tensors at positive radii on a basis of test pairs. Cancellation and continuity give agreement of the quotient at zero. Conjugation commutes with formal inversion, so every residue agrees on arbitrary probes. Arbitrary arrays of graph weights in two frames need not describe the same response. These results concern Euclidean coefficients. They leave the physical vectorial pole prescription unchanged.

The adjacent tests include the [integrable optical tail](../UV/PairPlaneTail.lean), [Pauli spin trace](../UV/PairPlanePauli.lean), [shared-record Hilbert–Schmidt inequality](../UV/PairPlanePort.lean) and [Maxwell probe tensor](../UV/PairPlaneMaxwell.lean). The Pauli trace is a matrix identity. The full local heat expansion for a background field remains open.

For the [two-record contact](../paper/current/UV.tex#L30081-L30238), the [normalized 248-ball calculation](../UV/PairPlaneVirial.lean) gives the moving-scale term $-1/9$. The [radial bubble integral](../UV/PairPlaneContact.lean) gives $13/18$. The same file evaluates the constant of the replacement radial expression by dominated convergence. Establishing the full polarization expansion still requires the derivation from the shifted vertices and estimates on the Taylor remainders.

### The A4 shell and the interval determinant

**Which return is finite?** The [A4 proposition](../paper/current/UV.tex#L26365-L26422) concerns a selected transition through two curvature insertions. Lean proves the [joint absolute integrability equivalence](../UV/ShellHeatThreshold.lean) for positive length $L$, transverse dimension $n$ and integer $j\ge 0$. It keeps the proper time, the fraction in each arc, and all four Euclidean momentum coordinates. A transverse unit vector gives Hessian eigenvalue $X P_j(X)$, so the Maxwell port cancels the factor $X$ away from the null set $Q=0$. The iterated version explicitly requires almost-everywhere integrability of the inner integral.

* The [kernel data](../UV/ShellHeatWeak.lean) specify a continuous positive-time, conservative, symmetric heat semigroup on the unit ball. The weak initial condition and Green identity use radial space-time tests about arbitrary ball centers. The outward boundary term has a fixed sign on this convex domain. Existence of the Neumann heat kernel is background to this formulation. The data contain no Gaussian bounds, moment estimates, or trace thresholds.
* [Comparison with the free Gaussian](../UV/ShellHeatFloor.lean) gives a lower bound. [Semigroup splitting](../UV/ShellHeatSup.lean) and [displacement moments](../UV/ShellHeatTests.lean) give the upper bound even for very unequal arcs. [Normalizing the two kernel factors](../UV/ShellHeatChart.lean) gives $M_j\le C_j s^{-n/2}(s u(1-u))^j$ for $0<s\le1$. An [interior set of displacements](../UV/ShellHeatLower.lean) supplies the matching lower power.
* [Four-momentum integration](../UV/ShellHeatSew.lean) leaves short-time power $t^{j-n/2-3}$. The exact condition is $j>2+n/2$, with [two logarithmic bounds](../UV/ShellHeatLog.lean) on the cutoff cost at equality. Summing through a complete intermediate basis restores $j=0$, which diverges. This distinction limits the conclusion one can draw about a physical electric determinant.

**Inclusive ball limit.** For every isometric embedding of the four-plane, [the boundary error](../UV/ShellHeatPhase.lean) is at most twice the mass of the free Gaussian outside the ball. Almost every initial point is interior. In [scaled heat time](../UV/ShellHeatResolvent.lean) the integrand tends to $e^{-2r}$ and is bounded in modulus by $e^{-r}$. Thus the [scaled resolvent pairing](../paper/current/UV.tex#L30955-L30977) tends to $1/2$ uniformly in direction. This proof uses the Laplace representation of the Neumann resolvent.

**Regularity needed for the sign test.** In [display 576](../paper/current/UV.tex#L26221-L26235) the two derivatives must pass through both shell averages. [Local integrable bounds](../UV/ShellVariationIntegral.lean) on the first and second derivatives of the matrix and of its log determinant suffice, together with the measurability and integrability conditions there. The [trace subtraction](../UV/ShellVarianceTrace.lean) cancels the direct second variations. Hermiticity makes the remaining trace a sum of squares.

The [positive scalar example](../UV/ShellVariation.lean) shows why pointwise regularity alone is insufficient. Take the normalized interval for $K=2$, let $b(u)=(u_+(1-u)_+)^3$, set $H_x(0)=1$ and use $H_x(z)=1+b(|x|/z^2)$ for $z\ne0$. At every fixed $x$, the field is constant near zero. Yet for $|z|<1$ the log gap is $\log(1+Az^2)-Bz^2$, with $A=\int_0^1 b$ and $B=\int_0^1\log(1+b)<A$. Its second derivative is $2(A-B)>0$ and the variance of the first derivatives vanishes. The display remains partial under the printed hypotheses.

**Single normalized source.** In the [regular chart](../paper/current/UV.tex#L31460-L31495), differentiating the single weight gives [bilinear covariances](../UV/NativeScore.lean) in the [closed response](../UV/NativeScoreClosed.lean) and [open inverse](../UV/NativeScoreMatrix.lean). A common factor cancels in the open derivative. The calculation retains the derivative of a history-dependent boundary density. For an [operator-valued family](../UV/NativeScoreTrace.lean), the first marked log variation and the interchange of its trace with differentiation are explicit inputs. Their validity for the full infinite-dimensional source remains open.

**Relative rotation.** In an orthonormal frame along the signed shell axis and tangent, [slicing normalized volume](../UV/ShellRotationChart.lean) and [substituting the angle](../UV/ShellRotationAngle.lean) recover the moving semicircle with its volume weight. The [second derivative](../UV/ShellRotationContact.lean) equals $\varphi(0)-I(0)$. For the Gaussian test the derivative tends to one as the average tends to zero. The [two orientations](../UV/ShellRotationFrame.lean) keep both vectors at unit norm and leave the sector pole prescription unchanged.

**Interval determinant.** [Both logarithms](../UV/SlabLogSeries.lean) are integrable with radial weight $r^3$. The [Fourier-normalized density](../UV/SlabLogDensity.lean) is $-93\zeta(5)/(1024\pi^2\ell^4)$ per real transverse component. The [shared-length criterion](../UV/SlabLogLaw.lean) is exactly finiteness of the fourth inverse moment. Different lengths at successive incidences require a separate joint law.

### Sector scattering, spectral tests and normal recoil

**Soft response.** On the [continuous momentum chart](../paper/current/UV.tex#L5966), [two orthogonal unit axes](../UV/SoftMassResponseDeterminant.lean) select the transverse response. The normalized [Dirac determinant ratio for each ordered momentum pair](../UV/SoftMassResponseRatio.lean) gives the sign and the spin trace. At positive depth the [integrated coefficient](../UV/SoftMassResponse.lean) has a finite, strictly negative soft limit for nonzero charge. The [depth estimate](../UV/SoftMassResponseDepth.lean) gives $L^2 c_L(0)\to -e^2/(64\pi^2)$ at fixed positive mass. The full coupled determinant derivation and the fixed nonzero momentum **lattice** limit are separate questions. Neither a physical pole nor its cancellation follows from the continuum coefficient.

**Reflection positivity.** On a massive fibre, [the difference quotient](../UV/SlowDampingSlope.lean) tends to zero for every bounded measurable profile that vanishes at infinity. For a nonnegative profile nonzero on positive frequency measure, the covariance is strictly smaller away from zero. Nonnegative reflected determinants at every dyadic separation would force the quotient to stay above a positive constant. This yields smooth negative tests even when the second frequency moment is infinite. For a nonzero finite positive Laplace law with no atom at zero, [the spatial packet proof](../UV/SlowDampingPackets.lean) gives a violation in every neighborhood of any chosen momentum. These tests concern the specified scalar covariance. Application to a physical observable requires identifying its own covariance.

**Coincident poles.** With the same sector plane and the prescribed directed units, [smooth tests in the shell coordinate](../UV/LocalShellLimits.lean) recover a common finite part. The same-side square contributes a derivative of the delta distribution. The opposite-side product has a divergent contact. For an ordinary measurable numerator $n_0+\varepsilon n_1+o(\varepsilon)$ locally uniformly, convergence on every compact smooth test is equivalent to $n_0(0)=0$ and the limit retains $\pi n_1(0)\delta$. The [massless jump](../UV/AngularRimComplex.lean) includes both sheets through the tip, and the [angular square](../UV/AngularRimPlane.lean) keeps both orientation choices. The [two-source trace](../UV/AngularRimTrace.lean) is basis independent and equals one at equal sources for unitary GT evolutions and a trace-one positive state.

**Spectral weight.** [Finite local subtractions](../UV/NextDispersionCost.lean) still allow a quadratic lower bound in the cutoff radius for the absolute four-dimensional sewing cost when a positive spectral band and the specified photon lower bound are present. In the [order-five-halves example](../UV/TwiceSubtracted.lean) the twice-subtracted integral is finite and strictly positive. Its spectral first moment diverges. Sewing with the matching kinetic transit gives one per transverse mode. For the [specified rank-one perturbation](../UV/RankDefectConstruction.lean), a nonzero pair row with finite second moment produces a threshold eigenvector with strictly positive current weight, smaller than the total for the nonatomic continuum.

**Currents and scattering.** The [translating charge](../UV/RigidSpatialCurrent.lean) is conserved pointwise and gives the [specified transverse coupling](../UV/RigidSpatialCurrentVertex.lean). The [half-space minimizer](../UV/RigidSpatialCurrentEnergy.lean) decays for nonzero spatial momentum. At zero momentum its multiplier stays one, as required by unit mass. [Adjoint evolution](../UV/NextFWDyson.lean), the [elastic spin sum](../UV/NextFWSpin.lean) and [phase space](../UV/NextFWPhase.lean) use the fixed sector data. The [optical Ward calculation](../UV/NextOpticalWard.lean) identifies the contact and current terms in the given Gaussian model. The [history estimate](../UV/NextInclusiveHistory.lean) bounds the sewn norm at every positive finite history length. The [interior test calculation](../UV/NextInclusiveBall.lean) gives an independent route to the ball limit conditional on its core identities. The heat-semigroup proof above avoids that core construction.

### Relative pair current, spectral tests and recoil

**[Straight Wilson chord](../paper/current/UV.tex#L17300).** The [directional derivative and on-shell reduction](../UV/PairCurrent.lean) give a conserved pair current. The [spin calculation](../UV/PairSpin.lean) uses the two on-shell frames and sums over both spin indices. The two transverse components contribute equally. The third contributes the electric term, which fixes the large-energy coefficient. Either scalar rim phase has norm one. These are boundary values of the transfer variable on a fixed sector plane. The unit frame and the vectorial pole prescription for the carrier are unchanged.

At fixed positive width, [the chord integral](../UV/RelativePairTail.lean) satisfies $x I(x) \to 2$. For $m>0$, [the Stieltjes calculation](../UV/PairStieltjes.lean) gives the same leading coefficient for $S\rho(S)$ and the transform multiplied by $X/\log(X/m^2)$. The proof controls the integrated error on both a finite interval and the tail. This calculation concerns one specified two-particle channel. It leaves the interacting reconstruction, the sharper second-order remainder for the chord and uniformity as depth vanishes separate.

**[Finite subtractions](../paper/current/UV.tex#L33635).** [Lagrange interpolation](../UV/DispersionNodes.lean) cancels the contact polynomial and the subtraction terms at every finite order. Only the subtracted kernels need to be integrable. Positive mass on a finite band excludes simultaneous zeros at the requisite distinct nodes and also excludes $X F(X) \to 0$. Independently, [the photon-band estimate](../UV/PhotonBand.lean) needs a normalized positive law in squared carrier frequency and two response inequalities. For a general positive law, the [bulk calculation](../UV/PhotonMass.lean) starts with the comparisons at every positive squared frequency and derives both total-mass bounds. It gives the unnormalized factor $6\delta/(1-\delta^2)$. Taking $\eta=1$ gives positive weight below $2k^2$ when $\delta<1/73$, a sufficient condition for excluding a uniform gap along soft modes. The [stationary two-band construction](#stationary-photons-from-neutral-slabs) supplies these hypotheses for the bulk law.

**[Joint openings and recoil](../paper/current/UV.tex#L39162).** The [finite Schmidt estimate](../UV/SchmidtLoss.lean) bounds coherent loss from the individual product-packet losses. The [normal-section calculation](../UV/RecoilSection.lean) computes the Fisher coefficient for $d>5$, including 248. The operator-domain argument identifying the spectral variance is still open. Given that variance, the [spectral bounds](../UV/RecoilLaw.lean) exclude the large-momentum single-phase fixed point and bound each outgoing projection. For a measurable spectral probability kernel, the [direct transverse graph](../UV/RecoilGraph.lean) is jointly integrable for a gapped positive mass law of finite first moment. A [separate transit estimate](../UV/TransitRecoil.lean) starts from the instantaneous-rate flow and the entry second moment. Neither estimate supplies a physical current or a unitary transfer construction.

### Closed two-hop return and continuum charged endpoints

The two results address different limits. The first fixes the hopping coefficient and allows electric derivatives of every finite order on a slab. The second concerns individual continuum graphs at finite electric order. Neither statement implies convergence of an infinite perturbation series.

| Current statement | Conclusion and scope |
| --- | --- |
| [Closed two-hop return](../paper/current/UV.tex#L20468) | At order $g^2$ in hopping, the [vacuum coefficient and connected transverse derivatives](../UV/SwitchedFinishResult.lean) are finite at every finite electric order on a fixed cubic torus of any positive side and finite slab. The result is for the ordered coefficient, without requiring a resummed Hamiltonian. The [transfer expansion](../UV/SwitchedFinishTransfer.lean) and [joint cost bounds](../UV/SwitchedFinishCost.lean) keep contractible and winding returns, both orderings, and simultaneous short depth and dwell time. Photon and Coulomb sewings are included. |
| [Continuum bare coefficients with charged endpoints](../paper/current/UV.tex#L43765) | For the specified gapped hopping model at finite strength, the [charged graph proofs](../UV/CTPacketCharged.lean) give absolute convergence in the full Euclidean momentum variables at each finite electric order, uniformly on [compact nonexceptional spatial transfer sets](../UV/CTContinuumSpatial.lean) for a fixed graph. Carrier frequencies remain unrestricted. The [sewing identity](../UV/CTContinuumSew.lean) starts with the original photon denominators and extracts the two signed endpoint factors from the actual charged derivatives, including self-edges. [Joint Schwartz packets](../UV/CTPacketSchwartz.lean) include exceptional transfers as integration variables. The proof uses the prescribed omission of harmonic modes. The [limit of spatial boxes](../paper/current/UV.tex#L43906) remains open. |

#### Three tests for the temporal density

* The [hard-frequency estimate](../UV/TemporalHardTrace.lean) diagonalizes the two Hermitian symbols independently. The real part of the scaled oriented trace controls half the squared Hilbert–Schmidt norm of the charge insertion. Integrating just the positive band $[2\Lambda,4\Lambda]$ gives the necessary spatial moment for both Lebesgue and counting measure. A failure obstructs absolute convergence of this particular trace.
* In a positive spectral representation the [opposite-frequency average](../UV/SymmetricExchange.lean) has absolute integral on $u>0$ bounded by $\pi/2$ times the spectral mass at fixed transfer. The original oriented exchange can still diverge. For a frequency-dependent insertion, the proved Gauss-window test uses only the spectral mass reached in $[-u,u]$ at that frequency. Spatial integrability requires a separate estimate.
* The [ordinary determinant calculation](../UV/RoutedDensity.lean) gives both the contact and the two first insertions with the relative minus sign. The [rational cancellation criterion](../UV/TemporalSimpleTest.lean) tests the limiting coefficient, including repeated energies. When the limit vanishes, decay of the remainder is still needed.

#### Relative Wilson chords on flat four-tori

The [relative Wilson chord proposition](../paper/current/UV.tex#L9758) has two conclusions. Both now hold on any fixed full-rank flat four-torus. The bounds can depend on the period lattice. No uniform infinite-volume claim follows.

* **Every finite order.** The [reciprocal frame](../UV/RelativeChordFrame.lean) of a position basis $b_i$ sends $k$ to the physical momentum $q_k$ with $\langle b_i,q_k\rangle=2\pi k_i$. Lean [identifies precisely the periodic momenta](../UV/ChordFlatLattice.lean) and applies the [labelled Wick and Berezin sums](../UV/ChordFinishPattern.lean) on that same dual lattice. With $m,\kappa,\alpha>0$, a fixed photon zero mode, fixed Fourier probes and $\sigma^2=\kappa r^\alpha$, one common depth law with all positive integer inverse moments suffices. A pattern with $c$ charged cycles and $p$ internal photons only needs the moment of order $2\alpha c+2p$. Repeated visits retain the same depth.
* **The unexpanded partition.** The [field-uniform determinant bound](../UV/ChordLog.lean) holds for smooth periodic readouts at every real charge. [Transverse projections](../UV/ChordFlatPhoton.lean) use the actual reciprocal vectors. The [pullback to the period cell](../UV/ChordFlatField.lean) gives their correct phases while preserving physical unit polarizations. The [six derivative bounds](../UV/ChordFlatBounds.lean) have finite Gaussian moments with polynomial loss in inverse depth. For $\alpha=1$, any $\kappa>0$ and the minimizing nonzero-angular ground state, the [partition theorem](../UV/ChordFlatVacuum.lean) proves $Z(0)=1$, $Z(e)>0$ and $C^\infty$ dependence on real $e$. Each finite charge derivative passes through the common radial and Maxwell integral. This does not establish analyticity, an infinite-volume limit or a physical identification with QED.

**Using the general statements in Lean.** For a position basis `b`, use `D := UV.RelativeSoft.ChordFrame.ofBasis b`. The Fourier proofs take `D` where the earlier versions took a proof `hd : 0 < d`. The original spacing is recovered by passing `UV.RelativeSoft.cube hd`. The [periodicity equivalence](../UV/ChordFlatLattice.lean) identifies `D.reciprocal` as the momentum basis for the graph patterns. The [cubic Maxwell theorem](../UV/ChordFinishMaxwell.lean) remains available with its earlier arguments.

### Local normal measurements and volume

In the [local replacement](../paper/current/UV.tex#L25049-L25234), two distant matter loops read a spatially correlated field. They no longer read one common random radius. The [joint theorem](../UV/LocalNormalResult.lean) applies to the onsite hopping model at zero electric charge and to the smeared Dirac bilinear coupled to a sine and a positive scalar quartic. Both use $a=L_*(1+X^2)^{-\delta/3}$ and $\tau=a^2$, with $0<\delta<3/5$ and positive masses. The width has no positive uniform lower bound.

#### One Gaussian field for all the local measurements

The [common process theorem](../UV/LocalNormalSpectrumResult.lean#L21) chooses a single probability space before choosing the slab, region, perturbative order or graph. It supplies a jointly measurable real field $X_t(x)$. For $M>0$ and a real smooth compactly supported packet $h$, put $\Omega(k)=\sqrt{M^2+|k|^2}$ and $\rho(k)=|\widehat h(k)|^2/(2\Omega(k))$. The Fourier transform in $\widehat h$ uses $e^{-i k\cdot x}$. The [proper-time integral](../UV/LocalNormalSpectrumSchwinger.lean) and [Fourier identity](../UV/LocalNormalSpectrumRepresentation.lean#L50) give

$$
 C(t,x)=\int_{\mathbb R^3} e^{i k\cdot x}\rho(k)e^{-\Omega(k)|t|}
                     \frac{d^3k}{(2\pi)^3}.
$$

This includes $t=0$. Plancherel gives $C(0,0)>0$ for every nonzero packet, even if it changes sign. The [positive rescaling](../UV/LocalNormalSpectrumResult.lean#L45) to $C(0,0)=1$ preserves radial symmetry. The time profile $\mathbf 1_{s\le t}\sqrt{2\Omega}\,e^{\Omega(s-t)}$ has norm one and overlap $e^{-\Omega|t-u|}$ with the profile at $u$. Thus all finite space-time covariance matrices are Gram matrices. The [time-reflected matrix](../UV/LocalNormalSpectrumReflection.lean#L43) with entries $C(t_i+t_j,x_i-x_j)$ is also positive semidefinite for $t_i\ge0$. This last statement concerns the free normal two-point function alone. It leaves the counterexamples for general Laplace weights intact.

The [finite laws](../UV/LocalNormalSpectrumLaw.lean#L40) agree with the Gaussian law in the graph calculation, even when readings coincide and the covariance is singular. All products of components used in the connected recursion are integrable. The [onsite and mixed terms](../UV/LocalNormalSpectrumComponents.lean#L58) and [conversion contacts](../UV/LocalNormalSpectrumConversion.lean) can therefore be evaluated on this one field. Both legs of a contact use the same reading. The [rooted volume limit](../UV/LocalNormalSpectrumComponents.lean#L77) and [joint conversion integral](../UV/LocalNormalSpectrumConversion.lean#L64) hold with these actual random variables.

For a bounded cube $D$ with volume $V$, let $C_D$ have [kernel](../UV/LocalNormalSpectrumOperator.lean#L46) $C(0,x-y)$ on real $L^2(D)$. The spectral supremum $L=\sup_k\rho(k)$ is finite since $L\le\|h\|_1^2/(2M)$. Restricting the Fourier analysis operator to the region gives [the norm bound](../UV/LocalNormalSpectrumOperator.lean#L25) $\|C_D\|\le L$. Real Parseval and unit variance give [the trace](../UV/LocalNormalSpectrumCompact.lean#L26) $\operatorname{Tr}C_D=V$. Compactness and a real eigenbasis follow. For $0\le4\epsilon L\le1$ and $\epsilon\ge0$, the [continuum formula](../UV/LocalNormalSpectrumMoment.lean#L48) is

$$
 \log\mathbb E\exp\!\left(\epsilon\int_D X_t(x)^2\,d^3x\right)
 =-\frac12\sum_j\log(1-2\epsilon\lambda_j)\le2\epsilon V .
$$

The eigenvalues $\lambda_j$ can include zeros. The proof identifies projections of the original field, evaluates finite products and justifies the infinite sum by monotone convergence. There is no momentum cutoff. For every $b>0$ and $0<\delta<3/5$, absorb $b(1+u^2)^{5\delta/3}$ into a constant plus $\epsilon u^2$. The [resulting estimate](../UV/LocalNormalSpectrumUniform.lean#L46) is

$$
 0\le\log\mathbb E \exp\!\left(b\int_D (1+X_t(x)^2)^{5\delta/3}\,d^3x\right)
 \le C_b V .
$$

The constant is independent of the time and the region. This controls each time slice in expectation. It gives no estimate of the expectation of a supremum over time.

#### From the free representation to finite regions

**Finite regions at fixed coupling.** The [free representation data](../UV/LocalNormalVacuum.lean) include a dense bounded cylindrical core in Gaussian coordinates, the canonical field and number identities, and a frame for the massive packet covariance. The [packet frame](../UV/LocalNormalSpectrumFrame.lean) and Gaussian law above supply the normal two-point data. The operator identities on the common free core remain hypotheses. On the matter side the construction uses the [onsite particle and hole slots](../UV/LocalNormalPair.lean) or the [smeared spinor anticommutator](../UV/LocalNormalDirac.lean) and the [scalar vacuum law](../UV/LocalNormalPhi.lean). The proof derives the interacting form bound directly. If $C_h$ is the spatial integral of the absolute equal-time normal covariance and $q_0$ is the free form, [Schur and Parseval estimates](../UV/LocalNormalNumber.lean) with the canonical commutator give

$$
\int_D \|X(c)v\|^2\,d^3c
\leq \frac{4 C_h}{M}q_0(v,v)+2V\|v\|^2 .
$$

The [midpoint change of variables](../UV/LocalNormalShear.lean) and [squared heat norms](../UV/LocalNormalHeatScaling.lean) give costs proportional to $a^{-3}$ and $a^{-5}$ for the ordinary and first differentiated hops. The spinor bound costs $a^{-3}$ uniformly in the sine phase. Since $5\delta/3<1$, [absorption](../UV/LocalNormalAbsorb.lean) makes the relative form bound arbitrarily small with remainder $C V\|v\|^2$. This route avoids a separate logarithmic Sobolev inequality. The [quartic](../UV/LocalNormalQuarticPrincipal.lean) stays in the positive principal form with its unsubtracted vacuum expectation. [Form closure and spectral estimates](../UV/LocalNormalPressure.lean) give self-adjoint Hamiltonians bounded below by $-KV$, strictly positive diagonal vacuum transfers, and $|\log Z_D(T)|\le T K V$ for $T\ge0$ and $V\ge1$. The constant can depend on the couplings. The [hopping](../UV/LocalNormalPairLimit.lean) and [Dirac–scalar](../UV/LocalNormalDiracLimit.lean) conclusions require no smallness of those couplings, with $\lambda\ge0$.

**Connected coefficients at fixed order.** The [formal Wick expansion](../UV/LocalNormalOrders.lean) allows arbitrary onsite permutations and arbitrary two-ended lines, including coincident contractions, parallel lines and local powers from the sine expansion. The [spinor](../UV/LocalNormalSpinFourier.lean) and [scalar](../UV/LocalNormalScalarFourier.lean) Fourier formulas retain both endpoint smearings. Within a [matter component](../UV/LocalNormalLayout.lean) the spatial envelopes control a tree of relative displacements. Between components the finite Gaussian cumulant is compared with the law split at the [last merger](../UV/LocalNormalBottleneck.lean). Arbitrary inverse powers in the massive covariance estimate supply an integrable spatial factor on each joining edge. For a measured hop the [midpoint offset](../UV/LocalNormalMidpoints.lean) is paid for by the displacement envelope.

The resulting [rooted bound](../UV/LocalNormalRooted.lean) is absolutely integrable also over ordered slab times. For fixed relative coordinates the [fraction of allowed root translations](../UV/LocalNormalSurface.lean) tends to one. Thus the [limit per volume](../UV/LocalNormalExtensive.lean) equals the rooted integral, including when the only links between matter components come from the normal state. This coefficientwise statement leaves convergence of the full perturbation series and existence of a thermodynamic pressure at fixed coupling open.

### Magnetic conversion in continuous space

The [conversion proposition](../paper/current/UV.tex#L25363-L25479) has two distinct quantifiers. At **every nonnegative coupling**, the Hamiltonian has an invariant vacuum and its joint spectrum satisfies $E\geq|\mathbf P|$. At **each finite order**, the spatially tested connected coefficients are absolutely integrable. The [combined theorem](../UV/MagneticConversionResult.lean) makes both statements for the width $a=L_*(1+X^2)^{-\delta/3}$, with the same transverse polarization data.

**A polarization check.** For a contraction of two magnetic rows with the same momentum $k$ and length $L_*$ the [sum over the two transverse directions](../UV/TransverseBasisMagnetic.lean) gives, apart from the spatial phase and the normal readouts,

$$
 \sum_\lambda Y_{i\lambda}(k)\overline{Y_{j\lambda}(k)}
 = \frac{|k|^2\delta_{ij}-k_i k_j}{2 L_*^2 |k|}\qquad(k\ne 0).
$$

Here $Y_{i\lambda}$ denotes just the coefficient $i(k\times\epsilon_\lambda)_i/(L_*\sqrt{2|k|})$ of the annihilation leg. The trace is $|k|/L_*^2$. At the origin the tensor is extended by zero. Both polarizations still have unit norm. This calculation checks the polarization sum for the actual photon factors at two spatial centers.

**Free data and construction.** The [free coordinates](../UV/MagneticConversionFock.lean) use the usual occupation projections, a dense translation-stable packet core and the one-particle removal identities. Pair removal counts $n_b n_d$ and photon removal counts $n_\gamma$. The [model](../UV/MagneticConversionModel.lean) specifies the compact momentum packets in those slots and the equal-time Gaussian readout. These are representation hypotheses. The proof does not assume an interacting Hamiltonian, its spectral support, a nonzero response, or any cluster estimate. Every free spectral value is a sum of ordinary relativistic particle contributions, including zero rest mass.

For the two independent displacements the spin matrix is $i\sigma_2\sigma_i$. The magnetic row carries $i(p\times\epsilon_\lambda)_i/(L_*\sqrt{2|p|})$ with transverse unit vectors. Lean first [adds the two rows](../UV/MagneticConversionMix.lean) and then closes the graph of $\sqrt{\kappa_{\rm c}}(C+Y)$. This retains the pair–photon cross terms and includes $\kappa_{\rm c}=0$. The finite-particle adjoint tests and the [width estimates](../UV/MagneticConversionNegative.lean) give closability. On the common form domain a [variational inverse](../UV/MagneticConversionHamiltonian.lean) defines the nonnegative self-adjoint operator. Both annihilation channels kill the free vacuum. The [spectral proof](../UV/MagneticConversionCone.lean) localizes the form lower bound on momentum cuts and passes from the inverse powers to the [joint spectral support](../UV/MagneticConversionSpectrum.lean).

**What a probe measures.** The [first and second variations](../UV/MagneticConversionVariation.lean) use the same classical curl on both sides. A pure gradient vanishes. The second derivative includes the contact. In the triplet projection, the two heat factors and the Poisson factor are evaluated at a **single** Gaussian sample. For total spatial momentum $k$ and second slot $l$ the [exact scalar factor](../UV/MagneticConversionProjection.lean) is

$$
\mathbb E\!\left[\exp\{-a|k|-a^2(|k-l|^2+|l|^2)\}\right]>0 .
$$

A matching [pure pair packet](../UV/MagneticConversionMatrixElement.lean) then detects every nonzero compact curl packet at positive coupling. Its current vector has strictly positive total spectral weight supported in the same cone. A positive spectral weight alone does not identify an isolated spectral line.

**Connected coefficients.** The [finite Gaussian law](../UV/MagneticConversionClusterNoise.lean) is evaluated with the massive spatially smeared covariance, unit variance and positive semidefinite finite matrices. The [matrix square-root bound](../UV/MagneticConversionClusterHolder.lean) gives a common Gaussian coupling through rank changes. For each split the cut law is [exactly independent](../UV/MagneticConversionClusterIndependent.lean), so the [mixed cumulant vanishes](../UV/MagneticConversionClusterVanish.lean). The [massive heat estimate](../UV/MagneticConversionClusterRapid.lean) gives arbitrary inverse powers of the separation. Combining the two controls all [relative centers](../UV/MagneticConversionClusterAnchor.lean), uniformly at coincident times. This argument needs no lower bound on the random width.

Each [conversion event](../UV/MagneticConversionClusterContacts.lean) may place a triplet, magnetic row or external test on either side. The two heat incidences are retained separately. Translation of a block yields precisely its [total signed phase](../UV/MagneticConversionClusterTranslation.lean). After the block conservation constraints, the [routing estimate](../UV/MagneticConversionClusterRouting.lean) applies to every injective affine choice of independent spatial momenta. The [joint absolute integral](../UV/MagneticConversionClusterIntegrated.lean) includes every relative center, all independent spatial momenta and the remaining ordered slab times. The [order theorem](../UV/MagneticConversionClusterOrders.lean) includes the one-sided massive and massless propagation factors, Schwartz probes and finite sums over Wick assignments. It applies termwise, so selecting the connected terms requires no cancellation of divergent momentum integrals. This result leaves convergence of the infinite series and Lorentz covariance of the interacting action separate.

### Independent visits and the mass tower

The [mass-tower proposition](../paper/current/UV.tex#L23701-L23811) has [one combined Lean statement](../UV/RelativisticFlightTowerResult.lean). Its conclusions concern three regimes. Electric coefficients are on a finite slab and torus with fixed harmonic connection, at any fixed real hopping. The pressure limit is at zero electric charge. The stationary neutral response uses the zero-electric-charge matter Hamiltonian. Convergence of an infinite series in charge and Lorentz covariance of that response remain separate questions.

**Which normal states enter?** The [spectral data](../UV/RelativisticFlightTowerCollar.lean) are the ordered real radial eigenmodes in each integer angular channel of the stated quartic collar. Their weak form uses the unitary radial coordinate $r^2\psi$, zero endpoints and the potential $2/r^2+j^2/r^8$. The calculation starts in these eigenstate coordinates. The Dirichlet comparison proves $\lambda_{jn}+\lambda_0\ge\pi^2(n+1)^2+j^2$ for the shifted levels. Consequently $w_i=(1+\lambda_i)^{-2}$ is [summable](../UV/RelativisticFlightTowerWeight.lean), including the spin multiplicity. The proof uses the measure with atoms $w_i^2$ and normalized basis vectors $\mathbf 1_i/w_i$. The [matrix identity](../UV/RelativisticFlightTowerIdentity.lean) cancels both weights. The physical operator uses exactly $D_{\sqrt a}U_\ell D_{\sqrt a}$, with the angular selection rule and radial overlap, followed by the spin derivative. A channel of mass $m+\lambda_i$ propagates with rate $\sqrt{(m+\lambda_i)^2+|k|^2}$.

**Independent visits and coincident marks.** The pushforward of $5r^4\,dr$ by $a=r^{1/3}$ is $15a^{14}\,da$. The endpoint and temporal readout is its [mean of the harmonic factor](../UV/RelativisticFlightTowerProfile.lean). Each jump has a fresh visit, with the same height and displacement retained across multiple insertions there. For every integer $l\ge2$, [the integrated single-jump estimate](../UV/RelativisticFlightTowerOdd.lean) after multiplication by $(1+k)^{1+\epsilon}$ is at most $C_l(1+k)^{1+l\epsilon}(1+k)^{-15}$. The [compensated transverse moments](../UV/RelativisticFlightTowerTransverseMoment.lean) and [temporal occupation moments](../UV/RelativisticFlightTowerTemporal.lean) are uniform in the channel. At a heat hop every [directional derivative](../UV/RelativisticFlightTowerHeatVertex.lean) uses unit vectors and a common sampled width. The [unmarked operator](../UV/RelativisticFlightTowerOperator.lean) agrees in both orientations with the one used by the determinant.

**Absolute integration.** A finite [word](../UV/RelativisticFlightTowerWord.lean) admits a common positive exponent by taking the minimum of the gains required by its factors. The [two Hilbert–Schmidt factors](../UV/RelativisticFlightTowerCycle.lean) of a trace, or the [square-summable charged packets](../UV/RelativisticFlightTowerPacket.lean) of an open line, pay for the spatial sum. A [single off-diagonal contact](../UV/RelativisticFlightTowerResolvent.lean) exposes a second, unmarked factor. For each photon the two incidences, including any external tests, are matched exactly once. Integration of the frequency leaves a summable spatial power with exponent $3+2\epsilon$. The [joint bound](../UV/RelativisticFlightTowerIntegrable.lean) and the time-frequency frame retain the counting measure on all internal states. [Division and finite connected subtractions](../UV/RelativisticFlightTowerDivision.lean) use the same strictly positive vacuum product at every order.

**Why the logarithm has a limit.** For one spatial momentum let $K$ be the physical pair operator. A direct estimate proves

$$
0\le\log Z_k(T)\le T^2\sum_i\|K e_i\|^2.
$$

The lower bound is particularly sensitive to the infinite tower. The [exit rows](../UV/RelativisticFlightTowerTraceRow.lean) have summable norms. This permits [determinant reduction](../UV/RelativisticFlightTowerFactor.lean) even when no bounded left inverse to the boundary injection is available. Reflection across half-time gives [a Gram determinant](../UV/RelativisticFlightTowerDoubleSlab.lean) with empty minor one and all remaining minors nonnegative. Hence $Z_k(T)\ge Z_k(T/2)^2$. The [dyadic iteration](../UV/RelativisticFlightTowerJensen.lean) pushes the quadratic short-time error to zero. The [upper bound](../UV/RelativisticFlightTowerLogBound.lean) comes from the nuclear determinant estimate. Continuity and an integrable translated-grid bound yield the [box limit](../UV/RelativisticFlightTowerPressure.lean) $(2\pi)^{-3}\int \log Z_k(T)\,d^3k$ as all three mesh spacings tend to zero, with independent rates.

**Why the neutral bound is a many-body statement.** The inverse of the full two-slot operator has a [complete spectral decomposition](../UV/RelativisticFlightTowerCompactBand.lean). The [total mixing between opposite signs](../UV/RelativisticFlightTowerTotalLeak.lean) is square summable over sites and internal channels. Lean constructs a [joint vacuum](../UV/RelativisticFlightTowerBandEmpty.lean) and a [complete dressed occupation basis](../UV/RelativisticFlightTowerFermi.lean) in the original finite-volume fermionic space. The [charge and momentum calculation](../UV/RelativisticFlightTowerGradeZero.lean) puts the vacuum in the zero sector. The fixed connection cancels on neutral words. For nonzero transferred momentum $P$ there must be at least one particle and one hole, so the [whole response measure](../UV/RelativisticFlightTowerResponse.lean) is supported at excitation values at least $\sqrt{|P|^2+4m^2}$. At zero hopping the [continuum minimum](../UV/RelativisticFlightTowerThreshold.lean) for masses $m_i,m_j$ is exactly $\sqrt{|P|^2+(m_i+m_j)^2}$. No equivalence of global vacua in infinite volume is assumed.

### Dispersive flights at arbitrary pair hopping

The [dressed theorem](../paper/current/UV.tex#L23395-L23404) has two conclusions for the finite slab and torus at arbitrary real pair hopping $g$. At each **finite** electric order the charged and photon variables have a joint absolute estimate, and the constant vacuum coefficient used for division is finite and strictly positive after the common normal average. At **real** electric charge $e$ the Hamiltonian itself has finite strictly positive diagonal vacuum transfer. Lean [combines these conclusions](../UV/RelativisticFlightVacuumDressed.lean) for the scalar and first-derivative spinor hops with the harmonic photon fixed to zero. The verification labels in the uploaded manuscript are historical. The inventory records the current verdicts.

**Reference operator.** A lattice site $k$ has two one-sided slots with rate $E_k=\sqrt{m^2+|p_k|^2}$. [The empty flight](../UV/RelativisticFlightSeaDirected.lean) recovers these signed kernels. The time support of each terminal hop is the slab. Each [pair matrix](../UV/RelativisticFlightSeaSpecies.lean) has the original scalar or spin heat symbol, with its sector angular character. The other corner is its adjoint. Write $U_k,V_k$ for the two directed products of a free inverse and a hop. The vacuum relative to the diagonal empty state is the [Schur product](../UV/RelativisticFlightSeaProduct.lean)

$$
 Z(q)=\prod_k\det(1-U_kV_k).
$$

The time-integrated squared spin bills sum to at most $C B_T(q)$ [over all spatial modes](../UV/RelativisticFlightSeaBound.lean). Consequently $\sum_k|\det(1-U_kV_k)-1|$ converges and $|Z(q)|\le e^{TCB_T(q)}$. The [two-sided block inverse](../UV/RelativisticFlightSeaResolvent.lean) uses the dissipative estimate at $E_k\ge m$ and has a polynomial bound uniform in $k$. No Neumann-series smallness is needed.

**The sign after averaging at zero electric charge.** Products of different modes still see the **same** normal path. For a finite set of sites, [cutting each factor](../UV/RelativisticFlightSeaCut.lean) gives the reflected product of half-slab amplitudes times mixed Gram determinants. [Cauchy–Binet](../UV/RelativisticFlightSeaGram.lean) and [the product argument](../UV/RelativisticFlightSeaTensor.lean) show that the excess over the empty Gram term contributes a nonnegative real number after testing and averaging. The [full product limit](../UV/RelativisticFlightSeaLimit.lean) preserves the inequality. A vanishing diagonal would force every shorter dyadic prefix to vanish against every endpoint test. Those pairings [converge to the original inner product](../UV/RelativisticFlightSeaStrict.lean) on a dense family. This proves strict positivity for a nonzero vector and hence for the [whole prepared trace](../UV/RelativisticFlightSeaDenominator.lean). It does not assign a positive sign to every individual path.

**Marked slots.** At each electric order distribute the marks between an [averaged flight](../UV/RelativisticFlightSeaDirected.lean) and its [translated heat derivative](../UV/RelativisticFlightSeaSlide.lean). Marks on the same flight are taken together before averaging. Jensen's inequality on the independent chord fractions and the spatial Gaussian sum give [squared kernel and outgoing row estimates](../UV/RelativisticFlightSeaRows.lean). These control both repeated contacts and the packets at fixed endpoint times. For a one-contact variation, the off-diagonal Schur identities supply the second kernel and the minus sign. [The determinant derivative](../UV/RelativisticFlightSeaResponse.lean) equals the corresponding integrated trace with its reference determinant.

**Which modes remain.** The [cycle](../UV/RelativisticFlightSeaCycle.lean) and [open-chain](../UV/RelativisticFlightSeaEnds.lean) integrals carry a charged lattice index, its successive reciprocal translates and one independent real time frequency with spin resolution in every gap. The time frame uses $d\nu/(2\pi)$ on the whole frequency line. Exterior propagation retains the true endpoint rates and uses the overlap with the slab for insertions. Cauchy–Schwarz sums the two cut factors at the retained site. [Joint integration](../UV/RelativisticFlightSeaCoefficient.lean) includes the photon labels, the polar history and the preparation. The [final recursion](../UV/RelativisticFlightSeaResult.lean) uses the common vacuum in the quotient, logarithm and finite connected subtractions.

#### The real-charge diagonal transfer

**Matching the action.** The [calibration](../UV/RelativisticFlightVacuumCalibration.lean) keeps the mass, duration and torus spacings fixed. Both hops use $a(r)=r^{1/3}$ and heat lapse $\tau=a^2$. The [Fourier calculation](../UV/RelativisticFlightVacuumColumn.lean) evaluates the zero-electric-charge matrix of the actual spatial Wilson kernel between normalized spin waves. With particle and hole labels $k,m$ it gives $\mathbf 1_{k=-m}\,D_{ij}(r,p_k)$, with precisely the [spin compression](../UV/RelativisticFlightVacuumSymbol.lean) used to build the marked graph channels. The opposite momentum of the hole is essential.

**All lifted jumps.** For each residual occupation and sign $q=\pm1$ let $u$ be its [annihilation amplitude](../UV/RelativisticFlightVacuumCAR.lean) in position, spin and photon coordinates. In the transverse slice define

$$
 D_{q,e,z}u(x)=u(x)-\exp\!\left(iqe\int_0^1 A_{a+|z|}(x+s z)\cdot z\,ds\right)u(x+z).
$$

The [raised chord](../UV/RelativisticFlightVacuumHeight.lean) uses the same photon sample as the heat hop, with transverse factor $\exp[-(a+|z|)|p|]$ at reciprocal momentum $p$. The normal endpoint charge and the Gauss term use $a$. The positive [jump form](../UV/RelativisticFlightVacuumJump.lean) sums $\frac12\int\|D_{q,e,z}u\|^2 j_m(z)\,d^3z$ over residuals and signs, then integrates over the radial coordinate. This includes interference between occupied waves with the same residual. On a compact interior radial interval the [mixed moment estimate](../UV/RelativisticFlightVacuumMixed.lean) gives a [squared difference bound](../UV/RelativisticFlightVacuumQuadratic.lean) of order $|z|^2$ on each trial vector, with no independence assumption on the photon occupation and chord. This power is [integrable under the full massive jump law](../UV/RelativisticFlightVacuumLevy.lean). The [small-jump approximation](../UV/RelativisticFlightVacuumRadial.lean) constructs the form with no residual truncation. At $e=0$, the jump and rest-mass terms recover [the sum of the exact rates](../UV/RelativisticFlightVacuumEnergy.lean) $\sqrt{m^2+|p|^2}$ on finite superpositions.

**Angular and charge sectors.** For creation character $e^{i\ell\theta}$ the physical Fourier index is $j+\ell N_+$, where $N_+$ counts particles and $j$ ranges over all integers. [Creation and its adjoint](../UV/RelativisticFlightVacuumFourier.lean) shift the physical index by $\ell$ and $-\ell$ and preserve $j$. The [centrifugal term](../UV/RelativisticFlightVacuumBarrier.lean) uses the physical index. The [net-zero charge projection](../UV/RelativisticFlightVacuumInvariant.lean) commutes with the full transfer and fixes the initial and evolved vacuum. Intermediate states can contain arbitrarily many pairs.

**Strict positivity.** In each block the [closed Hamiltonian form](../UV/RelativisticFlightVacuumHamiltonian.lean) contains normal motion, rest mass, Maxwell, full instantaneous Gauss energy, the jump form and the signed heat hop. A common shift $B$ makes $H_j+B$ coercive independently of $j,\ell$. With $R_j=(H_j+B)^{-1}$ the [transfer](../UV/RelativisticFlightVacuumEvolution.lean) is $S_j(t)=e^{tB}h_t(R_j)$, where $h_t(s)=e^{-t/s}$ for $s>0$ and $h_t(0)=0$ for $t>0$. At time zero the transfer is the identity. Lean proves [equality of generator graphs](../UV/RelativisticFlightVacuumGenerator.lean), so the strong right derivative at zero is $-H_j$ exactly on its domain. The diagonal equals $e^{tB}\|h_{t/2}(R_j)v\|^2$. A zero diagonal would force the evolved vector to vanish at every dyadic subdivision, contradicting [strong continuity at zero](../UV/RelativisticFlightVacuumHeat.lean) for $v\ne0$.

For a nonzero positive trace-class preparation with columns $v_i$, let $w_{ij}$ denote the [empty matter and photon vector](../UV/RelativisticFlightVacuumEmpty.lean) in angular block $j$ after the radial change of measure. Parseval gives $\sum_j\|w_{ij}\|^2=\|v_i\|^2$. The [double sum](../UV/RelativisticFlightVacuumTrace.lean) converges absolutely and satisfies

$$
 0 < \sum_{i,j}\langle w_{ij}, S_j(T) w_{ij}\rangle
 \le e^{TB}\sum_i\|v_i\|^2 < \infty .
$$

The [column independence proof](../UV/OpticalAngularVacuumIdentified.lean) identifies the same value for any two Hilbert–Schmidt factors of the same density. The finite-order estimates and the real-charge bound do not establish convergence of an infinite electric series or equality of its sum with the Hamiltonian transfer. The proof of positivity does not require that identification.

### Relativistic flights at finite joint order

[Moving-depth bounds](../paper/current/UV.tex#L23206) use the finite slab, the spatial torus, the calibrated depth law and the harmonic photon held at zero. Let $E(p)=\sqrt{m^2+|p|^2}$ with $m>0$. This is the Euclidean transfer rate in oriented carrier time. A reciprocal vector $p$ tests the lifted position on the cover. The jump $z$ ranges over the cover even though the waves are periodic.

**Construction.** In the [heat mixture](../UV/RelativisticFlightJump.lean) put $v=h^{-1/2}$ and $z=v^{-1}Z$, with $Z$ a centered three-dimensional Gaussian of covariance $2I$. The intensity in $v$ is $e^{-(m/v)^2}dv/\sqrt{\pi}$. The [kinetic identity](../UV/RelativisticFlightKinetic.lean) and [characteristic function](../UV/RelativisticFlightLaw.lean) give

$$
\tfrac12\int |1-e^{ip\cdot z}|^2j_m(z)\,dz=E(p)-m,\qquad
e^{-mt}\,\mathbb E e^{ip\cdot X_t}=e^{-tE(p)}.
$$

Independent Poisson samples on successive ranges of $v$ define the [position and the position before a jump](../UV/RelativisticFlightHistory.lean). The two vertical legs of the Wilson line and its straight chord at $a+|z|$ [telescope](../UV/RelativisticFlightFinish.lean) on a pure gauge to the endpoint difference at $a$. The temporal readout stays at $a$.

**Why the small jumps work.** For a transverse component, reflect one Gaussian displacement in the plane orthogonal to the polarization. Its own contribution changes sign and the other phases retain their longitudinal projections. This gives [second moments](../UV/RelativisticFlightSign.lean) and [higher moments](../UV/RelativisticFlightCurrent.lean) by sign averaging. The [mean-square limit](../UV/RelativisticFlightExhaustion.lean) includes the change in the positions of subsequent jumps. The [full covariance norm](../UV/RelativisticFlightFeatureMoments.lean) also satisfies $\int\|F\|^{2n}j_m\le C_n(1+a^{-1})$ for every $n\ge1$. Absolute convergence concerns the completed current. Summing absolute values of the individual small jumps would lose the compensation.

**Two different frequency estimates.** For any finite $h\ge2$, the [magnetic mark](../UV/RelativisticFlightSharp.lean) costs a polynomial in the radial additive bound times $e^{-a_{\min}|p|/2}/(1+|p|)$. For the [temporal mark](../UV/RelativisticFlightMaximal.lean), discrete integration by parts and the conditional increments give $C_{h,T}(1+|p|)M_p(\nu)$, where $M_p$ is the maximal deterministic interval primitive. No derivative of the depth path appears. The [Coulomb sum](../UV/RelativisticFlightCoulombSum.lean) with both factors of $1+|p|$ costs at most $C_V\int_0^T(1+a_t^{-3})\,dt$. In the calibrated model $a_t^{-3}=r_t^{-1}$.

**Scope of the absolute integral.** [The ordered graph construction](../UV/RelativisticFlightGraph.lean) starts a nonempty closed word at a heat vertex and retains its translated spatial sum. The diagonal reference vacuum contributes one. A tested open word starts with a pair of square-summable probes. Any number of marks can share a flight, including repeated occurrences of a jump. [Pairing the ends](../UV/RelativisticFlightJoint.lean) integrates independent photon modes against the common history. [The preparation estimate](../UV/RelativisticFlightPrepared.lean) bounds the absolute integral by a constant times the squared normal preparation norm. Finite signs, products and vacuum subtractions preserve this conclusion. This result at finite joint order requires neither absolute convergence of the infinite hopping series nor an estimate in Fourier variables for the charged times.

### Real charge at fluctuating depth

The [angular bound](../UV/ChordAngular.lean) controls the entire three-sphere by $64\pi^4/(1+s\lVert k\rVert)$. The proof rotates one coordinate to the direction of the momentum and integrates a product of four Cauchy kernels. It includes zero momentum and zero radius.

Three results now use the [same source](../UV/CriticalWilsonModel.lean). On a fixed Euclidean period cell of volume $V$, write $\sigma^2=r^\alpha$, $p=d-1$, $A_j=2|j|/p$ and $B_V=V/(32\pi^2m^2)$. The mass $m$ and exponent $\alpha$ are positive. The [radial data](../UV/CriticalWilsonRadial.lean) are the normalized positive angular ODE mode with $d>1$, $j\ne0$ and zero tip trace. The depth law is $|u(r)|^2\,dr$ on $(0,1]$. A single free transverse Maxwell field has the constant mode fixed. Its harmonic continuation at the same $r$ supplies every straight chord.

| Regime | Conclusion for the integrated source and all finite mixed probe derivatives |
| --- | --- |
| $p>3\alpha$, or $p=3\alpha$ and $B_V<A_j$ | [Smooth in real electric charge](../UV/CriticalWilsonResults.lean) |
| $p=3\alpha$ and $B_V=A_j$ | [Two continuous charge derivatives](../UV/CriticalWilsonRegular.lean) for every $\alpha>0$, and all orders if $\alpha>6/7$ |
| Matched, $\alpha=6/7$ | [Expansion at zero](../UV/CriticalWilsonAtZero.lean) through every finite order |
| Matched, $0<\alpha<6/7$ | The expansion holds for $N<4(d+1)/(6-7\alpha)$ |
| Matched, $\alpha>6/11$ | A third ordinary derivative at zero, also for the [quotient](../UV/CriticalWilsonOrdinary.lean) |

**What is differentiated.** [Before translation](../UV/CriticalWilsonShifted.lean), multiply the determinant by a finite minor of massive inverse entries tested on arbitrary $L^2$ spinors and the exponential of a linear Maxwell probe. The shift acts on the boundary field before readout. The probe sees the undamped field. [Smooth periodic test functions](../UV/CriticalWilsonSmoothTest.lean) have rapidly decaying standing-wave coefficients, and [zero divergence](../UV/CriticalWilsonSolenoidal.lean) gives transversality. The unit axes and the actual reciprocal vectors of the locked cell enter both calculations. For a mean-zero shift $h$, the [density](../UV/CriticalWilsonCameron.lean) in the real spectral convention is

$$
\exp\left(\sum_{k\ne0}|k|^2\langle h_k,A_k\rangle
-\tfrac12\sum_{k\ne0}|k|^2\|h_k\|^2\right).
$$

[Changing variables](../UV/CriticalWilsonTranslation.lean) also subtracts $h$ in the linear probe. [Mixed derivatives](../UV/CriticalWilsonInterchange.lean) commute in either order with the indicated charge derivatives at arbitrary real amplitudes. The unshifted vacuum is [continuous and at least one](../UV/CriticalWilsonPartition.lean). Division takes place once, after both integrations.

**Why the equality case works.** At $B_V=A_j$ the leading determinant bound cancels the exponential suppression of the ground density. The resulting $O(r^d)$ bound by itself says too little about derivatives. A [chiral estimate](../UV/CriticalWilsonBounded.lean) and the [inverse minor estimates](../UV/CriticalWilsonSource.lean) control the first two derivatives. The [integrated bounds](../UV/CriticalWilsonRadialPower.lean) hold with each exponent $z<\alpha-1$, so one may choose $z>-1$. Higher orders use a [Fourier tail estimate](../UV/CriticalWilsonRank.lean) obtained by translating the input endpoint. A [column determinant bound](../UV/CriticalWilsonColumns.lean) detects the trace lost to the logarithm. [Uniform estimates on a mesh](../UV/CriticalWilsonUniformNet.lean) and [compression](../UV/CriticalWilsonGradientRoom.lean) give arbitrarily large polynomial savings on $|e|\le K r^\lambda$ if $\lambda\ge0$ and $7\alpha-6+4\lambda>0$. In particular $\lambda=0$ is available above $6/7$. The polynomial estimates suffice for these named conclusions. The [sharper exponential estimate](../UV/CriticalWilsonExponentialWindow.lean) in display 221 is also checked. For $\alpha\le2$ the exponent is $\min(3\alpha,7\alpha-6+4\lambda)/3$, including $1/3$ at $\alpha=1,\lambda=0$.

**At the origin.** For $\lambda>0$ satisfying the strict inequality, [split the integral](../UV/CriticalWilsonOrigin.lean) at $r=|e|^{1/\lambda}$. With $F$ the unnormalized averaged radial density, the result for either sign of $e$ is

$$
\int_0^1 F(r,e)\,dr=\sum_{k=0}^N c_k e^k+
O\left(|e|^{N+1}+|e|^{(d+1)/\lambda}\right),
\qquad c_k=\frac{1}{k!}\int_0^1\partial_e^kF(r,0)\,dr.
$$

The [choice of split](../UV/CriticalWilsonThird.lean) gives the strict order range in the table. Applying the argument to the second derivative itself gives the third derivative when $\alpha>6/11$. The two thresholds are sufficient. The argument gives no failure theorem below them and asserts no convergence of the infinite series.

**Which coefficients.** [Finite spin sections](../UV/CriticalWilsonGraphPacket.lean) retain the signed paths, contacts and open endpoints. The [Wick contractions](../UV/CriticalWilsonGraphSeries.lean) first exhaust the transverse modes, then the charged modes and then integrate the common radial density. [Absolute convergence](../UV/CriticalWilsonGraphAbsolute.lean) controls each original labelled pattern with the free determinant included exactly once. For fixed external Fourier legs, [the coefficient identity](../UV/CriticalWilsonAtZero.lean) holds with the Taylor factorial. For smooth tests the [external Fourier limit](../UV/CriticalWilsonSmeared.lean) gives the coefficients. At nonzero amplitudes the [probe exponential](../UV/CriticalWilsonOriginal.lean) is expanded separately at each electric order. [Triangular division](../UV/CriticalWilsonQuotient.lean) gives the normalized coefficients.

#### A joint limit for the Wilson coefficients

Fix an electric order $n$. Let $q$ index charged modes with their spin components and let $S$ index the symmetric transverse projection. In the [finite Wick polynomial](../UV/CriticalWilsonGraphPacket.lean), keep the free determinant, the open minor and all contacts. For a finite Fourier insertion $J$, write $C_{q,S,n}(J)$ for the integral of this polynomial against the original radial density. The [joint limit](../UV/CriticalWilsonJointIntegrated.lean) gives

$$
\lim_{(q,S)}C_{q,S,n}(J)
 = \frac{1}{n!}\int_0^1\int
    |u(r)|^2\partial_e^n D_{v,w}(r,X,0)\,J(X)\,d\mu(X)\,dr.
$$

Here $D_{v,w}$ is the determinant with the tested open minor, evaluated on the *same* Maxwell sample $X$ as the insertion. The limit is directed by inclusion in each coordinate. It agrees with the iterated limit above. The [stronger sample statement](../UV/CriticalWilsonJointLimit.lean) gives convergence in $L^1(dr\,d\mu)$ before taking the Maxwell mean for any fixed square-integrable insertion.

**Why the limits commute.** A crude exponential bound at small $r$ can lose the very margin needed at matching. The [finite determinant comparison](../UV/CriticalWilsonJointPerturb.lean) and [Cauchy estimate](../UV/CriticalWilsonJointCircle.lean) retain the true free determinant $D_0(r)$. For a fixed order the [uniform absolute bound](../UV/CriticalWilsonJointEnvelope.lean) has the form

$$
C_{n,v,w}|u(r)|^2D_0(r)\,r^{-3\alpha n-12n^2}
    H(X)^{n^2}|J(X)|.
$$

The [radial factor](../UV/CriticalWilsonJointWeight.lean) is integrable for $p=d-1>2\alpha$ under the radial ground-state hypotheses above. Here $H$ is one plus the weighted sum of absolute Gaussian coordinates. [Finite Jensen estimates](../UV/CriticalWilsonJointSignal.lean) give every exponential moment of $H$. These two bounds justify the limit by domination. The weaker inequality $p>2\alpha$ concerns coefficient integrals at zero. The partition, ordinary differentiability and asymptotic remainder claims use their own hypotheses in the table.

**Normalizing finite calculations.** Write $V_{q,S}$ for the vacuum series in the very same sections. Its [constant term](../UV/CriticalWilsonJointVacuum.lean) is real and at least one. Both series are integrated before division. For $R=C/V$, the recursion

$$
R_n=\frac{C_n-\sum_{j=0}^{n-1}R_jV_{n-j}}{V_0}
$$

involves finitely many products, so the [normalized coefficients](../UV/CriticalWilsonJointDivision.lean) converge with both numerator and denominator varying. A smooth shift or linear probe at nonzero amplitude also permits independent finite sets of external modes and powers of the probe exponential. The [mixed-source theorem](../UV/CriticalWilsonJointIdentification.lean) gives a single joint limit in all four finite sets. Those powers expand the external source. The electric order $n$ stays fixed throughout.

#### Optical logarithm

The [optical logarithm proposition](../paper/current/UV.tex#L28355-L28446) gives an obstruction. Suppose one analytic matrix covariance generates both the open particles and the parity-even determinant, with minimal coupling on the same sector plane. A normalized rank-$r$ signed mass pole contributes $r$ orthogonal charge-one pair channels. If the inclusive physical cut contains them above threshold, is nonnegative elsewhere and has the same almost-everywhere nonzero shell readout, the bare transverse response diverges. A single such charged particle is enough. The inclusivity condition has to be checked for a proposed completion.

**From the matrix to the phase.** The [trace logarithm](../UV/ParityAnalyticTrace.lean) counts eigenvalues with algebraic multiplicity, even when roots merge. Its local analytic branches use the nonvanishing determinant and the strict matrix sign. With the [fourth-quadrant root](../UV/ParityAnalyticBranch.lean) $z=-i\sqrt{x}$, the two traces are adjoints on $x>0$. The imaginary part of their half-sum $\Psi$ is bounded in the upper half-plane. The proof [maps a disc to a half-plane](../UV/ParityAnalyticLine.lean), takes a common subsequence of horizontal primitives and uses differentiability almost everywhere of the Lipschitz limit to get [vertical limits](../UV/ParityAnalyticFatou.lean). The resulting [phase](../UV/ParityAnalyticSpectral.lean) $b(v)=-2\operatorname{Im}\Psi(-v+i0)/\pi$ vanishes on $v<0$ and has $|b|\le N$. The Poisson formula and analytic uniqueness give the [anchored identity](../UV/ParityAnalyticDispersion.lean)

$$
\Psi(x)-\Psi(a)=\frac12\int_0^\infty b(v)
  \left(\frac1{x+v}-\frac1{a+v}\right)\,dv,\qquad a>0.
$$

This fixes the additive real constant. The difference is absolutely integrable. No common eigenbasis of the flavor matrices is needed.

**Differentiating the determinant.** The [spectral calculation](../UV/ParityAnalyticFiniteSpectrum.lean) gives the signed heat representation on finite Hermitian sections with nonzero eigenvalues. On every compact positive heat interval the [mixed derivative](../UV/ParityAnalyticDiracSource.lean) of the integrated, zero-background-relative trace has an exact sum over Fourier pairs $k,k+Q$. The [operator calculation](../UV/ParityAnalyticHessian.lean) differentiates the minimally gauged square itself. It produces both the ordered pair and the direct contact. The latter has both orders of the two connection matrices. For a unit vector $u$ transverse to $Q$, the separated spin trace is $4((2u\cdot k)^2+|Q|^2)$. Each pair coefficient [stabilizes as soon as both modes are present](../UV/ParityAnalyticSection.lean).

The [momentum integration](../UV/ParityAnalyticCoefficient.lean) is absolute at each $t>0$. With $X=|Q|^2>0$, its trace is $16\pi^2X\int_0^1h e^{-thX}\,ds$ where $h=s(1-s)$. Dividing by $2(2\pi)^4 X$ and restoring $\int b(v)e^{-tv}\,dv$ yields the [bare coefficient](../UV/ParityAnalyticDeterminant.lean) integrated from $\epsilon$ to infinity. Only a difference of responses at two transfers has been continued through the common endpoint. Its [upper-rim limit](../UV/ParityAnalyticOptical.lean) gives the physical density $\int_0^1 h b(hS)\,ds/(2\pi^2)$ before the common shell norm squared. No finite value is assigned to either bare response.

**What the lower bound says.** The [sharp shell average](../UV/ParityAnalyticSharpAverage.lean) has a uniform error for arbitrary positive lower endpoints. The [rank bound](../UV/ParityAnalyticSharpLower.lean) forces $\int_{v_*}^R b(v)\,dv/v\ge r\log(R/v_*)-O(1)$. The [source theorem](../UV/ParityAnalyticObstruction.lean) gives

$$
\Pi_X(\epsilon)\ \ge\ \frac{r}{12\pi^2}\log\frac{1}{4m^2\epsilon}-C,
\qquad
|\Pi_X(\epsilon)|\ \le\ \frac{N}{2\pi^2}\log\frac1\epsilon+|\Pi_X(1)|
$$

for all sufficiently small positive $\epsilon$. The lower coefficient is a bound, with no assertion of an exact asymptotic slope. At a fixed spacelike readout the response is multiplied by its squared norm. A zero there gives zero. This is a perturbative determinant result for the specified common covariance, and leaves the status of other interaction laws open.

#### Zero modes of the normal transfer

The [variation formulas](../paper/current/UV.tex#L14655-L14697) require care even at finite resolution. At $M=0$ the nonnegative scalar path $L(u)=u^2$ is differentiable, while [its square root](../UV/VariationFinish.lean) equals $|u|$ and fails to be differentiable at zero. For $r>0$ the transfer $x\mapsto e^{-r\sqrt{x}}$ has [no finite right derivative](../UV/VariationFinishFinite.lean) at zero. Thus one cannot fill in the coincident divided difference by a finite derivative there. The positive-gap finite matrix formulas and the stated bound $1/(2a_0)$ hold. In a continuum application one must also justify the common domain, differentiation and endpoints. Both affected equation entries remain partial. These obstructions concern the unrestricted interpretation of those formulas and are separate from the two disproved named statements.

### Ten additional named results

The table links the current source to the main Lean declarations. Eight entries were previously partial. The represented curvature theorem and the stationary reference spinor corollary were pending. The [proof ledger](../verification-expanded.json) lists the supporting lemmas for each entry.

| Current manuscript | Conclusion and scope |
| --- | --- |
| [Wilson derivatives](../paper/current/UV.tex#L5132) | At $g=1$ the relative partition and normalized charged and photon correlations are smooth for real $e$. The [derivative formula](../UV/WilsonSmoothTaylor.lean) gives $n!$ times the bare coefficient, including the reciprocal vacuum terms. |
| [Induced curvature source](../paper/current/UV.tex#L5455) | The [represented chart](../UV/WilsonSmoothMeasure.lean) gives that same positive finite-volume partition with one source-independent free normalization. The [two graph estimates](../UV/WilsonSmoothOrders.lean) apply at fixed visit and photon orders and at fixed electromagnetic order with $g=1$. |
| [Thermal mixture](../paper/current/UV.tex#L18697) | A [measurable spectral choice](../UV/CuspFinishBorel.lean) and the [uniform energy comparison](../UV/CuspFinishLower.lean) give a [positive Gibbs state](../UV/CuspFinish.lean) with the stated photon weights when $\beta Dg^2<A_*$ at fixed volume. The boundary density is bounded near zero by $Cr^4\exp(-A_*/r^3)$. |
| [Closed neutral return](../paper/current/UV.tex#L19290) | A [smooth transverse mode](../UV/ClosedFinishResult.lean) detects a divergent connected two-insertion coefficient at $g^2e^{26}$. The bare vacuum logarithm diverges at $g^2e^{20}$. These orders need not be minimal. |
| [Angular metric selection](../paper/current/UV.tex#L19589) | With the same volume, Gauss projection and single-leg energies, [two metrics](../UV/SelectionFinish.lean) give different [one-hop responses](../UV/SelectionFinishAmplitude.lean). The pair energy $2q^2/r^8$ gives all electric moments. For $2q^2$ the first divergence occurs at order twenty. |
| [All hopping orders in the comparison](../paper/current/UV.tex#L19755) | At $0<\lvert g\rvert<M$ the [Dyson sum](../UV/ClosedFinishSeries.lean) is finite for $u=e^2\ge0$. After the [nine right derivatives](../UV/ClosedFinishRight.lean), the [remainder](../UV/ClosedFinishResummed.lean) is asymptotic to $D_{g,T}u^{10}\log(1/u)/9!$. |
| [Interacting neutral threshold](../paper/current/UV.tex#L23326) | At $e=0$ the [scalar and spinor models](../UV/RadFinish.lean) have a neutral ground state at zero momentum. For $P\ne0$ the matter threshold is at least $\sqrt{\lVert P\rVert^2+4m^2}$. This also bounds the current spectral support. Adding free photons preserves the forward cone. |
| [Gauged graphs on the torus](../paper/current/UV.tex#L43440) | With the harmonic modes omitted and common exponential readout, the [Fourier derivatives](../UV/CTPreparedTorus.lean) stabilize at each finite order. The [original photon denominators and phases](../UV/CTTorusSewPhysical.lean) give the same graph. The stabilized integrals converge absolutely in all independent loop variables, including graphs with [charged endpoints](../UV/CTOpenInverse.lean). |
| [Continuum soft factors](../paper/current/UV.tex#L43599) | At fixed width and zero temperature the [joint graph integral](../UV/CTObservedGraph.lean) is absolute for complete vacuum and photon graphs without an internal photon bridge. Each external transverse mark supplies $\min(1,\sqrt{\nu^2+\lVert p\rVert^2})$ with a [uniform bound](../UV/CTObservedUniform.lean) for varying readouts. |
| [Shared-depth spinor](../paper/current/UV.tex#L44131) | At any finite real velocity the [fixed-depth bound](../UV/SpinDepthSpectrum.lean) holds for every $r>0$. On $0<r\le1$ the [joint integral](../UV/CTReferenceSpin.lean) costs at most $Lr^{-N}$ per graph. One common depth with all inverse moments suffices, including for fixed charged endpoints. |

**How to read the hypotheses.** The [normal form](../UV/RadFinishCollar.lean) for the threshold theorem is the closed quartic form in sine and full angular Fourier coordinates after $u=r^2\psi$. Its dense domain and defining norm are input. Lean derives compactness and the [interacting spectral comparison](../UV/RadFinishBlocked.lean). The current conclusion concerns spectral support and imposes no coincident-time norm estimate. The seam results concern the specified time-ordered slab and its Gauss-reduced amplitudes. Their finite-order divergences coexist with finite real-coupling values.

The graph results use the [onsite filled preparation](../UV/CTRootedSea.lean) and [free inverse](../UV/CTRootedVacuum.lean) in the gauged hopping model. The continuum proof uses finite Fourier contacts with the specified temporal primitive and radial readouts. The [field identities](../UV/CTRootedRadialLine.lean) extract the relevant scalar and transverse factors. The [open inverse expansion](../UV/CTGaugeSewJets.lean) retains the endpoint phases. The [incidence calculation](../UV/CTRootedMarks.lean) counts both ends of each internal photon, including self-edges. These proofs concern finite-order derivatives. They leave the construction of a continuum determinant on arbitrary backgrounds and the convergence of the full electric series separate.

### Previous seven named results

Each row links a manuscript statement to its final proof or construction. The named ledger also lists the supporting results.

| Statement | What Lean proves and where to start |
| --- | --- |
| [Wilson electromagnetic orders](../paper/current/UV.tex#L4977) | [Absolute graph sums](../UV/WilsonFinishOrders.lean) at $g=1$ with external ports. The shared length average precedes absolute values. The [displaced pairing](../UV/WilsonFinishMixed.lean) keeps the other measured kernels at those same lengths. |
| [Thermal pair and photon weights](../paper/current/UV.tex#L18541) | The [Gibbs spectrum](../UV/ThermalPairCubeSpectrum.lean) has the normalized sum rules and strict nonzero-coupling excess. [Labelled matchings](../UV/PairSourceMatchTimed.lean), [conservation](../UV/PairConservation.lean), [time integrals](../UV/PairGraphSewing.lean) and the [proper graph selection](../UV/PairProperOrders.lean) give absolute bare sums and the uniform quadratic soft bound. |
| [Neutral one-hop obstruction](../paper/current/UV.tex#L18985) | In the [free sector coordinates](../UV/NeutralPairBlocks.lean) the Wilson column yields finite coefficients through $e^{18}$ and a divergent absolute coefficient at $e^{20}$. The [form derivative](../UV/NeutralPairMatrix.lean) gives both the original matrix element and its vacuum ratio. |
| [Logarithm at the neutral tip](../paper/current/UV.tex#L19198) | The [three limits](../UV/TipFinishLog.lean) have the same positive $D/9!$ coefficient of $u^{10}\log(1/u)$, with $u=e^2$. The slab multiplies it by $(1-e^{-2mT})/(2m)$ and the stationary reduced resolvent by $1/(2m)$. |
| [Displacement of the low photon poles](../paper/current/UV.tex#L25553) | The [normal spectral transform](../UV/MagneticFiberTransform.lean) and [uniform row bound](../UV/MagneticFiberRows.lean) give a [positive lower bound](../UV/MagneticFiberSpeed.lean) on the essential limit inferior of the fractional speed shift for either branch. The bound holds on the entire closure of the normalized form values. The global conversion Hamiltonian and its source coefficients have a separate entry. |
| [Shared-depth electric vacuum](../paper/current/UV.tex#L43362) | For $2\lvert g\rvert<m$ and a positive exponential moment of $1/r^3$, the [Maxwell–Coulomb integral](../UV/ThermalFinishComplete.lean) is finite and positive at every real charge. The finite-order estimates use the displayed autocorrelation switch, with one normalization after depth averaging. |
| [Rigid-source threshold and atom](../paper/current/UV.tex#L44513) | The [unshifted Bose form](../UV/RigidFinishForm.lean) gives the [charged spectral threshold and density](../UV/RigidFinishEndpoint.lean) in real exponential-vector coordinates. The [strong heat solution](../UV/RigidFinishUniqueness.lean) is unique. For a moving, coupled charge the vacuum probe has a continuous edge. In the rest or decoupled case it has a unit atom. |

The results include convergence, divergence and quantitative spectral constraints under distinct assumptions. They preserve the oriented sector plane, its unit vectors and the vectorial pole prescription. They do not imply unconditional ultraviolet finiteness.

### Optical volume and the pair response

**[Volume growth with one common radius](../paper/current/UV.tex#L22579).** Take a cubic torus of volume $V=L^3$, positive mass, slab duration and heat parameters, and a nonzero optical hop. Set $s=(3+b)\alpha/2<2$. Use the neutral radial ground preparation and the onsite matter vacuum. For any fixed positive finite spin multiplicity, Lean proves

$$
c_T V^{2/(2-s)}\leq\log Z_V(T)\leq C_T V^{2/(2-s)}
$$

for sufficiently large cubes. This is the vacuum amplitude relative to zero hopping at zero electric charge. For the derivative spinor with $\alpha=2/3$, the exponent is three. At every fixed $\epsilon>0$, the normalized probability of staying above $\epsilon$ for the entire slab tends to zero. The radius remains positive almost surely at every finite volume.

1. A [smooth trial vector](../UV/OpticalAnnulusTrial.lean) in the actual Friedrichs domain has squared norm proportional to $\delta^5$ and energy proportional to $\delta^3$. [Reversibility and doubling](../UV/OpticalAnnulusGrid.lean) give a confinement bound on the stationary grids. [Continuity](../UV/OpticalAnnulusLaw.lean) gives the prepared path probability lower bound $b_0\delta^5 e^{-C/\delta^2}$ for small $\delta$. The inverse-square exponential moment comes from the [same law](../UV/ContinueSeamHardyLimit.lean).
2. The [finite Fock calculation](../UV/OpticalVacuumTensor.lean) and its [uniqueness proof](../UV/OpticalVacuumUniqueness.lean) identify the evolution with empty, particle, hole and double states on one history. The [cutoff limit](../UV/OpticalPreparedVolume.lean) passes through the prepared integral, including integrals restricted to events. The theorems `common_volume` and `derivative_spin_volume` give the large-volume conclusions.

**[Covariant pair cut and bare two-source response](../paper/current/UV.tex#L24858).** For $m,\ell>0$, the on-shell current is conserved and the pair cut starts at $4m^2$. The weighted tail $\int\rho_{\rm pair}(s)\,ds/s$ is finite. At order two, a kinetic insertion at either vacuum end vanishes, as does the vacuum expectation of a single dressing contact. The [continuum block calculation](../UV/PairCurvatureContinuum.lean) identifies the surviving free two-particle matrix elements with the spin integrals. The [Fourier calculation](../UV/PairCurvaturePhotonModes.lean) differentiates the external probes at arbitrary insertion origins and removes the momentum and time cutoffs together. The response is finite at each fixed $Q=(\omega,\mathbf P)$ and is $O(\|Q\|^2)$ at zero. The proof concerns the bare second-order coefficient. Higher electric orders and a resummed magnetic evolution would need separate arguments.

**[Chiral identification](../paper/current/UV.tex#L21836).** The [polarized CAR calculation](../UV/OmegaPolarizedTransfer.lean) uses the dual on the filled slot. Its [Hilbert-space unitary](../UV/OmegaFockIdentification.lean) transports the vacuum and charged fields. The [ordered transfer](../UV/OmegaChiralAction.lean) gives identical normalized sources wherever the reference limit exists with nonzero vacuum. Each signed contraction has the same weight after transport. This transfers an absolute estimate with the same constant. The [conserved-sector optical estimate](#joint-optical-bounds-in-every-conserved-angular-sector) is now proved. The [angular-changing extension](#angular-transitions-through-zero) is also proved. Both estimates now apply to the [retained physical block](#the-physical-electromagnetic-quotient).

### Joint optical bounds in every conserved angular sector

The [calibrated joint theorem](../paper/current/UV.tex#L21237-L21258) keeps a finite torus and a finite slab. It treats the scalar heat hop and its spatial Dirac derivative, with $b=0,1$ respectively. In both cases the real hopping strength can be arbitrarily large and finite. The graph bound requires

$$
  \tau(r)=\kappa r^\alpha,\qquad a(r)=a r^\gamma,\qquad
  0<\gamma\le\alpha/2,\qquad (3+2b)\alpha/2<2.
$$

The [exponents](../UV/OpticalEndpointExponents.lean) include $(\alpha,\gamma)=(1,1/2)$ for the scalar and $(2/3,1/3)$ for the derivative spinor. The potentially singular quantity on a common radial history is

$$
 B=\int_0^T \left(1+r_t^{-(3+2b)\alpha/2}
                     +r_t^{-b\alpha}+r_t^{-\gamma}\right)\,dt.
$$

**What is integrated.** The [charged-word rules](../UV/OpticalEndpointWordRules.lean) generate retained spatial hops, additional visits, charged endpoint tests, pinned phases and inverse segments. The [graph rules](../UV/OpticalEndpointGraphs.lean) combine open chains, vacuum factors, probes and closed traces before averaging over the shared variables. Independent continuous Fourier frequencies run over the whole line. Each spatial sum runs over the full reciprocal lattice with the prescribed photon zero mode removed. A photon label occurs exactly once in each orientation, including a self-contraction at one contact. Real chord parameters, orientations, finite spin contractions and bounded conservation indicators are allowed. The [actual Wilson derivatives](../UV/OpticalEndpointPhysical.lean) are taken at the translated momentum with unit spatial directions. The [two readout identities](../UV/OpticalEndpointReadings.lean) give the Maxwell and Gauss factors at different times. The scalar potential enters by an integrated phase on the sampled path.

**Exact hopping.** A [convergent time evolution](../UV/OpticalEndpointIncoming.lean) gives two solutions satisfying the complementary vacuum boundary conditions. The [conserved pairing](../UV/OpticalEndpointOutgoing.lean) and [flux estimates](../UV/OpticalEndpointSew.lean) give the jump and a [pointwise bound](../UV/OpticalEndpointKernel.lean) by $1+\int_0^T |V(t)|^2dt/(4m)$ for each slot of the inverse. The [Clifford frame](../UV/OpticalEndpointFrame.lean) uses a unit direction even at zero spatial momentum. The [four-slot inverse](../UV/OpticalEndpointSpinGreen.lean) has the full identity jump. The [generator](../UV/OpticalEndpointSpinMask.lean) has the required hopping sign, and [constant rephasing](../UV/OpticalEndpointRotation.lean) preserves the determinant. Starting from the [finite occupation equations](../UV/OpticalEndpointFock.lean), the [relative vacuum product](../UV/OpticalEndpointProduct.lean) converges absolutely in the spatial modes and costs at most $\exp(CB)$.

**Independent carrier frequencies.** At a closed trace, Fourier transformation precedes taking the absolute value. [Parseval](../UV/OpticalEndpointFourier.lean) sews the two end times exactly. Cauchy–Schwarz bounds the integral in that one frequency by the two time norms. A separate retained hop pays the spatial sum. When only one contact is marked, [the diagonal spin terms vanish](../UV/OpticalEndpointMarked.lean). The two remaining entries [supply an extra hop](../UV/OpticalEndpointSplice.lean) and [recover the original trace](../UV/OpticalEndpointRestore.lean) after integration. An open chain instead uses [two shifted square-summable profiles](../UV/OpticalEndpointPacket.lean).

**An alternative to the maximal Fourier estimate.** For each transverse end the derivative power $r^{\alpha/2}$ pays the squared photon norm because $r^{\alpha/2}\le r^\gamma$. For each scalar end [Plancherel and the lattice sum](../UV/OpticalEndpointCoulomb.lean) give a bound by a constant times $B$ for the squared norm. The proof keeps two separate positive integrals of products of squared ends, one per orientation. Each may use its own split times. The [two-sided estimate](../UV/OpticalEndpointChannels.lean) and [independent integrations](../UV/OpticalEndpointCertificate.lean) bound all the paired photons by a polynomial in $1+B$. This avoids interchanging a supremum over intervals with the frequency integral. Neither a maximal Fourier theorem nor an inverse power of the minimum radius is needed.

**Endpoint and normalization checks.** The [heat form estimate](../UV/OpticalEndpointEnergy.lean) and [truncated step estimate](../UV/OpticalEndpointTilt.lean) pass through the [actual radial grids](../UV/OpticalEndpointChainRule.lean) to [continuous paths](../UV/OpticalEndpointMoment.lean). They control $(1+B)^n\exp(CB)$ between [arbitrary radial $L^2$ vectors](../UV/OpticalEndpointLift.lean). In the unitary radial coordinate the endpoints are divided by $r^2$ times the normalized profile. At integer $j$, the extra factor $\exp(-j^2\int_0^T r_t^{-8}\,dt)$ is at most one. Thus the [joint numerator](../UV/OpticalEndpointSectors.lean) is bounded by $C_\Gamma\|v\|_2\|w\|_2$ uniformly in $j$, including zero. The same proof integrates the absolute values over counting measure in $j$ for square-summable endpoint families.

[Individual contractions](../UV/OpticalEndpointCoefficient.lean) contain no premise that their joint integrals converge. [Finite division and connected subtraction](../UV/OpticalEndpointConnected.lean) use the chosen vacuum's nonzero constant term. The [neutral ground preparation](../UV/OpticalEndpointNormalization.lean) supplies an explicit nonzero example. This establishes a bare bound at each finite electric order. The time-dependent angular extension is proved below. The [real-charge diagonal](#the-real-charge-vacuum-in-angular-sectors) is proved separately for the calibrated conserved sectors. Convergence of the infinite electric series remains a separate question.

### Angular transitions through zero

In the [shifting corollary](../paper/current/UV.tex#L21386-L21399), all loops see the same polar trajectory. A crossing of the neutral sector need not suppress the contribution. The proof never divides by an angular charge.

**The common angle.** A [continuous Gaussian path](../UV/OpticalEndpointCircleRead.lean) runs on the clock $A_t=\int_0^t r_u^{-8}\,du$, with variance $2$ per unit of clock time. The path is anchored at a Haar distributed final angle. The [joint characteristic function](../UV/OpticalEndpointCircleSchedule.lean) for intervals with disjoint interiors is

$$
 \mathbb E\!\left[\prod_i e^{i j_i(\Theta_{t_i}-\Theta_{s_i})}\,\middle|\,r\right]
 =\prod_i e^{-j_i^2(A_{t_i}-A_{s_i})}.
$$

At each hop [multiplication by a character](../UV/OpticalEndpointCircleTwist.lean) adds its integer to the current angular mode. The adjoint has the opposite integer. Overlapping loops share the angle, so coincident factors combine before averaging. The [scalar and spinor inverses](../UV/OpticalEndpointCircleSharedInverse.lean), the split Fourier ends, and the full vacuum product all read that path. At fixed radial history, Haar translation and Cauchy–Schwarz bound the absolute endpoint integral by the product of the two angular section norms. Their radial norms give [the requested weighted bound](../UV/OpticalEndpointCircleWeighted.lean) in $r^4\,dr\,d\theta/(2\pi)$, with [exact ground conjugation](../UV/OpticalEndpointCircleCoordinates.lean).

**Why the vacuum is strictly positive.** A complex determinant on one trajectory need not be positive. Lean [cuts the radial process](../UV/OpticalEndpointCircleBisection.lean) and [the angular path](../UV/OpticalEndpointCircleSplit.lean) at half time. The two outward histories have [conditionally independent, identical laws](../UV/OpticalEndpointCircleSharing.lean) given their common polar point. Each term of the [finite occupation expansion](../UV/OpticalEndpointCircleExpansion.lean) therefore integrates to a square. Keeping only the vacuum at the cut supplies a lower bound that [survives the lattice limit](../UV/OpticalEndpointCircleDyadicNull.lean). A zero diagonal would force every half-time vacuum matrix element from that input to vanish. Repeating the argument gives the same conclusion on all dyadic prefixes. The [prefix product converges to one](../UV/OpticalEndpointCirclePrefixProduct.lean) and the [short-time matrix elements](../UV/OpticalEndpointCircleStrict.lean) recover the inner product on a dense class. The input must be zero. This proves strict positivity directly for the defined transfer.

**One normalization.** A positive trace-class preparation $SS^*$ uses the square-summable columns of $S$ in any countable Hilbert basis. The [absolute trace estimate](../UV/OpticalEndpointCirclePreparation.lean) sums the same joint integral over those columns. Any nonzero column gives a [strictly positive vacuum contribution](../UV/OpticalEndpointCircleNormalize.lean). The [order recursion](../UV/OpticalEndpointCircleConnected.lean) uses precisely that vacuum, with the same geometric transfer and the same preparation for every marked coefficient. The [real-charge diagonal](#the-real-charge-vacuum-in-angular-sectors) is also finite and strictly positive on this preparation. This covers the single character and its adjoint in the named corollary. General bounded matrix-valued hopping sums in the following paragraph and convergence as a series in the electric charge are outside this result.

### The real-charge vacuum in angular sectors

The [moving boundary corollary](../paper/current/UV.tex#L20262-L20275), the [common-gap proposition](../paper/current/UV.tex#L20367-L20445) and the [optical shift corollary](../paper/current/UV.tex#L21386-L21399) use a single vacuum for a nonzero positive preparation. The [joint statements](../UV/OpticalAngularVacuumJoint.lean) distinguish two questions. Finite electric-order division needs the constant coefficient of the vacuum. At arbitrary real electric charge one can also ask directly whether the Hamiltonian has a finite strictly positive diagonal. Both statements hold for these preparations on the finite slab and torus. The second proof uses no sum of a perturbative series.

**The actual modes.** Write $\vartheta$ for the flat angular offset, $k$ for the block index, $\ell$ for the creation character and $N_+$ for the number of occupied particle modes. In that block the physical frequency is

$$
 \nu=\vartheta+k+\ell N_+.
$$

The [creation term](../UV/OpticalAngularVacuumGrading.lean) raises $N_+$ by one and the adjoint lowers it by one. This reproduces their angular Fourier selection rules. When $\ell\ne0$, the physical frequency can change during a return while the block index stays fixed. The [projection to zero net charge](../UV/OpticalAngularVacuumCharge.lean) fixes the initial and evolved columns and allows arbitrarily many intermediate pairs.

The [Wilson link](../UV/OpticalAngularVacuumLink.lean) uses the same lifted spatial kernel and equal-time Maxwell field, with opposite hole momentum and the spatial photon zero mode omitted. At zero electric charge, the Fourier block for $k_{\rm p}=-k_{\rm h}$ has the [exact drive](../UV/OpticalAngularVacuumDrives.lean)

$$
 g_b\,|p|^b\exp(-\kappa r^\alpha |p|^2)\,\phi(t)\,U_b(p).
$$

Here $g_0=g$, $g_1=v$ in the paper’s notation and $\phi(t)$ is the angular phase. All other spatial blocks vanish at zero electric charge. The scalar has $U_0=1$. For the derivative spinor the [compressed Clifford corner](../UV/OpticalAngularVacuumRotation.lean) has $U_1^*=U_1$ and $U_1^2=1$ on the two active slots. The spatial bearing has unit norm even at $p=0$, where the spinor multiplier vanishes. A fixed change of hole basis thus gives exactly the one or two copies used by the graph calculation, for both the drive and its adjoint.

**Where the gap matters.** The [unshifted form](../UV/OpticalAngularVacuumPhysical.lean) has radial weight $r^4\,dr$, kinetic cost, the term $\nu^2/r^8$, the matter rest mass, Maxwell and positive Coulomb energies, and the signed Wilson interaction. After absorbing half the matter cost, the remaining interaction is bounded in form by $A r^{-s}$ with $s=(3+2b)\alpha/2$. There are three cases.

| Angular representation | Control of the interaction | Graph restriction |
| --- | --- | --- |
| [Conserved nonzero integers](../UV/OpticalAngularVacuumResults.lean) | $\lvert\nu\rvert\ge1$, including the derivative spinor with $s=5/2$ | Arbitrary finite hopping |
| [Shifted flat bundle](../UV/OpticalAngularVacuumAngular.lean) | $\lvert\vartheta+k+\ell d\rvert\ge\delta>0$ for every integer $d$ | Scalar with $2\lvert g\rvert<m$ |
| [Calibrated periodic circle](../UV/OpticalAngularVacuumPackets.lean) | Zero frequency allowed, $s<2$ | Arbitrary finite hopping with $0<\gamma\le\alpha/2$ |

On a uniformly gapped orbit, [centrifugal absorption](../UV/OpticalAngularVacuumPrice.lean) gives $A r^{-s}\le\delta^2/(2r^8)+C/r$ for $0<s<8$. The [remainder](../UV/OpticalAngularVacuumAbsorb.lean) is controlled by the radial Hardy estimate. At zero gap the original condition $s<2$ applies directly. In particular, this argument does not extend the unscaled derivative hop through zero.

**A unique transfer.** The comparison gap $\delta$ only affects the estimates. After undoing the auxiliary lower shift, the energy on the common core is identical for any two admissible bounds. [Polarization and completion](../UV/OpticalAngularVacuumChange.lean) give the same operator graph, including the domain. Pairing a forward solution with a backward solution proves [equality of the transfers](../UV/OpticalAngularVacuumUniqueness.lean) at every nonnegative time. Thus [changing the lower bound](../UV/OpticalAngularVacuumGapChoice.lean) leaves every matrix entry unchanged for fixed physical labels. At $\ell=\vartheta=0$ the calibrated calculation recovers the [original conserved-sector Hamiltonian](../UV/OpticalAngularVacuumConserved.lean).

**Independence of the preparation columns.** For a positive density $\rho\ne0$ with finite trace, [functional calculus](../UV/OpticalAngularVacuumDensity.lean) supplies the columns of $\sqrt{\rho}$. More generally, choose any square-summable columns $v_i$ satisfying $\sum_i|\langle v_i,x\rangle|^2=\langle\rho x,x\rangle$ for all $x$. The [bounded linear maps](../UV/OpticalAngularVacuumLinear.lean) $J_k$ take the radial component or the weighted polar Fourier coefficient into the empty matter and photon sector. They satisfy $\sum_k\|J_kv\|^2=\|v\|^2$. For a common lower bound $H_k\ge-B$ the [trace result](../UV/OpticalAngularVacuumIdentified.lean) gives

$$
 0<Z_\rho(T)=\sum_{i,k}\langle J_k v_i,e^{-TH_k}J_k v_i\rangle
 \le e^{TB}\operatorname{Tr}\rho<\infty .
$$

The sum is absolutely convergent. The half-time square and [Parseval](../UV/OpticalAngularVacuumIntrinsic.lean) give the same value for [every such factorization](../UV/OpticalAngularVacuumFactor.lean), including for the [dispersive flight diagonal](../UV/RelativisticFlightVacuumDressed.lean). Strict positivity concerns the diagonal. It gives no sign for arbitrary off-diagonal matrix elements. Identifying the heat-hop entries leaves two further questions open. Does a nonperturbative determinant integral reproduce this transfer, and does the infinite electric series converge to it?

### The physical electromagnetic quotient

The [two constitutive sources](../paper/current/UV.tex#L21595-L21610), [chiral identification](../paper/current/UV.tex#L21835-L21851), and [quotient theorem](../paper/current/UV.tex#L21930-L21947) now share one set of optical bounds. The following steps explain where the physical hypotheses enter.

1. **Geometry and action.** The additive [sampling volume](../UV/ContinueConstitutiveVolume.lean) and the branch length give $a=L_*r^{1/3}$. Independent [Gaussian displacements](../UV/OpticalEndpointSourceDisplacement.lean) of variance $2a^2$ per spatial component give the Fourier multiplier $e^{-a^2|p|^2}$. Thus the derivative spinor uses $\tau=a^2$ and its determinant exponent is $5/3$. The [four-arrow calculation](../UV/OpticalEndpointSourceArrows.lean) uses the actual row and column readouts, including the adjoint orientation. Adding the onsite and time terms yields [one Berezin determinant](../UV/OpticalEndpointSourceBerezin.lean) over the original charged variables.
2. **Normal constraint.** The [joint extension law](../UV/OpticalEndpointSourceConstraint.lean) pushes the boundary field forward to the graph of $B_y(p)=e^{-y|p|}A(p)$. Adding the stipulated positive magnetic energy replaces $k^2$ by $k^2+L_*k^3$ in the transverse oscillator, where $k=|p|$. For each nonzero spatial momentum the [factor on one end](../UV/OpticalEndpointSourceCovariance.lean) is
   $$
      \sqrt{\frac{\nu^2+k^2}{\nu^2+k^2+L_*k^3}}\le1 .
   $$
   The [paired ends](../UV/OpticalEndpointSourceReading.lean) recover the stated covariance. The same factor at each measured spatial occurrence is independent of the split times. It [preserves the Wilson contact estimate](../UV/OpticalEndpointSourceContact.lean). Gauss sewings retain the original charge square. The [source theorem](../UV/OpticalEndpointSourceApplication.lean) applies to both boundary weights.
3. **Chiral transport.** A fixed charge-equivariant $J$ identifies the paired right-handed internal space with the left-handed one. The dual action on a filled slot preserves the hole charge. The [physical signed contraction](../UV/OpticalEndpointWeylContraction.lean) equals its reference contraction pointwise, including the angular factors and contact matrices. Hence both the [endpoint estimates](../UV/OpticalEndpointWeylEstimate.lean) and the [full coefficient lists](../UV/OpticalEndpointWeylResult.lean) transport without changing a constant.
4. **Gauss quotient.** The constitutive length is differentiable along [both normal coordinate curves](../UV/OpticalEndpointQuotientNormal.lean) in the interior. The [Hamiltonian graph identity](../UV/OpticalEndpointQuotientOperator.lean) retains the diagonal and mixed terms of the signed occupation square. At an endpoint the [dressed row, link and column](../UV/OpticalEndpointQuotientEdges.lean) cancel their phases exactly. The [physical word](../UV/OpticalEndpointQuotientGenerate.lean) reads the occupied configuration at the actual port radius. This holds for every edge list and its actual fermionic signs, without assigning a suppression factor to the net winding.

The [connected bound](../UV/OpticalEndpointQuotientResult.lean) uses the positive vacuum proved above. The input specifies the Wick contractions of the stated action and their photon incidence. No majorant on a completed graph, uniform time separation, or lower bound on the denominator is an input. This is a **bare, graph-by-graph assertion** on the finite slab and spatial torus with the prescribed harmonic convention. The [dynamical harmonic connection](#the-dynamical-flat-maxwell-connection) is included below in the neutral vacuum on the trivial bundle. Nontrivial magnetic bundles, the box limit, the spectrum of a Lorentzian current and convergence of the perturbative series each require additional analysis.

### Which normal state enters an optical graph?

A mixed state can have many decompositions into vectors. In the shifting angular sectors the preparation is a **single** nonzero positive trace-class operator $\rho$ on the normal Hilbert space. The question is whether formulas written as a sum over vectors give a well-defined answer for this operator. The vacuum is positive, but insertions can be complex, so a calculation for the vacuum alone would leave this question open.

**From the density to its columns and back.** With the first slot of the inner product conjugate-linear, the column condition reads

$$
  \sum_i |\langle v_i,z\rangle|^2=\operatorname{Re}\langle\rho z,z\rangle
  \quad\text{for every }z,\qquad \sum_i \|v_i\|^2<\infty .
$$

The [forward construction](../UV/OpticalStateTraceRoot.lean#L19) applies $\sqrt{\rho}$ to a Hilbert basis and enumerates the nonzero columns. Even when the basis index is arbitrary the squared norms have summable support. In the other direction, the [operator series](../UV/OpticalStateTraceRebuild.lean#L19)

$$
  \rho=\sum_i v_i\langle v_i,\,\cdot\,\rangle
$$

converges in operator norm. Polarization recovers the off-diagonal entries. The [equivalence with a bound](../UV/OpticalStateTraceCost.lean#L28) uses the nuclear cost of a decomposition $T=\sum_j b_j\langle a_j,\,\cdot\,\rangle$, namely $\sum_j\|a_j\|\,\|b_j\|$. For $\rho\ge0$ the [least cost](../UV/OpticalStateTraceCost.lean#L36) is $\sum_i\|v_i\|^2=\operatorname{Tr}\rho$ for every representing family. The trace need not be one.

**What is unchanged before integration?** Write $z$ for the remaining variables of a graph. These include the normal history and any internal labels or momenta. Its open endpoint form has the structure

$$
 F(v,w;z)=\overline{v(x_0(z))}\,m(z)\,w(x_T(z)),
 \qquad \int |F(v,w;z)|\,d\mu(z)\le D\|v\|\,\|w\|.
$$

The [endpoint laws](../UV/OpticalStateTraceOptical.lean#L23) preserve null sets, so the result is well defined on the Hilbert classes. Riesz representation gives a bounded operator $B$ with $\langle Bv,w\rangle=\int F(v,w;z)\,d\mu(z)$. [Complex polarization](../UV/OpticalStateTracePolar.lean#L42) and the [trace formula](../UV/OpticalStateTraceObserve.lean) give

$$
 K_\rho(z)=\sum_i F(v_i,v_i;z),\qquad
 \int K_\rho\,d\mu=\operatorname{Tr}(B^\ast\rho).
$$

For any two decompositions, both series [converge absolutely and agree](../UV/OpticalStateTracePath.lean#L32) for almost every $z$. One can compare their integrals on [every measurable event](../UV/OpticalStateTraceMarginal.lean#L44) and then use uniqueness of the integrable density. The exceptional set can depend on the chosen pair. Taking absolute values *before* summing can give different majorants.

**Stability under approximation.** If $\rho-\sigma$ has a nuclear decomposition of cost at most $C$, multiplying the integrand by a measurable complex phase of modulus at most one leaves $D$ unchanged. Using the phase that yields the absolute difference after the column sum gives the [estimate](../UV/OpticalStateTraceStability.lean#L30)

$$
 \left|\int K_\rho\,d\mu-\int K_\sigma\,d\mu\right|
 \le \int |K_\rho-K_\sigma|\,d\mu\le DC .
$$

For example, retain a finite set $S$ of columns containing one fixed nonzero column. The [exact least cost](../UV/OpticalStateTraceTail.lean#L24) of the difference is $\sum_{i\notin S}\|v_i\|^2$. It tends to zero under finite-set exhaustion. The [quotient and logarithm](../UV/OpticalStateTraceFinite.lean#L34) converge at each fixed electric order to the result for **any** decomposition of $\rho$. The [recursion](../UV/OpticalStateTraceRecurrence.lean) uses the strictly positive limiting vacuum. The bound $DC$ concerns the unnormalized graph. Normalization introduces the inverse vacuum. No momentum cutoff or convergence of the infinite series is used.

**Scope of the comparison**

- In [both constitutive choices](../UV/OpticalStateTraceBulk.lean#L45), [chiral transport](../UV/OpticalStateTraceChiral.lean#L29) and the [physical quotient](../UV/OpticalStateTraceResult.lean#L43), the signed response and connected logarithm depend on the state. Changing the unitary presentation and the columns together is allowed for the corresponding physical graphs.
- The [dynamical rotor](../UV/OpticalStateTraceRotorConnected.lean#L46) retains the common holonomy cell. In a [magnetic bundle](../UV/OpticalStateTraceSector.lean#L33) the numerator and vacuum agree separately before division within that flux sector.
- The [three-coupling recursion](../UV/OpticalStateTraceSinglet.lean#L43) keeps all proper componentwise subindices. The [bulk case](../UV/OpticalStateTraceBulkConnected.lean#L46) keeps each photon's line type. In [continuous space](../UV/OpticalStateTraceSpatial.lean#L56) the statement about the integrable density applies also to finite products on the same normal history.
- For [dispersive flights](../UV/OpticalStateTraceDressed.lean#L34), a shared expression retains the insertions and mode data used in the original electric coefficients. The [order-zero denominator](../UV/OpticalStateTraceSeaVacuum.lean#L41) and each finite normalized order agree across decompositions. The real-coupling diagonal transfer has its [own comparison](../UV/OpticalAngularVacuumIdentified.lean#L71). Equality of a resummed series with that transfer remains a separate question.

### A separate normal momentum on every bulk photon

The [bulk corollary](../paper/current/UV.tex#L22333-L22367) adds a free transverse field with vanishing boundary value. The boundary Gauss constraint does not fix this field. The proof keeps its normal momentum $\eta$ positive and integrates it with Lebesgue measure.

* **Normalization.** For the real unit profile $h$ write $S(u)=\int h(y)\sin(uy)\,dy$ after zero extension. The [odd extension](../UV/OpticalEndpointBulkOdd.lean) has squared norm two and [Fourier transform](../UV/OpticalEndpointBulkCycles.lean) $-2iS(2\pi\xi)$ in cycles per unit length. Plancherel then gives $\int_{\mathbb R} S(u)^2\,du=\pi$. Hence the [sine readout](../UV/OpticalEndpointBulkPlancherel.lean) $H_a(\eta)=\sqrt{2a/\pi}\,S(a\eta)$ has squared mass exactly one on $(0,\infty)$ for **each** $a>0$. The [Schwartz bounds](../UV/OpticalEndpointBulkRapid.lean) also give the printed $C_N a^{3/2} e^{-a|p|}(1+a\eta)^{-N}$ estimate for all $N$.
* **The actual line.** Put $D=\nu^2+|p|^2$ for a nonzero reciprocal momentum. Multiply a conventional transverse half-line by $H_a(\eta)\sqrt{D/(D+\eta^2)}$. The [two factors](../UV/OpticalEndpointBulkReading.lean) recover $(D+\eta^2)^{-1}$ with both profile readouts, allowing different depths at the two ends. The additional boundary magnetic weight acts only on boundary photons. The [one-particle variance](../UV/OpticalEndpointBulkVacuum.lean) is finite at the measured depth.
* **Where the time integrations enter.** The [squared end](../UV/OpticalEndpointBulkFace.lean) integrates in $\eta$ at its own time, since the ratio is at most one. This preserves the transverse estimate before the two halves of a trace are joined. The [product measure](../UV/OpticalEndpointBulkDomain.lean) contains one independent variable per paired label. Restriction selects the atom at zero for a boundary line and the entire positive half-line for a bulk line. Mixed contractions vanish. The atom represents the boundary summand and carries no propagating bulk mode.
* **Conclusion.** The [conserved packets](../UV/OpticalEndpointBulkConserved.lean) and [prepared open and closed graphs](../UV/OpticalEndpointBulkJoint.lean) retain their absolute bounds. Bulk insertions use the same charged Wilson derivative as transverse boundary marks. At electric order zero the free bulk vacuum has factor one. The [connected theorem](../UV/OpticalEndpointBulkResult.lean) therefore uses the same strictly positive denominator. No positive lower bound uniform over radial histories or summation of the electric series is required.

### A measured singlet and the three couplings

The [mixed theorem](../paper/current/UV.tex#L22205-L22243) concerns individual coefficients at $(e,y,\lambda)=(0,0,0)$. The electric charge, scalar coupling on the charged arrow and positive bare quartic have three independent orders. The hopping strength stays fixed and can be any finite real number.

1. For scalar mass $\mu>0$, the covariance is $(\nu^2+|p|^2+\mu^2)^{-1}$. The [zero spatial site](../UV/OpticalEndpointSingletCovariance.lean) contributes the exact carrier integral $\pi/\mu$ before endpoint factors. Every other site is dominated by the transverse sum. This gives a finite constant bounding the squared mark with $r^{1/3}$ included.
2. The [symmetric character](../UV/OpticalEndpointSingletAction.lean) has unit modulus and the reversed arrow uses its adjoint. Each scalar occurrence on a charged hop has the length factor $a=L_*r^{1/3}$. Selecting one of the two spatial endpoints [translates the Gaussian symbol](../UV/OpticalEndpointSingletShift.lean) without increasing the number of unit-direction Wilson derivatives. The [mixed contact](../UV/OpticalEndpointSingletContact.lean) recovers the actual factors in both orientations.
3. The quartic field has no extra factor of $a$. The proof returns the auxiliary normalization at a [single shared time](../UV/OpticalEndpointSingletMeeting.lean). Four ends cost a constant times $r^{-4/3}$, within the $r^{-5/3}$ determinant budget. The [four original factors](../UV/OpticalEndpointSingletEnds.lean) are restored before integration. The [two self-contractions](../UV/OpticalEndpointSingletReturn.lean) use two independent sets of momenta even when all four times coincide. The proof leaves them intact. [Spatial smearing](../UV/OpticalEndpointSingletSmearing.lean) works for continuous slab paths of $L^2$ tests by the Fourier basis inequality.
4. At an index $a=(i,j,k)$, [division](../UV/OpticalEndpointSingletDivision.lean) uses all proper componentwise subindices $b<a$. The recursion is
   $$
   D_0 Q_a+\sum_{b<a}D_{a-b}Q_b=A_a.
   $$
   With $|a|=i+j+k$, the [Euler derivative](../UV/OpticalEndpointSingletLog.lean) gives $D\,E L=E D$, where $(E L)_a=|a|L_a$. This determines the positive orders of the vacuum logarithm, with normalized constant term zero. The [full statement](../UV/OpticalEndpointSingletOrders.lean) keeps absolute integrability of the actual contraction lists through both recursions and the remaining connected subtractions.

These are bounds for the specified action's bare Wick graphs. They do not establish a convergent joint Taylor series, negative-quartic stability, or an unrestricted theory of neutral fields.

### The dynamical flat Maxwell connection

The [holonomy corollary](../paper/current/UV.tex#L21970-L22053) is about the neutral sector of the trivial magnetic bundle on a finite slab and cubic spatial torus of side $L>0$. The constant spatial connection and constant scalar potential play different roles.

* **Three spatial coordinates.** For $V=L^3$ the [continuous lift](../UV/OpticalEndpointRotorCell.lean) is $b_t=2\pi x+(eL/\sqrt V)W_t$, with $x$ uniform in a unit cube. Three disjoint intervals of the isonormal process give the three Cartesian Brownian coordinates. The paths start at zero with a free final point. Lean obtains the [heat multiplier](../UV/OpticalEndpointRotorKinetic.lean) $\exp[-e^2L^2|j|^2(t-s)/(2V)]$ and the [full Wick recurrence](../UV/OpticalEndpointRotorWick.lean) on arbitrary finite observation lists.
* **The electric expansion holds $x$ fixed.** Even at $e=0$, the charged momentum is $2\pi(k+x)/L$. The photon lattice is $2\pi k/L$. Changing $x$ by an integer triple [reindexes the inverse and infinite determinant](../UV/OpticalEndpointRotorDeck.lean). The [large gauge action](../UV/OpticalEndpointRotorGauge.lean) fixes the onsite vacuum, composes under addition and transforms a lifted Wilson hop by its endpoint phases. The constant scalar potential selects total charge zero.
* **Marks on the same hop.** The [finite derivatives](../UV/OpticalEndpointRotorOrders.lean) of the Wilson phase supply powers of $i\,d\cdot W_t/\sqrt V$ for chord $d$. Each mark has zero spatial kick and a Cartesian unit direction. Its [frequency packet](../UV/OpticalEndpointRotorPacket.lean) has squared norm $t/V$. At two times the integrated line is $\delta_{ij}\min(s,t)/V$, valid also on the diagonal. The [contact](../UV/OpticalEndpointRotorContact.lean) restores the unscaled factors even for several simultaneous marks. One [explicit two-mark return](../UV/OpticalEndpointRotorInsertion.lean) identifies the boundary integrand and the shifted closing spin inverse.
* **Normalization.** The estimates for the [spin inverse](../UV/OpticalEndpointRotorMask.lean) and [vacuum product](../UV/OpticalEndpointProduct.lean) are uniform in the spatial translation. Each [graph integral](../UV/OpticalEndpointRotorGraph.lean) includes a single initial holonomy and the common normal history. The [averaged diagonal transfer](../UV/OpticalEndpointRotorVacuum.lean) is finite, real and strictly positive. Division, the vacuum logarithm and connected subtractions therefore take place **after** this average.

The [coefficient theorem](../UV/OpticalEndpointRotorResult.lean) concerns the bare Wick graphs of the specified finite system. Incidence data specify the vertices and the pairings. No graph integrability or vacuum lower bound is assumed. The proof does not sum perturbation theory or construct a real-coupling interacting continuum Hamiltonian. The [magnetic bundle estimate](#charged-graphs-in-a-magnetic-bundle) uses a separate argument.

### Arbitrary endpoints in the conserved nonzero sectors

The [moving boundary-state corollary](../paper/current/UV.tex#L20262-L20275) uses the exact quartic chart, the outer Dirichlet wall, a finite torus and $T>0$. At radius $r$ the [actual heat lapse and readout](../UV/OpticalEndpointGapChart.lean) are $\kappa r$ and $r$. In particular, one cannot use the calibrated inequality $\gamma\le\alpha/2$ here. The [photon estimate](../UV/OpticalEndpointTransverse.lean) retains an extra cost bounded by $r^{-2}$.

**Endpoint measure.** The proof takes a different route from the charged-ground-state Hölder argument in the paper. Start from the stationary neutral radial process, with positive normalized mode $u_0$ in the unitary radial coordinate and $\pi_0=u_0^2\,dr$. The neutral heat kernel at fixed positive time is bounded by a constant times $r^2(1-r)s^2(1-s)$. The [ground profile](../UV/OpticalEndpointGapGround.lean) has a matching lower bound at both ends. Consequently the [joint boundary law](../UV/OpticalEndpointGapDensity.lean) is bounded by $C_T\,\pi_0\otimes\pi_0$. For arbitrary complex $v,w\in L^2(dr)$ the product of the endpoint observations $|v/u_0|(X_0)|w/u_0|(X_T)$ has second moment at most $C_T\|v\|_2^2\|w\|_2^2$.

**Angular transfer.** Projecting the [common angle process](../UV/OpticalEndpointCircleSchedule.lean) onto a conserved integer $j$ gives the exact extra weight $\exp(-j^2 C)$ with $C=\int_0^T X_t^{-8}\,dt$. The neutral ground exponential stays in the unnormalized matrix element. When $j\ne0$ the angular weight is at most $\exp(-C)$. This is the step that excludes the neutral sector from this particular estimate.

**Visits near the tip.** Set $R=(\min_{0\le t\le T}X_t)^{-1}$. Summing [rescaled increments](../UV/OpticalEndpointGapEdge.lean) on all dyadic grids gives a random constant $K$ with $\mathbb E\exp(aK^2)<\infty$ for some $a>0$. On a cell of length $T2^{-n}$ the oscillation is bounded by a constant times $K2^{-n/3}$. If $K\le R$, a [cell containing the minimum](../UV/OpticalEndpointGapMinimum.lean) has length at least $c_T R^{-6}$ and radius at most $2/R$ throughout. Integrating the inverse eighth power there gives $R^2\le K^2+c'_T C$ in both cases. With $b=0,1$ and

$$
 B=\int_0^T(1+X_t^{-(3+2b)/2}+X_t^{-b}+X_t^{-1})\,dt,
$$

the [all-degree estimate](../UV/OpticalEndpointGapTolerance.lean) puts $(1+B+R^2)^n\exp(A B+D R^{3/2}-\epsilon C)$ in $L^2$ for every fixed $n$, real $A,D$ and $\epsilon>0$. The term $D R^{3/2}$ can be set to zero for the conserved-sector graph. Pairing with the two observations now yields the [uniform joint bound](../UV/OpticalEndpointGapSample.lean) $C_{T,\Gamma}\|v\|_2\|w\|_2$ before normalization, including the independent carrier frequencies, photon four-momenta, hop times and spatial sums.

**One normalization.** For each nonzero $j$ the [reflected transfer](../UV/OpticalEndpointGapPositive.lean) contains the same centrifugal factor on both half slabs. A zero diagonal would force zero pairings on every successive half slab. The [short-time limit](../UV/OpticalEndpointCircleStrict.lean) rules this out for every nonzero endpoint vector, including sign-changing data. The [direct sum](../UV/OpticalEndpointGapDirect.lean) is over $\ell^2(\mathbb Z\setminus\{0\};L^2(dr))$. A positive trace-class preparation can be supplied by the columns of a nonzero Hilbert–Schmidt factor. Both sums converge absolutely. The [vacuum](../UV/OpticalEndpointGapTrace.lean) is strictly positive and is used once for the [quotient and connected coefficients](../UV/OpticalEndpointGapResult.lean). The statement concerns the given graph representation at each fixed electric order. The [real-charge diagonal](#the-real-charge-vacuum-in-angular-sectors) is finite and strictly positive for this same preparation. Neither argument establishes convergence of the electric series.

### Moving charged ground and the original carrier trace

The [joint bare graph proposition](../paper/current/UV.tex#L19971-L19987) is for scalar two-band heat hopping, a fixed finite torus, a slab of length $T>0$, a nonzero angular integer $j$ and $2|g|<m$. At the [physical specialization](../UV/OpticalEndpointHopPhysical.lean) the hop is $g\exp(-\kappa X_t|k|^2)$, the measured depth is $X_t$ and the static bias vanishes. The results concern each finite electric order. The sum over the number of unmarked hops is infinite.

**The prepared radial law.** Write $u_0,u_j$ for the positive free radial ground modes in the unitary coordinate, $E_0,E_j$ for their eigenvalues and $f=u_j/u_0$ on the interior. Lean [constructs the charged mode](../UV/OpticalEndpointHopGround.lean) and proves the [bounded ratio](../UV/OpticalEndpointHopProfile.lean). On stationary neutral paths use the density

$$
 f(X_0)f(X_T)\exp\!\left((E_j-E_0)T-j^2\int_0^T X_t^{-8}\,dt\right).
$$

The [time-sliced propagation identity](../UV/OpticalEndpointHopPrepare.lean) and conditional integration give a probability with [marginal](../UV/OpticalEndpointHopStationary.lean) $u_j^2\,dr$ at every time. Exchanging the two oppositely oriented half paths preserves the [entire paired path law](../UV/OpticalEndpointHopReversal.lean). The singular angular weight remains in the estimate throughout.

**One Fourier bound for all cut times.** For a fixed path put $R=1/\min X_t$ and let $K$ be its dyadic increment bound. At spatial momentum $p$ one needs the primitive of $e^{i\nu t-|p|X_t}$. The [uniform Fourier estimate](../UV/OpticalEndpointHopMaxIntegral.lean) gives a measurable majorant of its squared modulus for all upper limits in the slab at once. On the band $1/512\le|\nu|T/512^n\le1$, shift the readout by $T/512^n$ and sample upper limits on a grid of mesh $T/32^n$. The squared increment decays like $64^{-n}$, while there are $32^n$ samples. Plancherel and the end-interval error give a summable $2^{-n}$ bound on each integrated band. The [moving readout](../UV/OpticalEndpointHopHarmonic.lean) pays a constant times $(1+RK)e^{-|p|/(2R)}$ in the amplitude. The [Coulomb sum](../UV/OpticalEndpointHopCoulomb.lean) with its Gauss zero mode removed therefore costs at most a constant times $T(1+RK)^2R$. The [horizontal bound](../UV/OpticalEndpointHopHorizontal.lean) costs at most a constant times $R^3$. The [moment argument](../UV/OpticalEndpointHopReserve.lean) absorbs every fixed power of both costs.

**Pointwise decay at every frequency.** The [two additional bounds in the manuscript](../paper/current/UV.tex#L19988-L20033) now follow on the same charged probability space. Fix the nonzero angular sector, its normalized free radial ground mode and $T>0$. Write $\pi(dr)=u_j(r)^2\,dr$. For every real $s\ge2$ and deterministic complex $C^1$ weight $h$ with $|h|\le1$ on the slab, the [maximal inequality](../UV/MovingSeamMaxSlab.lean) is

$$
 \left\|\max_{0\le x\le y\le T}
 \left|\int_x^y h(t)\,d\phi(X_t)\right|\right\|_{L^s}
 \le C_s\sqrt T\,\|\phi'\|_{L^s(\pi)}.
$$

The constant depends only on $s$. The [maximum is attained](../UV/MovingSeamMaxIntervals.lean) almost surely. For the path integral use $h(y)\phi(X_y)-h(x)\phi(X_x)-\int_x^yh'(t)\phi(X_t)\,dt$. The [Riemann sums](../UV/MovingSeamMaxRiemann.lean) converge to this expression on continuous trajectories. No stochastic integral or maximal estimate is assumed.

1. The [dyadic law](../UV/MovingSeamMaxMarkov.lean) supplies the conditional transition given the observed past in either orientation. On a step of duration $\tau$, the [neutral generator computation](../UV/MovingSeamMaxQuadratic.lean) gives the factor $2|\phi'|^2$. Comparing the charged and neutral kernels yields an [upper variance estimate](../UV/MovingSeamMaxRates.lean) with error $o(\tau)$ when tested against bounded nonnegative weights, and a fourth moment of order $\tau^2$. These steps use bounded smooth radial tests.
2. Subtract the one-step conditional mean in each direction. The [stopped estimate](../UV/MovingSeamMaxDiscrete.lean) bounds the running maximum of each weighted centered sum. In the [forward minus reverse identity](../UV/MovingSeamMaxReversal.lean) the residual is a weighted difference of neighboring conditional means. The [fourth moment sum](../UV/MovingSeamMaxDrift.lean) and [summation by parts](../UV/MovingSeamMaxStability.lean) make it vanish almost surely. Taking limits, then removing the truncation, gives the [continuous prefix bound](../UV/MovingSeamMaxMaximal.lean). Differences of prefixes and the real and imaginary parts give arbitrary intervals and complex weights.
3. The [wall estimate](../UV/MovingSeamMaxConservative.lean) excludes hitting $1$ at any time on the slab. Paths are strictly positive by construction. Cut off the derivative on increasing compact subintervals of $(0,1)$ and integrate it. Almost surely a single compact subinterval eventually contains the whole path. The [localized primitive](../UV/MovingSeamMaxLocalized.lean) then differs by a constant, which cancels from every increment. This permits any $\phi'$ of class $C^1$ in the interior with finite $L^s(\pi)$ norm. The extended inequality also holds with infinite right side.

For $\phi(r)=e^{-br}$, let $H=\max_t\phi(X_t)$ and $W=\max_I|\int_I e^{i\nu t}\,d\phi(X_t)|$. [Integration by parts](../UV/MovingSeamMaxFourier.lean) and the slab length give, simultaneously for all intervals,

$$
 (1+|\nu|)\left|\int_I e^{i\nu t-bX_t}\,dt\right|\le (T+2)H+W .
$$

The [inverse radial moments](../UV/MovingSeamMaxInverse.lean) control $(1+b)^{N+1}e^{-br}\le e(N+1)!\,r^{-N-1}$ in $L^s(\pi)$. This controls both $\phi$ and $\phi'$ after multiplying by $(1+b)^N$. Thus [one constant](../UV/MovingSeamMaxMark.lean) works for every $b\ge0$ and $\nu\in\mathbb R$ at fixed preparation, $s,N,T$, with denominator $(1+|\nu|)(1+b)^N$. At zero frequency there is no division by zero. The same argument bounds $H$ with denominator $(1+b)^N$. Applying the localized inequality to a negative power of the radius gives [all positive moments](../UV/MovingSeamMaxMinimum.lean) of $\sup_t X_t^{-d}$ for every $d>0$.

**The actual operator.** Open one heat hop at $y$ and its opposite endpoint at $z$. Holding all other variables fixed gives a kernel $cA(y)B(z)$ extended by zero. The [two-frequency matrix](../UV/OpticalEndpointHopOperator.lean) has diagonal $c\widehat A(-\xi)\widehat B(\xi)/(2\pi)$ in the positive-exponent convention. Its integral is exactly the sewn trace. [Both photon orientations](../UV/OpticalEndpointHopPhysical.lean) at the cut hop remain at $y$, even for a self-contraction. The independent $\xi$ is integrated in absolute value after transforming the two times. There is no pointwise carrier conservation assumption on a moving trajectory.

**All lengths and endpoints.** A marked return retains a second heat hop to control the translated spatial sum. For a return with only one marked hop use a neighboring unmarked hop for this purpose. The remaining fixed-order placements consist of strings between specified hops or endpoints. A string with $n\ge1$ flips costs at most $T|g|(2|g|/m)^{n-1}$ after integration of its internal times. The empty string is the directed free kernel. The [resolvent identity](../UV/OpticalEndpointHopResolve.lean) and [geometric remainder](../UV/OpticalEndpointHopNeumann.lean) identify the sum with the exact inverse away from the coincident forward-slot jump. At that jump the right limit includes the free unit term. Off-diagonal entries agree even at equality, and equal external packet times form a null set. The [test mask](../UV/OpticalEndpointHopMasks.lean) accepts every continuous packet on the closed slab.

The [absolute mass identity](../UV/OpticalEndpointHopExpanded.lean) unfolds every length and internal time under the radial integral. At fixed order the [incidence rules](../UV/OpticalEndpointHopGraph.lean) allow arbitrary products of these traces, fixed-mode open lines and external tests. Each photon label occurs once in each orientation. Unmarked vacuum components enter through the absolutely convergent onsite-relative determinant. Its [charged mean](../UV/OpticalEndpointHopVacuum.lean) is real and at least one. The [final theorem](../UV/OpticalEndpointHopResult.lean) uses that single denominator for normalized coefficients, logarithms and finite connected subtractions. It makes no claim about the full vacuum at nonzero real electric charge.

### Moving angular sectors with a common gap

The [scalar heat-pair proposition](../paper/current/UV.tex#L20367-L20445) uses the same finite torus, quartic radial chart and slab as the conserved-sector result. The angular frequency starts at $j=\vartheta+k$ with $k\in\mathbb Z$ and changes by $\ell$ at creation and by $-\ell$ at annihilation. The [orbit condition](../UV/OpticalEndpointShiftOrbits.lean) is $|j+\ell d|\ge\delta>0$ for **every** integer $d$, with the same $\delta$ for the whole preparation. Lean [checks two examples](../UV/OpticalEndpointShiftTwist.lean). A nonintegral offset works on the full lattice. At zero offset and jump two, the odd coset works and the even coset fails. A closed return can change sector in its interior.

**One angular history.** Let $C_t=\int_0^t X_s^{-8}\,ds$. A real starting frequency uses a character of the lifted displacement. The individual hops have integer Fourier characters on the circle. For signs $\epsilon_a$ at times $t_a$ the [overlap integrals](../UV/OpticalEndpointShiftOverlap.lean) of the lifted increments give the transfer

$$
 \exp\!\left[-\int_0^T
    \left(j+\ell\sum_{t_a\le t}\epsilon_a\right)^2 X_t^{-8}\,dt\right]
 =e^{-\delta^2 C_T}W,\qquad 0<W\le1 .
$$

The [ordered character calculation](../UV/OpticalEndpointShiftCharacter.lean) holds for arbitrary lists of times, including ties. Every [actual unmarked return](../UV/OpticalEndpointShiftActualLoop.lean) of nonzero amplitude has zero **net** shift. Lean [combines all these returns and the prescribed hops](../UV/OpticalEndpointShiftReturnWord.lean) before averaging. The same $W$ sees every simultaneous crossing.

**Why this loop series has the correct normalization.** Freeze the entire lifted path and put $V(t)=g\exp(-\kappa X_t|p|^2)e^{i\ell\theta_t}$ at one momentum. Scale the hop by $r\in[0,1]$. A [variation of the two boundary solutions](../UV/OpticalEndpointShiftVariation.lean) computes the logarithmic derivative of the onsite-relative determinant. [Integration](../UV/OpticalEndpointShiftLog.lean) recovers the determinant without choosing a branch of a complex logarithm. The trace with two specified flips and $n$ internal flips carries the factor $-1/(n+2)$ from the signed response and $\int_0^1 r^{n+1}\,dr$. For $2|g|<m$ the absolute geometric estimate permits integration of the series. Lean [undoes the time reweighting](../UV/OpticalEndpointShiftResTerm.lean), [sums the original lattice](../UV/OpticalEndpointShiftLoopLattice.lean) and [recovers the boundary vacuum](../UV/OpticalEndpointShiftFullSeries.lean). The term with $a$ cycles has coefficient $1/a!$, including $a=0$.

**Joint bound.** With $d$ marked returns and $a$ unmarked ones, [one transform in $d+a$ variables](../UV/OpticalEndpointShiftFourier.lean) places $W$ on the opened-hop side. Its diagonal integral restores all cut times. The integral of its modulus is at most the product of the two $L^2$ norms per line. Leaving one heat hop unbounded until the lattice sum gives a [single-loop cost](../UV/OpticalEndpointShiftCycleSum.lean) at most $C B$, where $B$ is the time integral in the conserved-sector estimate. The [sum over all unmarked loops](../UV/OpticalEndpointShiftAllCycles.lean) costs at most $\exp(C B)$. The common angular penalty pays for this exponential even with the polynomial costs of fixed electric order. A shift is a permutation of the admitted labels, so $\sum_k\|v_k\|_2\|w_{k+\ell d}\|_2\le\|v\|\|w\|$. The [joint estimate](../UV/OpticalEndpointShiftSample.lean) allows arbitrary square-summable radial $L^2$ data and the columns of a Hilbert–Schmidt factor for a positive trace-class preparation.

**Strict positivity.** Reflection reverses the lifted displacement. A vanishing diagonal of the twisted pairing would force every pairing against that boundary vector to vanish on all the shorter half slabs. Its [short-time limit](../UV/OpticalEndpointShiftStrict.lean) is the original inner product. A nonzero positive preparation therefore has a [strictly positive trace](../UV/OpticalEndpointShiftPositive.lean). The [normalized and connected estimates](../UV/OpticalEndpointShiftResult.lean) use this single denominator at every fixed electric order. The [real-charge diagonal](#the-real-charge-vacuum-in-angular-sectors) uses the same gapped angular module. The gap hypothesis is essential to this proof. The separately calibrated optical theorem uses a different relation between the heat and readout exponents when a word crosses zero.

### Ordered electromagnetic graphs at moving depth

The [ordered charged proposition](../paper/current/UV.tex#L19831-L19955) uses a fixed rectangular three-torus, slab length $T>0$, scalar coupling $2|g|<m$, and an integer $j\ne0$. The [specialization](../UV/OpticalEndpointOrderedPhysical.lean) constructs the free radial mode and uses its stationary path law, with the free ground factor removed. In the unitary radial coordinate the marginal is $u_j(r)^2\,dr$. The heat lapse is $\kappa X_t$, the electromagnetic readout is $X_t$, and all visits use the same $X$. The [result for the ordered transfer](../UV/OpticalEndpointOrderedResult.lean) applies to arbitrary finite electric orders.

**Which vacuum?** The [one-sided kernels](../UV/OpticalEndpointOrderedSections.lean) solve opposite endpoint problems on the slab. For each path and each real background the two slot operators $U,V$ use exactly these kernels and the sum over **all** lifted heat steps. Independent finite sections of the matrix with identity diagonal and off-diagonal entries $U,V$ tend to the [Fredholm determinant](../UV/OpticalEndpointOrderedFredholm.lean). Write $r=2|g|/m$. Both Schur norms are bounded by $r<1$. With $W_n$ the alternating word of length $2n+2$ and $C_n$ its integral over all vertices, Lean proves

$$
 \log Z=-\sum_{n\ge0}\frac{C_n}{n+1},\qquad
 \int |W_n|\le C B(X) r^{2n},\qquad 0<Z\le e^{C'B(X)}.
$$

Here $B$ is the integrated radial majorant. [Reversal](../UV/OpticalEndpointOrderedPolygon.lean) permutes times and positions separately so each heat width stays at its actual hop. The conjugate identity makes every $C_n$ real. [Radial integration](../UV/OpticalEndpointOrderedGround.lean) pays the exponential together with every required polynomial in occupation and inverse minimum depth. [Stopping at the tip](../UV/OpticalEndpointOrderedLocalization.lean) can be removed from both the vacuum average and the graph integrals.

**Which field?** For reciprocal momentum $p$ the [transverse projection](../UV/OpticalEndpointOrderedWave.lean) acts on unit coordinate vectors. The Wilson current integrates over the entire lifted chord $y-x+Ln$. The [shared Gaussian process](../UV/OpticalEndpointOrderedGauge.lean) uses both real quadratures. Reversing a chord negates the phase, and [the characteristic function](../UV/OpticalEndpointOrderedModes.lean) for any finite configuration is $\exp(-e^2\|\sum_i c_i J_i\|^2/2)$. Its [temporal primitives](../UV/OpticalEndpointOrderedPrimitive.lean) telescope to the directed intervals on closed words and retain both canonical charges on open words. The spatial Gauss mode $p=0$ vanishes. For all other modes the [Parseval identity](../UV/OpticalEndpointOrderedParseval.lean) applies to the sum of the densities before squaring. The factor $2\pi$ cancels the frequency normalization, leaving the reciprocal spatial volume. This includes diagonal self-contractions, overlapping intervals and both orientations.

**The momentum bound.** [Cell unfolding](../UV/OpticalEndpointOrderedMarks.lean) gives the original directional derivatives of the Gaussian with a separate Wilson fraction for every spatial insertion. At zero electric charge the [rectangular heat identity](../UV/OpticalEndpointOrderedDual.lean) and [transport through the chain](../UV/OpticalEndpointOrderedSew.lean) resolve each closed word into a sum over one independent charged spatial momentum $k$. The spatial volume cancels in the [closing integral](../UV/OpticalEndpointOrderedClose.lean). The sign at fixed length is independent of $k$ and of the durations, giving the stronger [absolute identity](../UV/OpticalEndpointOrderedAbsolute.lean)

$$
 \sum_k\int |W_{n,k}(t)|\,dt=|C_n(X,0)|.
$$

Consequently the sum with a factor $1/a!$ for $a$ unmarked cycles is finite even with absolute values inside every duration integral. For a marked [graph](../UV/OpticalEndpointOrderedSample.lean) each photon has its own momentum variables and both ends must occur exactly once. Each unmarked stretch includes its entire length sum. The [joint estimate](../UV/OpticalEndpointOrderedExponential.lean) integrates this product against the same radial law. [Vacuum division and connected subtractions](../UV/OpticalEndpointOrderedConnected.lean) take place after the average with the [same zero-charge reference](../UV/OpticalEndpointOrderedVacuum.lean).

This proof works directly with the ordered onsite transfer and its ordinary relative determinant. The separately listed assertions about self-adjointness and the spectrum of the interacting Hamiltonian require their own proofs. The finite-order statement gives no convergence radius for the electric series.

### Neutral endpoints at positive time

The [neutral scalar proposition](../paper/current/UV.tex#L20867-L20987) uses $\tau(r)=\kappa r^\alpha$ and $a(r)=a_*r^\gamma$ on the same path, with $0<\alpha<4/3$, $0<\gamma\le\alpha/2$, $2|g|<m$, and positive reference constants. The [specialization](../UV/OpticalEndpointInteriorConventions.lean) sets the derivative count to zero. Thus $3\alpha/2<2$ pays the spatial trace and $\sqrt{\tau}/a$ stays bounded all the way down to the tip. The angular index is exactly zero.

**Why the denominator is positive.** Nonnegativity of a transition kernel would still permit two disjoint endpoint supports to have zero pairing. Lean proves [strict positivity](../UV/OpticalEndpointInteriorPositive.lean) for every $t>0$ and every $0<r,s<1$. A ground-normalized row has mass one. Symmetry and composition through an open neighborhood give a positive diagonal. The points reachable in some positive time and their complement are both relatively open, so [connectedness](../UV/OpticalEndpointInteriorReach.lean) gives reachability. A zero at $T$ would persist back to every shorter positive time by composition with the positive diagonal.

To extend such a zero forward, put $X=P_{T/(4n)}$ for the Friedrichs heat and take the two [end columns](../UV/OpticalEndpointInteriorColumn.lean) at $T/8$. Then $\langle u,X^k v\rangle=0$ through $k=3n$. By spectral calculus $\|2X-I\|\le1$. In the binomial expansion of $(I+(2X-I))^{4n}$ only terms above $3n$ survive. Bounding their sum by $2^{-3n}3^{4n}$ and dividing by $2^{4n}$ gives

$$
|\langle u,P_T v\rangle| \le (81/128)^n\,\|u\|\,\|v\|.
$$

The [estimate](../UV/OpticalEndpointInteriorBinomial.lean) holds for every positive $n$. Passing to the limit gives a zero at $5T/4$. Iterating contradicts reachability. No positive lower bound uniform up to the two boundaries is used.

**Which preparation?** The [map](../UV/OpticalEndpointInteriorQuartic.lean) $v\mapsto r^2v$ preserves the entire $L^2(r^4\,dr)$ norm in $L^2(dr)$. With normalized radial profile $\psi$ and ground energy $E_0$, the physical weight on the stationary path is

$$
e^{-E_0 T}\,\overline{v(X_0)/\psi(X_0)}\,w(X_T)/\psi(X_T).
$$

Lean [identifies the factors](../UV/OpticalEndpointInteriorPhysicalEnds.lean) almost everywhere. For nonnegative, nonzero $v,w$ this gives a finite measure of [strictly positive mass](../UV/OpticalEndpointInteriorSupport.lean), even for disjoint supports. Integrating the positive real-charge determinant gives the physical bare denominator. For complex tests the [absolute bound](../UV/OpticalEndpointInteriorUniform.lean) for each fully expanded graph is $D\|v\|\|w\|$. Cancellation can make a complex pairing zero, so normalization then uses a separate nonzero vacuum.

The [ordered result](../UV/OpticalEndpointInteriorConclusion.lean) includes the unmarked cycle sum, both photon components and the common radial integral. For open strings [Parseval](../UV/OpticalEndpointInteriorPackets.lean) allows a pair of spatial $L^2$ tests with independent momentum translations, including smooth tests. The [temporal telescoping identity](../UV/OpticalEndpointOrderedPrimitive.lean) leaves the two canonical charges with opposite signs. All estimates are at fixed electric order.

### The isolated neutral ground state

The [charged-transfer proposition](../paper/current/UV.tex#L18872-L18883) has three distinct coupling ranges in the [Lean statement](../UV/OpticalEndpointFormTransfer.lean). The box is finite, $m,\kappa>0$, the heat time is $\kappa r$ and the readout depth is $r$. The smooth radial profile is positive on $(0,1]$ and satisfies $f(r)/r^4\to f_*>0$. The angular integer $j$ is independent of the electric charge $e$.

**All real couplings.** The scalar Hamiltonian is semibounded and self-adjoint with the full Coulomb square. The [periodized heat calculation](../UV/OpticalEndpointFormHeatTrace.lean) bounds the squared spatial Hilbert–Schmidt norm of the unit hop by $\sum_p\exp(-2\kappa r|p|^2)$. The [CAR estimate](../UV/OpticalEndpointFormInfiniteRow.lean) controls the infinite matrix element on the particle number form domain.

**Small hopping, arbitrary fixed charge.** Write $\beta$ for the infimum of the bare radial and angular Rayleigh quotient, $m_0$ for the smaller of the particle mass and a positive lower bound on nonzero box photon frequencies, and $t\ge1$ for a form shift controlling unit hopping. A [sufficient window](../UV/OpticalEndpointFormWindow.lean) is

$$
 |g| < \min\left(1,\frac{m_0/2}{(\beta+m_0)/2+t}\right).
$$

With $P$ the joint photon and fermion vacuum projection, $Q$ the shifted form and $\mu$ its bottom, [Lean proves](../UV/OpticalEndpointFormIsolate.lean)

$$
(\mu+m_0/2)\|u\|^2\le Q[u]+m_0\|Pu\|^2 .
$$

Only the projected radial component needs compactness. Control of $r^2 u$ gives [compactness on that component](../UV/OpticalEndpointFormAscoli.lean), so a minimizing sequence gives a normalized eigenvector and a strictly positive gap on the orthogonal complement of the minimizing space. The [charge projection](../UV/OpticalEndpointFormChargeState.lean) forces neutrality. No simplicity hypothesis is imposed on the interacting ground space.

For $g\ne0$, the [mean of the constant spatial transition](../UV/OpticalEndpointFormMeanColumn.lean) is strictly positive at each depth. The Gaussian average of each lifted phase is positive and the heat weights are summable. If the bottom equaled the bare one, its vacuum minimizer would have zero transition against every radial pair test. [Separation by those tests](../UV/OpticalEndpointFormDetection.lean) contradicts normalization. The [strict drop](../UV/OpticalEndpointFormStrictDrop.lean) forces a [nonzero pair component](../UV/OpticalEndpointFormLowered.lean). The [endpoint measure](../UV/OpticalEndpointFormCorrelation.lean) of a bounded insertion $B$ has mass $\|B\Psi\|^2$ and support in nonnegative excitation energies. Its Laplace transform is the ground-state two-point function.

**All eigenvectors for nonzero angular index.** At any real $e,g$, [the interacting estimate](../UV/OpticalEndpointFormEigenstates.lean) gives

$$
 \int_0^1 r^{-8} e^{2c/r^3}\|\Psi(r)\|^2 f(r)\,dr <\infty
 \qquad (0<3c<|j|/f_*).
$$

This implies every inverse radial moment. The proof controls smooth regularized weights and passes to the limit.

**The localization identity.** The [intermediate display](../paper/current/UV.tex#L18938-L18944) also holds for every real bounded Lipschitz weight $W$ on $(0,1)$. If $H\Psi=E\Psi$, [the same transfer](../UV/RadialLipschitzTransfer.lean) satisfies

$$
 \langle W\Psi,(H-E) W\Psi\rangle_{\mathrm{form}}
    =\int_0^1 f(r)|W'(r)|^2\|\Psi(r)\|^2\,dr .
$$

The [smooth proof](../UV/RadialLipschitzSmooth.lean) passes to the completed energy space using the core residual. For a Lipschitz extension of $W$, choose a smooth function within $h^2$ uniformly and [average it on $[r,r+h]$](../UV/RadialLipschitzAverage.lean). Its derivative differs from the forward difference quotient of $W$ by at most $2h$. Thus the derivatives are uniformly bounded and converge almost everywhere. Applying the identity to [differences of these weights](../UV/RadialLipschitzDifference.lean) yields convergence in the form norm. [Undoing the square-root chart](../UV/RadialLipschitzDensity.lean) restores the single factor of $f$. No assumption that $W\Psi$ lies in the operator domain is needed.

### Dressed optical graphs in every angular sector

The [dressed theorem](../paper/current/UV.tex#L21073-L21090) joins two calculations with [the same parameters](../UV/OpticalEndpointFormResult.lean). At each integer $j$, the result gives a semibounded self-adjoint moving-depth Hamiltonian and a finite, strictly positive onsite vacuum normalization on a finite slab. It also gives absolute joint bounds at each finite electric order. The spatial box remains finite and the hopping strength and electric charge may be any real numbers.

**Why the exponents differ.** Set $\tau=\kappa r^\alpha$ and use $a r^\gamma$ for the aperture, with $0<\gamma\le\alpha/2$. In the scalar model put $b=0$. A spatial derivative in the spinor model gives $b=1$. The [two spatial estimates](../UV/OpticalEndpointFormSchur.lean) hold for each real Wilson field,

$$
\|K\|\le D r^{-b\alpha/2},\qquad
\sum_i\|K e_i\|^2\le C r^{-(3+2b)\alpha/2}.
$$

The second exponent must be below two for this argument. This gives $0<\alpha<4/3$ for the scalar and $0<\alpha<4/5$ for the spinor. The [creation estimate](../UV/OpticalEndpointFormInteraction.lean) bounds the pair term by half the mass form plus a constant times this power of the inverse radius. The [vector-valued Hardy inequality](../UV/OpticalEndpointFormHardy.lean) controls the latter for the quartic measure, even at $j=0$. The angular term $j^2/r^8$ can only help.

**Which operator?** The [photon basis](../UV/OpticalEndpointFormPhotons.lean) consists of normalized Hermite products in the full Gaussian space. Each nonzero spatial momentum has [two transverse unit polarizations](../UV/OpticalEndpointFormRadiation.lean). The [oriented Wilson integral](../UV/OpticalEndpointFormGauge.lean) includes the winding. In the matter basis the [charge translation](../UV/OpticalEndpointFormLabels.lean) sends $k$ to $k-p$ with opposite charge signs on the two species. The positive [Coulomb form](../UV/OpticalEndpointFormPoisson.lean) includes the diagonal terms and omits the harmonic mode. The [spin frame](../UV/OpticalEndpointFormSpin.lean) resolves precisely the particle projector. For the shifted form the embedding $J$ of the completion gives $R=JJ^*$. Lean [proves](../UV/OpticalEndpointFormHamiltonian.lean) that $R(w+s u)=u$ defines a densely defined single-valued graph equal to its adjoint, with lower bound $1-s$.

**Which observables?** The [angular weight](../UV/OpticalEndpointDressedState.lean) is positive and dominated by the neutral one. Nonnegative, nonzero preparations in $L^2(r^4\,dr)$ therefore give [positive mass](../UV/OpticalEndpointDressedSector.lean) even with disjoint endpoint supports. The [real Maxwell average](../UV/OpticalEndpointDressedVacuum.lean) is finite and strictly positive. The [ordered graph bounds](../UV/OpticalEndpointDressedOptical.lean) use the interacting zero-charge determinant inside the radial integral. Charged endpoint tests keep both phases. Products, vacuum division and connected subtraction are controlled coefficient by coefficient. Convergence of the full electric series and isolation of an interacting ground state require further arguments.

### Continuous spatial graph densities at moving depth

The [continuum proposition](../paper/current/UV.tex#L22432-L22522) fixes both the hopping order and the electric order. Each connected component has one overall spatial translation delta. Remove it by grounding one vertex, choosing a marked vertex when sources are present. The [conservation equations](../UV/OpticalEndpointInfiniteConservation.lean) then determine the spatial tree momenta uniquely from the chord momenta. The temporal photon frequencies on the slab remain independent. Each closed charged trace also has its own real Fourier carrier and three-dimensional spatial carrier.

**Why a closed end is better behaved at zero momentum.** For a constant spatial test, the oriented displacements sum to zero on a closed spatial polygon. [Root subtraction](../UV/OpticalEndpointInfiniteRootedVisits.lean) holds simultaneously for the full product of the selected Wilson line integrals. The subtracted value at the root has no optical multiplier. Write $k=\lVert p\rVert$ and $w=e^{-a(r_t)k+i\nu t}$. At $0<k\le1$ the two terms in

$$
w e^{ip\cdot x}-e^{ip\cdot X}
=(w-1)e^{ip\cdot X}+w(e^{ip\cdot x}-e^{ip\cdot X})
$$

give a transverse gain $g=\min(1,\sqrt{\nu^2+k^2})$. The [remaining coefficients](../UV/OpticalEndpointInfiniteCorrections.lean) obey $|(w-1)/(wg)|\le (2+a_*+T)e^{a_*}$ and $k/g\le 1$. The [spatial difference](../UV/OpticalEndpointInfiniteSpatialWave.lean) is an integral along a unit segment with a displacement in direction $p/k$. The instantaneous primitive has just the endpoint difference and gains $k$. Open ends keep the original phase. The zero harmonic is omitted, including any bridge forced to zero by a source-free cut.

**How the estimate reaches the physical hop.** The [Fourier identities](../UV/OpticalEndpointInfiniteFourier.lean) turn displacement factors into spatial derivatives of the heat symbol, also for every unit projection of its vector part. The [scalar and Clifford visits](../UV/OpticalEndpointInfinitePhysical.lean) allow additional derivatives from rooting. Each derivative supplies $r^{\alpha/2}$, with the fixed heat coefficient in the seed. The [signs and powers](../UV/OpticalEndpointInfiniteWilson.lean) and [split factors](../UV/OpticalEndpointInfiniteRestored.lean) are restored at their actual times. The opposite orientation uses complex conjugation at the same paired frequency. The angular factors $e^{\pm i\ell\theta}$ multiply on the same path.

**Two high-momentum estimates.** For $k>1$, [display 478](../UV/OpticalEndpointInfiniteDisplay.lean) follows with explicit constants. The absolute transverse frequency integral contributes at most $4\pi k^{-3}e^{-a_{\min}k}/a_*^2$. Two possibly overlapping Coulomb intervals cost at most $2\pi k^{-2}\int_0^T e^{-2a(r_t)k}\,dt$. For the full product proof Lean also uses the strict margin in $P=(3+2b)\alpha/2<2$, with $b=0,1$ and $0<\gamma\le\alpha/2$. At $n$ photon lines put $\eta=(2-P)/2$ and $h=\eta/(4(n+1))$. The [visit bound](../UV/OpticalEndpointInfiniteToll.lean) absorbs up to $4n$ factors $r^{-h}$ into the radial majorant with exponent $P+\eta<2$. This leaves an integrable $k^{-3-h}$ spatial tail. The wider exponent enters only the estimate. The kinetic heat length, measured Maxwell field and path law are unchanged.

**The joint conclusion.** Below unit momentum, the spatial prices for zero, one and two open ends are respectively $1,k^{-1},k^{-2}$. The [two-tree integration](../UV/OpticalEndpointInfiniteFixed.lean) uses nonexceptional transfers. [Joint Schwartz packets](../UV/OpticalEndpointInfiniteSchwartz.lean) integrate the independent external transfers through exceptional sets. An auxiliary coordinate in that integration proof is removed by Fubini and positivity. It is independent of the physical temporal frequencies. The [trace](../UV/OpticalEndpointInfiniteClosed.lean) uses the translated Gaussian, the diagonal Fourier representation and an exact list of paired marks on each side. The [final theorem](../UV/OpticalEndpointInfiniteConclusion.lean) gives an absolute integral at most $C_\Gamma\lVert v\rVert_2\lVert w\rVert_2$ for the full radial and angular endpoint space. Products use independent loop variables and a single common history. This proves a density estimate at finite joint order. Summing all hopping orders after taking the spatial continuum, a thermodynamic limit and a scattering construction are separate questions.

### Moving charged slabs at arbitrary hopping strength

The [all-strength theorem](../paper/current/UV.tex#L20115-L20126) retains the finite torus, $T>0$, $m>0$, nonzero conserved angular charge and the free radial ground preparation. The [physical specialization](../UV/OpticalEndpointArbitraryResult.lean) takes $\tau(r)=\kappa r$ and $a(r)=r$. The two conclusions have different quantifiers. The full onsite vacuum matrix element is finite and positive for each real electric charge. The absolute graph bounds apply at each finite electric order, with **no** condition $2|g|<m$.

**Both hopping laws.** After the measured scalar primitive, the same real field multiplies every lift by its directed Wilson phase. A [fixed unitary](../UV/OpticalEndpointArbitraryFibre.lean) $i\beta\gamma_5$ exchanges the onsite bands and commutes with the spatial Clifford matrices. The [particle corner](../UV/OpticalEndpointArbitraryCorner.lean) gives a Hermitian representative of the derivative hop, with both original off-diagonal entries recovered by reversing the change of frame. The scalar hop uses one active coordinate. The [scalar](../UV/OpticalEndpointArbitraryHeatMark.lean) and [spinor](../UV/OpticalEndpointArbitrarySpinMode.lean) torus symbols follow by integrating all lifts. In a [marked derivative hop](../UV/OpticalEndpointArbitrarySpinMark.lean), differentiating the heat kernel introduces a unit-axis mark at zero transfer. Integrating out that extra fraction leaves precisely the requested Wilson fractions. The scalar primitive keeps the depth inside the time integral, including at open endpoints.

**The reference is invertible.** On the slab the two bare time kernels are $P$ and $-P^*$. The [terminal term](../UV/OpticalEndpointArbitraryBoundary.lean) in $P+P^*=2mP^*P+\ell^*\ell$ has a positive sign. With spatial kernel $K(t)$ Hermitian, write $U=PK$, $V=-P^*K$. Applying the [opposite real-part bounds](../UV/OpticalEndpointArbitraryJoint.lean) to a putative zero mode proves [injectivity](../UV/OpticalEndpointArbitraryKernel.lean) of $1-sUV$ for every $s\ge0$. Both factors are Hilbert–Schmidt. Reversing the time and spatial variables makes the cycles real, and [holomorphic reflection](../UV/OpticalEndpointArbitraryReality.lean) extends reality from small coupling. The [ordinary determinant](../UV/OpticalEndpointArbitraryDeterminant.lean) starts at one and cannot cross zero. Its two finite sections can be taken independently in any two bases.

**Variations.** For $A=UV$ and $R=(1-A)^{-1}$ the [relative determinant](../UV/OpticalEndpointArbitraryLink.lean) for a nuclear increment $B$ has ratio $\det(1-RB)$. Perturbing both blocks gives $B=\Delta U\,V+U\,\Delta V+\Delta U\,\Delta V$. Lean differentiates the [finite sections](../UV/OpticalEndpointArbitraryVariation.lean) by locally uniform convergence, obtaining $-D\,\mathrm{Tr}(RB)$ for the directional derivative of $D=\det(1-A)$. The inverse contributes $RBR$. [Repeated insertions](../UV/OpticalEndpointArbitraryJets.lean) remain finite sums of products of dressed traces and open entries. The [two-slot inverse](../UV/OpticalEndpointArbitraryFold.lean) is checked on both sides.

**One average.** Widening the derivative Gaussian gives an [integrable majorant](../UV/OpticalEndpointArbitraryEnvelope.lean) $\exp(CB)$ with the same radial powers $r^{-3/2}$ and $r^{-5/2}$ as in the graph estimate. This controls the [real Maxwell average](../UV/OpticalEndpointArbitraryAverage.lean) at arbitrary charge. At zero charge the [same determinant](../UV/OpticalEndpointArbitraryReference.lean) weights the [dressed graph](../UV/OpticalEndpointArbitraryJointCost.lean) and the vacuum. The graph rules retain every active closed line's own Fourier trace, the split single-contact term, both orientations of every photon, fixed-mode open ends and time tests. [Division and connected subtraction](../UV/OpticalEndpointArbitraryConnect.lean) follow the joint integration. The proof uses the slab transfer directly. Self-adjointness of a full interacting Hamiltonian in all angular sectors and convergence of the electric series are separate questions.

**The pathwise estimate at zero charge.** In the [moving vacuum calculation](../paper/current/UV.tex#L20213-L20230), the [incoming two-slot solution](../UV/OpticalEndpointIncoming.lean) starts in the occupied slot and is divided by its onsite vacuum factor. Each finite spatial product, its limit with the specified spin multiplicity, and the reference determinant are bounded in modulus by

$$
 \exp\!\left(C\int_0^T (1+X_t^{-5/2})\,dt\right).
$$

The [same constant](../UV/MovingVacuumPowerTransfer.lean) works along every admissible path for the given parameters. The [determinant bound](../UV/MovingVacuumPowerProducts.lean) even allows real charge. The [integrability proof](../UV/MovingVacuumPowerMoments.lean) uses the charged ground preparation with $j\ne0$ for every fixed power of this majorant. It makes no assumption of independence between visits to the same radial coordinate.

### Charged graphs in a magnetic bundle

The [magnetic proposition](../paper/current/UV.tex#L22072-L22091) asks for a bound with no spatial translation symmetry. The two [graph theorems](../UV/OpticalEndpointBundleResult.lean) quantify the constant **before** choosing the unitary transport or an orthonormal basis. They apply to the finite torus, finite slab, positive mass and optical powers of the charged action. Fix the electric order, the graph costs, the multiplier and probe bounds and the positive trace-class preparation. Each unnormalized coefficient has a common bound after taking out the classical action. Division by the vacuum is sector by sector.

* **Charged hops and tests.** In the measurable cell representation the [unitary transport](../UV/OpticalEndpointBundleTransport.lean) includes the bundle transition at each winding. The flat phase uses the complete lifted displacement $y-x+Lw$. Lean proves the [large gauge identity](../UV/OpticalEndpointBundleDeck.lean) separately for each $w\in\mathbb Z^3$. The lower block uses the adjoint even when a bounded source-independent matrix changes the upper kernel. The estimates take absolute values **before** summing over lifts. The [holonomy derivatives](../UV/OpticalEndpointBundleSection.lean) of charged tests inherit the endpoint transformation law, so their norms on one compact cell bound them on the cover. Scalar endpoint phases and the dynamical flat connection have separate [electric](../UV/OpticalEndpointBundleRephase.lean) and [rotor](../UV/OpticalEndpointBundleExternal.lean) insertions.
* **No momentum diagonalization.** For $U=PK$, $V=-P^*K^\dagger$ and $h=UVv$, the [dissipation estimate](../UV/OpticalEndpointBundleResidual.lean) gives $m\|h\|^2\le C\|v-h\|\|h\|$ with $C=\int\|K_t\|_{\rm HS}^2\,dt$. This proves injectivity and bounds the [Schur inverse](../UV/OpticalEndpointBundleInverse.lean) by $1+C/m$. The full inverse and the [boundary operators](../UV/OpticalEndpointBundleBoundary.lean) follow by block multiplication. A [single contact](../UV/OpticalEndpointBundleEdge.lean) is split into two Hilbert–Schmidt factors. No trace-class assumption is made on a single differentiated hop.
* **Every carrier and photon.** [Parseval](../UV/OpticalEndpointBundleFrame.lean) on slab functions extended by zero gives a tight frame with counting measure times $d\nu/(2\pi)$. Each internal gap has an independent variable. For $k\ge2$ the [absolute cycle inequality](../UV/OpticalEndpointBundleContinuousCycle.lean) bounds the integral by $\prod_i\|T_i\|_{\rm HS}$, and the [signed integral](../UV/OpticalEndpointBundleCycle.lean) recovers the trace. The [graph induction](../UV/OpticalEndpointBundleDiagram.lean) starts with actual marked kernels, open lines and cycles. Its constructors require no summability of a graph. The two incidence lists pair every photon once on each side, including [external packets](../UV/OpticalEndpointBundleJoint.lean). The [common envelope](../UV/OpticalEndpointBundleRay.lean) covers transverse, integrated scalar and harmonic marks. Its path cost absorbs the requisite finite powers alongside the exponential determinant majorant. The scalar estimate uses a dyadic maximum over interval endpoints before the carrier integrations.
* **Why the denominator cannot vanish.** Positivity of the integrated diagonal is a separate proof. [Cutting the slab](../UV/OpticalEndpointBundleGlued.lean) gives the two inward half determinants, one conjugated, times a mixed Gram determinant. For a stationary background the reflected [minor expansion](../UV/OpticalEndpointBundleLower.lean) bounds the diagonal from below by its empty minor. A zero would [force vanishing on shorter prefixes](../UV/OpticalEndpointBundleFlatNull.lean). On these prefixes the determinant tends to one, and the [short-time limit](../UV/OpticalEndpointBundleStrict.lean) recovers the pairing with every member of a dense test space. This contradicts a nonzero boundary vector. Integrating the initial holonomy and [summing the diagonal preparation](../UV/OpticalEndpointBundleTraceVacuum.lean) gives $Z_n>0$. The argument allows the individual path determinants to be complex. It does not assume a positive lower bound uniform in flux.

For $e\ne0$ and $L>0$ the [classical factor](../UV/OpticalEndpointBundleClassical.lean) $\exp(-T E_n)$, $E_n=2\pi^2|n|^2/(e^2L)$, cancels in $N_n/Z_n$ and contributes $-T E_n$ to the vacuum logarithm. The electric expansion is at fixed quantized background. No assertion about convergence of the infinite electric series or a Taylor expansion of a flux sum at $e=0$ is used.

### Ward contractions and directed continuation

The [equation ledger](equations-expanded.md) maps individual labels among the 758 equations. The [unnumbered display index](displays-expanded.md) lists all 1,117 occurrences and gives the current totals for verified, partial, unreviewed and external entries, as well as definitions and hypotheses. These counts overlap the named results. They do not measure the number of independent theorems. A proof mapping may reuse an existing Lean proof. The strict audit also reports the unresolved identifiers separately for each inventory.

**O-QED on a fixed support.** The [matter calculation](../UV/TrialMatter.lean) keeps the two spinor slots independent until imposing componentwise conjugation. Positive normalization preserves the source pairing and scales the doubled density by the specified factor. The [linear gauge](../UV/TrialGaugeFermion.lean) yields the ordered ghost term with a plus sign. The [two line formulas](../UV/TrialLines.lean) keep a common positive displacement, the running unit and the Maxwell sign. Their pointwise boundary statement excludes poles.

**Symmetrized trial.** The [Fourier insertions](../UV/TrialFourier.lean) and [Abelian contact](../UV/TrialLaplacian.lean) are derived for the covariant squares. The [printed vertex](../UV/TrialBallChiu.lean) agrees with the full Ball–Chiu expression for positive kernel mass, even on the equal-invariant locus. Its separate zero-transfer bubble has trace limit $-4e^2a^2$. At nonzero transfer the [Ward calculation](../UV/TrialWard.lean) gives the cubic law below for the specified commutator contact. The [spectral calculation](../UV/TrialSpectral.lean) transports the symmetrized operator under admitted gauge multiplications. The [mixed derivative](../UV/TrialVariations.lean) contains two ordered resolvent insertions and the mixed variation of the Laplacian itself. Differentiation under the circle integral follows from a [uniform bound](../UV/TrialContour.lean). The [first derivative](../UV/TrialVertex.lean) evaluates the spectral integral entry by entry, including repeated eigenvalues. Thus the displayed vertex follows from the same finite matrix action. In a constant background the [block calculation](../UV/TrialConstant.lean) transfers the earlier nonintegrability result to the actual trial derivatives. These calculations supply no continuum domain or interacting measure.

**What radial damping can leave behind.** Fix positive fermion mass and nonzero charge on one Euclidean sector plane. For a positive differentiable radial multiplier and a diagonal-continuous Ward vertex, the [tangential contraction](../UV/RadialWardPair.lean) at zero transfer is exactly $4e^2/(\|k\|^2+m^2)$ for every unit vector perpendicular to nonzero $k$. The [tensor estimate](../UV/RadialWardObstruction.lean) uses this pointwise choice to bound the sum of the absolute component integrals below by $cR^2$ on large four-balls. At fixed nonzero transfer the [two-profile identity](../UV/RadialWardCosine.lean) retains the ratio of the profiles. An eventual bound on $|rU'(r)|$ gives the quadratic lower bound for the absolute longitudinal contraction, including [local Dirac and radial power profiles](../UV/RadialWardLocal.lean). In both tests at least one component fails absolute integrability.

**Adding the specified contact.** For the square-root exponential with positive fermion mass and nonzero charge, use the manuscript’s differentiated Fourier conjugation law and the trace-log sign. The [two Fourier shifts](../UV/RadialWardContact.lean) give the contact at $k$. Adding the bubble routed through $k,k+P$ cancels its leading constant. Write $k=rn$ with $\|n\|=1$ and $u=n\cdot P$. For $P\ne0$ the combined real longitudinal contraction is

$$
\frac{4e^2 a e^{-au}}{r}\bigl(\|P\|^2-u^2\bigr)+E(r,n),
\qquad |E(r,n)|\le C/r^2 \quad (r\ge4\|P\|).
$$

The [error bound](../UV/RadialWardUniform.lean) is uniform over all unit directions. At positive depth a [positive-volume region](../UV/RadialWardCubic.lean) gives a cubic lower bound on the absolute integral. In fact, [both integrals](../UV/RadialWardSigned.lean) have the same leading term. Write $J_P$ for the displayed longitudinal contraction. There are constants $c>0$ and $D\ge 0$ such that for every $R>0$,

$$
\left|\int_{B_R}\operatorname{Re} J_P(k)\,d^4 k-cR^3\right|\le DR^2,
\qquad
\left|\int_{B_R}|J_P(k)|\,d^4 k-cR^3\right|\le DR^2.
$$

Here $c$ is the unit-ball integral of the leading homogeneous term. The integrand is nonnegative everywhere and positive near a perpendicular direction. The [integrated remainder](../UV/RadialWardIntegral.lean) uses local integrability of $\|k\|^{-2}$ in four dimensions. Thus angular averaging preserves the cubic divergence. The proof uses one common routing throughout. It rules out absolute integrability for this specific trial. A different measure, interaction completion or grouping needs its own analysis.

**Line and channel prescriptions at the same height.** With a common vectorial prescription, [Feynman combination](../UV/LockedFeynman.lean) preserves the full signed displacement and translates both running units. [Continuing the external invariant](../UV/LockedChannel.lean) instead yields the opposite displacement weighted by $x(1-x)$. The denominators differ for every $x\in[0,1]$ at positive height. The [massive tensor and Dirac calculations](../UV/LockedMassiveLines.lean) keep the same pole unit and both characters. These finite-height identities leave the zero-height limit as a separate question.

**Effective single block.** For positive mass and damping the directly convergent parameter domain is exactly $\operatorname{Re} z<4m^2$ when the real gap is required to be positive for all parameters. An [integrable envelope](../UV/LockedEffective.lean) justifies joint integration and extraction of the two characters. [Holomorphy and Euclidean matching](../UV/LockedEffectiveDomain.lean) hold on this half-plane. The result uses one effective multiplier after combining denominators. A product of two line profiles has a separate integral.

### From the source law to comparison integrals

**A single Gaussian field.** At fixed depth, let T be the transpose of the transfer P on the real test space. The [source calculation](../UV/JointGaussianBlocks.lean) proves the exponential moment for the combined test J + Tj. It derives the four covariance entries C, CT, PC and PCT without commuting C with P. In particular, two independent fields would lose the mixed terms. For a bounded covariance, contractive T and a jointly measurable realization, the [interacting estimate](../UV/JointGaussianNormalization.lean) controls the numerator after integration over one common depth. A finite nonnegative interaction gives a single normalizer in (0,1].

**Sharpness of a line estimate.** The [routing proof](../UV/LockedGraphRouting.lean) computes the Euclidean phase using the norm-one carrier on a fixed plane. For a finite positive depth law supported on the nonnegative axis without a zero atom, positive scale and d ≥ 0, the [selected line](../UV/LockedMomentThreshold.lean) is integrable exactly when its inverse moment of order 1 + d/2 is finite, for any real denominator mass. The logarithmic law at order 1 + D/2 therefore admits every degree through D and fails at every higher degree. A full graph may have additional damping. In the [two-loop example](../UV/LockedTwoLoop.lean) the third denominator gives a strict upper bound at each real external momentum.

**Depth variation and the Ward test.** The [derivative tail](../UV/LockedDepthTail.lean) controls all depths above a positive floor and bounded auxiliary masses. The [scalar bubble](../UV/LockedBubbleDepth.lean) uses the same depth for both lines. The [affine interpolation](../UV/LockedInterpolation.lean) has finite positive extended inverse moments only at the fully damped endpoint. For the Ward-compatible two-vertex term at fixed nonzero transfer P, [the uniform ray estimate](../UV/WardUniformRay.lean) bounds the error in the real contraction by C/r for every unit direction and r ≥ 4‖P‖. The combined trace-log estimate above treats the specified longitudinal contact separately.

**A rate decision.** For a simple matrix pole the [contour test](../UV/CertifiedRateDecision.lean) combines a complex boundary error and a separately certified first-order rate error. In the stated time convention, a rate interval entirely above twice the imaginary part of the baseline pole certifies decay. An interval entirely below it certifies growth. An interval touching that threshold gives no decision by this test. This argument does not infer complex error bounds from Euclidean data.

### Translation-invariant two-band matter loop

For positive mass and Gaussian width, Lean derives each fixed positive electric coefficient from the two translation-invariant vacuum symbols at arbitrary real hopping. The determinant ratio uses the **same scalar potential** in both factors. The pure onsite loop is subtracted at common four-momentum before integration. Spatial contacts occur only in the full determinant, with one power of the field per mark on a Wilson hop.

The proof cuts each Fourier orbit to a finite set of distinct translates of one continuous base momentum. As the set grows, the fraction of starting points lost at its boundary goes to zero along the constructed sequence. After integration over the base and division by the number of starting points, the trace converges to the conserved loop integral. This works even when the shifts generate a dense subgroup. Each surviving word is absolutely integrable over the original frequency and three spatial momentum components. The bound is independent of the shifts and unit polarizations at fixed degrees and scalar weights.

This is a coefficientwise result. It gives no convergence claim for the infinite perturbation series or for a further independent instantaneous Coulomb frequency. The latter can destroy absolute integrability. The finite slab and the translation-invariant vacuum are treated separately.

[Proposition](../paper/current/UV.tex#L42922) · [Log determinant](../UV/RelativeOrbitSeries.lean) · [Electric coefficient](../UV/RelativeOrbitExtraction.lean) · [Density limit](../UV/RelativeOrbitDensity.lean) · [Uniform bound](../UV/RelativeOrbitConclusion.lean)

### Carrier projections and kernel families

At positive height every scalar line retains its own normalized running unit on the fixed plane. In a finite product of such lines with nonzero axial momenta, a central multiplier preserves directed compression exactly when the multiplier is real or the product vanishes. For a general integrable carrier coefficient, compression after integration requires conjugacy of the two integrated projections. The finite-height criterion alone gives no product of distributional boundary values. [Character products](../UV/LockedCarrierProducts.lean) · [Vectorial lines](../UV/LockedCarrierLines.lean)

The seven kernel-family displays reuse the earlier scalar measure proofs with the intrinsic squared momentum of the fixed unit carrier. Lean identifies the sharp support gap of each strictly positive finite mixture, the endpoint of the power-kernel inverse-moment test, and the equality of the two half-stable moment formulas. A single theorem compares all five exponential-moment domains in the kernel table, including the closed upper endpoint for the massive square-root law. [Locked momentum and moments](../UV/LockedKernelComparison.lean) · [Exponential domains](../UV/LockedKernelDomains.lean)

### Ordered photon graphs and reflection positivity

**Ordered two-band source.** At positive widths $a,\sigma$ and $2|g|<m$, the per-volume matter logarithm has an absolutely summable marked hopping expansion. At every fixed electric order, the connected, bridge-free vacuum and two-point graphs converge absolutely over path displacements, durations and independent photon momenta. The transverse two-point sum is bounded by $C(\omega^2+|p|^2)$ for unit polarizations. With probes at $k$ and $-k$, the solved flow uses `r.injection (-k)`. This sign cancels the translation phases at every vertex. The proof also accounts for the Gaussian pair factors, connected projection and Fourier normalization after removing the overall momentum delta. It gives no convergence claim for the sum over electric orders.

[Proposition](../paper/current/UV.tex#L42759) · [Signed balance](../UV/OrderedMaxwellBalance.lean) · [Graph coefficients and bound](../UV/OrderedMaxwellAssembly.lean) · [Independent path weights](../UV/OrderedMaxwellPaths.lean)

**A bounded witness at every positive coupling.** In the switched scalar model with positive mass and heat lapse, the full normalized quartic law fails reflection positivity for every $\lambda>0$. One compactly supported boundary smear at strictly positive times suffices. Gaussian translation turns the reflected expectation into a difference of four partition functions. As the probes approach the reflection plane, shifts of the same sign suppress the integral and opposite shifts recover the positive partition. At finite concentration the difference is already strictly negative. Clipping the test at a finite level preserves that sign. This proof uses the ordinary boundary field alone and is independent of the proposed time-zero conditioning argument. The obstruction concerns this specific isotropic heat-sampled scalar interaction.

[Proposition](../paper/current/UV.tex#L25844) · [Gaussian translations](../UV/CarrierCameron.lean) · [Strict contrast](../UV/CarrierShiftContrast.lean) · [Bounded witness](../UV/CarrierReflection.lean) · [Independence of the field version](../UV/CarrierReflectionVersion.lean)

### Heat-link determinant and sources

**Paired spectrum.** For positive width and mass and a real periodic background, the independent chiral sections have a basis-independent limit. Lean computes it as $\prod_{j}(1+t_j^2/m^2)$ over positive singular values, proves equal multiplicities at the two signs and bounds the product between $1$ and $\exp(H_a^2/(2m^2))$. The Gram operator has a nuclear expansion. Given any nuclear representation of the full skew block in these coordinates, the ordinary Fredholm determinant agrees with this limit and with the Gram determinant. The projected inverse is exactly the inverse of the plus Schur complement. For a smooth periodic Wilson background the [full four-spin construction](#full-heat-link-determinant-and-real-charge-derivatives) provides this representation directly.

[Product](../UV/HeatLinkOrdinaryProduct.lean) · [Multiplicity](../UV/HeatLinkChiralPairs.lean) · [Block inverse](../UV/HeatLinkPairedSchur.lean) · [Fredholm identity](../UV/HeatLinkSchurFredholm.lean)

**Two different parameters.** On the period-$2\pi$ Maxwell torus with zero mode fixed, the paired vacuum, charged inverse minors and photon probe share a single random field and a common finite normalization of at least one. For fixed real electric charge the normalized coefficients are entire in the complex photon probe amplitude. They and all their photon-amplitude derivatives are [smooth in real charge](../UV/ZeroSmoothSource.lean). For finite Fourier probes, the [coefficient theorem](#from-the-heat-link-source-to-the-graph-coefficients) identifies each electric Taylor coefficient with the corresponding unrestricted graph expansion.

[Partition](../UV/HeatLinkFixedSource.lean) · [Normalized source](../UV/HeatLinkFixedProbes.lean) · [Charge continuity](../UV/HeatLinkChargeContinuity.lean)

**Soft photon lattice limit.** For continuum charged vertices, fixed tests, nonzero tree routings and vanishing affine offsets, the lattice sum minus the corresponding moving continuum integral tends to zero even after division by $|p|^2$. This includes the lowest nonzero external modes as the mesh shrinks. The [complete graph proof](#a-common-soft-coefficient-for-the-continuum-and-the-torus) derives the charged replacement and the common soft coefficient at arbitrary finite order. [Lattice estimate](../UV/SoftTorusPhotonLimit.lean)

### Charged loops, normal spin and current coefficients

**Charged windings.** For a positive circle length $L$ and mass $m$ (including $m=1/L$), every fixed external-field coefficient restricted to nonzero winding is absolutely integrable, even after any finite number of normal holonomy derivatives. The product measure includes the winding count, proper time, ordered times, loop momentum and independent external transfers. Lean squares the coupled Fourier slash and extracts the square-free coefficient in independent formal amplitudes. That step keeps the two linear terms, the ordered two-field contacts and all their placements. A translated Gaussian estimate is uniform even when free periods vanish. The zero-field density per volume is $4/(4\pi t)^2$. In the complete trace the bare magnetic $B^2$ coefficient still diverges at every holonomy. The result gives no convergence claim for the infinite series in the external field. [Expansion](../UV/WindingDiracExpansion.lean) · [Coefficient extraction and magnetic divergence](../UV/WindingDiracCoefficients.lean) · [Joint integral](../UV/WindingDiracTrace.lean) · [Free density](../UV/WindingDiracVacuum.lean) · [Position-space potential](../UV/WindingDiracPotential.lean)

**Normal spin.** For a positive gap $\delta=\operatorname{dist}(\eta_\perp-qa_0,\mathbb Z)$, the weighted squared Hilbert–Schmidt norms summed over every angular mode and both chiralities are bounded by $Ct^{-1}\exp(-k t^{-3/5})$ near zero. This is integrable against $\mathrm dt/t$. Lean proves closability of the Pauli form on the compactly supported core with the Dirichlet outer endpoint. Orthogonal projection gives a compact resolvent and a unique spectral heat evolution with nonnegative decay rates. The comparison uses the actual torus determinant. [Spectral construction](../UV/SpinGapExistence.lean) The bounding spin structure with trivial limiting holonomy gives gap $1/2$. [Complex form](../UV/SpinGapDirac.lean) · [Heat comparison](../UV/SpinGapOrder.lean) · [Full sum](../UV/SpinGapConclusion.lean)

**Mass-shell current.** The smeared exterior-algebra vacuum determines the diagonal momentum measure and sign for each surviving Wick matching. The shell factors retain the signed sector-plane prescription. At $N\ge2$, compact-time classical Schwartz sources give finite integrals over the original charged spatial momenta and ordered vertex times. The signed and absolute coefficients both have cutoff limits. [Continuum vacuum](../UV/ContinueCarrierContinuumFock.lean) · [Current coefficients](../UV/ContinueCarrierCurrentVacuum.lean)

**Complete hopping vertices.** At positive widths and $2|g|<m$, the connected graphs in the joint hopping proposition admit a single absolute integral over every independent photon four-momentum and one charged four-momentum per loop. The bound sums over placements and hop counts. The spatial continuum result uses the no-internal-photon-bridge condition. The torus result removes the spatial Gauss zero mode. Multiple insertions on a single carrier interval are combined before the frequency estimate. [Placement identities](../UV/PhysicalHoppingIdentification.lean) · [Continuum and torus graph bounds](../UV/PhysicalHoppingGraph.lean)

**Open charged paths on the torus.** Each path with $n$ hops contributes $n+1$ carrier intervals. At zero hops the single interval still accepts all scalar insertions. The graph estimate now covers any finite number of such paths, closed loops, photon bridges and fixed charged endpoints. At fixed volume it is uniform in external momenta and integrates against packets of finite absolute weight, including Schwartz packets. [Position identity](../UV/PhysicalOpenIdentity.lean) · [Graph theorem](../UV/PhysicalOpenGraph.lean) · [Packets](../UV/PhysicalOpenPackets.lean) · [Zero hops and finite sums](../UV/PhysicalOpenOrders.lean)

**Soft photons on the continuum chart.** For the charged heat link at $a,m>0$, each unit-polarized leg of the complete relative determinant vertex contributes a factor $e^{-a|p|}\min(1,|p|)$ to the bound. The proof retains the contacts when varying the inverse and identifies the marked logarithm at conserved momenta. In particular the finite-order proper two-point response is $O(|p|^2)$ at zero. [Relative trace-log Taylor coefficient](../UV/HeatLinkRelativeTaylor.lean) · [Mass primitive and cyclicity](../UV/HeatLinkLogBridge.lean) · [Graph theorem](../UV/HeatLinkLogSewing.lean)

**Mixed open and closed graphs.** [The common-sink corollary](../paper/current/UV.tex#L8131) now covers every finite continuum graph in its stated class. Identify the open chains with a single root. If deleting any one photon edge leaves the graph connected, the photon variables and both $L^2$ packet factors on every open chain have one joint absolute bound. External photon transfers are fixed and may be exceptional. This includes self-contractions and parallel edges.

The proof uses [two incidence bases](../UV/CommonSinkBases.lean). An edge constrained in both routings has two closed ends. A closed end supplies a soft factor that cancels one inverse power of momentum. Each remaining singular factor can thus be assigned to a free chord in one routing. [Changing coordinates](../UV/CommonSinkCharts.lean) preserves integrability, so the [squared edge bound](../UV/CommonSinkEdges.lean) controls all simultaneous soft and hard regions. [Signed closed slots](../UV/CommonSinkVertices.lean) conserve momentum, and [a single assignment of open contacts](../UV/CommonSinkOpenSlots.lean) uses the same photon variables. The [sewing proof](../UV/CommonSinkSewing.lean) also shows that a zero internal transfer occurs only on a null set. A bridge could force a transfer to vanish identically. The theorem uses complete logarithmic vertices and positive widths throughout.

**Heat-link action and zero response.** The [real curvature contraction and the two charged blocks](../UV/HeatLinkArrowAction.lean) produce the mass plus the straight Wilson integral after the chirality row substitution. For the [zero-transfer formula](../UV/HeatLinkZeroResponse.lean), the normalized four-spinor determinant is a positive scalar. Its log Hessian has [an absolutely convergent integral that vanishes by integration by parts](../UV/HeatLinkZeroIntegral.lean). The complete two-leg vertex independently vanishes by the soft bound. This cancellation concerns the continuum value at zero. It leaves open the finite-volume limit of the response divided by squared momentum.

### Further estimates and open questions

For the marked curvature trace on the stipulated flat four-torus, the normalized ground-state integral and every individual bare graph are finite when $p=d-1>6$, or when $p=6$ and $2|j|/p>3V/(16\pi^3)$. The proof extracts the actual vector and ghost words from the Hessian, keeps both ends of each contact, and derives the Wick pairings with fixed external modes. Absolute integrability covers the charged and photon momenta and all proper times together, including vacuum graphs. [Ordered Hessian expansion](../UV/MarkedRootDuhamelSource.lean) · [Raw graph integrals](../UV/MarkedRootDuhamelFullSource.lean)

For the optically calibrated spinor at nonzero hopping velocity, the separated $g^2e^2$ transverse-current coefficient has a positive atom at $E_*=2m+\lambda_\ell-\lambda_0$ for each integer angular character. The proof constructs the radial ground, projects the actual current onto it, and controls the complete spectral measure with all spin and momentum channels. It gives positive weight at $E<|P|$ whenever $|P|>E_*$, in the box and per unit volume in the continuum. This tests forward-cone support of the perturbative coefficient. [Source order](../UV/OpticalCurrentOrderSelection.lean) · [Full spectral measures](../UV/OpticalCurrentPhysicalSpectrum.lean)

On the spatial torus, the smooth Gauss constraint characterizes the occupied-state phase over each transverse representative. The unitary identification preserves the Wilson hop and its adjoint, both closed normal electric derivatives, the transverse Maxwell form and the matrix elements of dressed probes. The longitudinal electric energy gives the full Coulomb multiplier $e^2 e^{-2a|p|}/(2V|p|^2)$ for every nonzero mode, including charge self-terms. [Gauss constraint and Hodge splitting](../UV/MovingGaussPhysicalGauge.lean) · [Canonical electric energy and the closed Hamiltonian](../UV/MovingGaussReductionTheorem.lean)

For the straight Wilson hopping action at $\lambda=1/4$ on the infinite Euclidean plane, the full charged trace jets carry the original $\lambda^N/N$ and may be differentiated through the sum over positive hopping lengths. The logarithm of the Gaussian source cancels precisely the disconnected contractions. Deleting each internal photon in turn selects the proper two-point graphs, including self-contractions and parallel edges. For the ordinary transverse Maxwell field, each fixed-order contribution divided by $|Q|^2$ has a finite limit at $Q=0$, with tree value one. The hard graph estimate uses the manuscript’s infrared convention. [Trace derivatives](../UV/WilsonTraceSourceJets.lean) · [Logarithm and proper photon coefficient](../UV/WilsonProperSource.lean)

For a finite family of virtual edges with fixed auxiliary masses $M_j\ge0$, draw one positive depth $r$ and then draw each lapse $\lambda_j$ from its conditional heat law. For $u_j>0$, the joint moment $\mathbb E\prod_j\lambda_j^{-u_j}$ is finite exactly when $\mathbb E[r^{-2\sum_j u_j}]$ is finite. At positive selector parameters this holds at every finite order. At the gamma endpoint it holds exactly when $2\sum_j u_j<\vartheta$. For a graph with $L$ independent selected lines, inverse depth moments of orders $2L+\sum_j d_{j\alpha}$ suffice under the polynomial bound for the complete remainder, including unselected lines and contacts. The proof retains the routing determinant and Fourier normalization in the uniform bound over external data. [Conditional density and Bessel moments](../UV/ShiftedConditionalHeat.lean) · [Joint law and moment criterion](../UV/ShiftedJointLapses.lean) · [Selector thresholds and tails](../UV/ShiftedSelectorGraph.lean) · [Graph bound](../UV/ShiftedGraphBudget.lean)

For a normal path from zero to a recorded midpoint $y$ and back to zero, multiplying the two half-time heat densities gives $N_\mu(t)=(2\pi t)^{-1}\int e^{-y^2/t}\,d\mu(y)$. The constant parallel-transport phases cancel on the return. This same factor enters the quadratic magnetic response of the localized four-spinor trace and the specified gauge-root and ghost trace. For nonzero spinor charge, a finite positive midpoint measure $\mu$, and a zero-visit weight $c_0\ge0$, the Dirac coefficient is finite at the ultraviolet endpoint exactly when $c_0=0$, $\mu(\{0\})=0$, and $\int_{0<|y|\le1}|y|^{-2}\,d\mu(y)<\infty$. [Normal heat legs and both magnetic responses](../UV/MagneticMidpointReturn.lean)

For a finite normal block with a positive definite incoming covariance and an independent set of linear seam constraints, the joint law of the seam and the block disintegrates against the stated conditional mean and Schur-complement covariance. The outer seam integral retains its determinant-normalized Gaussian density. The residual covariance may be singular. Its complex exponential still has the bilinear Gaussian transform. Taking the modulus gives the difference between the phase-score and real-score quadratic forms. In the rotating two-loop example, the conditioned eigenvalues are $t\sin^2\theta$ and $3t$. If $\sin\theta$ is comparable to $t^\delta$ and the remaining density is comparable to $t^{\beta-1}$, integrability at zero holds exactly when $\beta>6+h+(4+2h)\delta$. [Conditional law](../UV/SewnGaussianConditioning.lean) · [Seam density](../UV/SewnGaussianDensity.lean) · [Affine scores](../UV/SewnGaussianScores.lean) · [Endpoint criterion](../UV/MovingGaussianSeamCost.lean)

Selecting finitely many edges from the full shared-depth law gives the exact joint inverse-lapse moment, including the case in which it is infinite. For the cubic density $3r^2/R^3$ on $(0,R)$, each of two edges has $\mathbb E[\lambda_j^{-1}]=3/(2R^2)$, while $\mathbb E[\lambda_1^{-1}\lambda_2^{-1}]=\infty$. One can therefore lose a two-loop budget even though each one-edge test passes. [Joint moments and counterexample](../UV/SharedDepthPowerBudget.lean)

The one-spinor magnetic proper-time calculation now uses the four spin components of the local Euclidean Dirac square and scalar Landau heat traces localized to a common physical region. With $0<\delta<T$ the quadratic coefficient in the relative action density is $e^2/(24\pi^2)$ times $\int_\delta^T e^{-tm^2}\,dt/t$. A separate calculation for transverse gauge-root probes derives both routed Fourier vertices, their quadratic contact and the coefficient of the logarithm after averaging the real normal background against a common probability law, with no moment hypothesis. For the latter calculation, the proof starts from the two time-ordered Duhamel insertions. Its identification with a derivative of an independently constructed perturbed semigroup is open. [Local Dirac trace](../UV/RawDiracMagneticTrace.lean) · [Transverse root pair](../UV/TransverseRootHeat.lean)

For a massive scalar with a fixed positive Poisson-transfer depth, one continuum probability space carries both the boundary field and its smoothed point field. The switched Wick quartic gives a normalized probability law for every $g\ge0$. At the same time its normalized boundary reflection form has a strictly negative right derivative at zero for independently chosen positive-time tests. For sufficiently small $g>0$ this gives a negative reflection form. The unsubtracted quartic also has a negative right derivative, with coefficient $-v_r/2$ multiplying its two transfer factors. [Partition bounds](../UV/WickContinuumBounds.lean) · [Reflection tests](../UV/WickBoundarySlope.lean)

On the rotational normal chart the torsion-free connection and its curvature give the action $\int_0^1 |f''|^2/f\,dr$. For the comparison normal photon, Fourier orthogonality and normal Plancherel give the local quadratic form on the finite torus Fourier and Schwartz normal test fields, with all eight terms when the normal dimension is three. For the directed two-point source, the finite-height reconstruction retains both characters and the normalized running vector. Reduction to one sheet requires the reflection relation. [Rotational action](../UV/RotationalNormalCurvature.lean) · [Normal photon](../UV/NormalPrecisionAction.lean) · [Directed source](../UV/SectorPlaneCharacterReflection.lean)

On the mean-zero four-torus, Lean now derives both short-depth coefficients from the momentum sums. For $n$ color channels, $\ell^4[-\log H_\infty(\ell)]$ tends to $(45\pi^2/64)n\zeta(5)$, and $\ell^2\sum_{k\ne0}K_\ell(k)$ tends to $\pi^4/24$. The cell estimate gives an integrable bound even at the inverse-square singularity. For a nonzero color bracket, the first vacuum coefficient in the depth-dependent kinetic Gaussian consequently grows as $\ell^{-4}$, with leading constant equal to half the squared color bracket times $(\pi^4/24)^2$. [Lattice limits](../UV/CurvatureDepthLattice.lean) · [Radial constants](../UV/CurvatureFermiIntegrals.lean)

For a covariance and its analytic reciprocal near an isolated mass shell, the value and derivative matching conditions characterize a simple pole of the stated residue. The proof reconstructs the analytic remainder and extracts the two independent residues along the vectorial pole prescription. Given scattering limits on a positive-residue physical channel, the signed unit normal carries the Klein–Gordon pairing to the incoming and outgoing sector-plane endpoints. [Local poles](../UV/SectorPlaneLaurentMatching.lean) · [Physical endpoints](../UV/SectorPlaneLSZSurface.lean)

For a positive depth selector, a finite product of uncut transfers uses one common draw. At equal positive spectral arguments, the joint average strictly exceeds the product of the two marginal averages. For commuting source variations, differentiating a complete pushed-forward weight gives the grouped Hessian under dominated differentiation. For an integrated weight with a nonzero complex body, an explicit finite polynomial in its nilpotent part supplies the local logarithm. The score form additionally requires local microscopic logarithms almost everywhere and separate integrability of the two score terms. [Depth selector](../UV/SelectorDepthConcentration.lean) · [Source variations](../UV/PushforwardSourceHessian.lean) · [Local logarithm](../UV/PushforwardBodyLog.lean)

The positive flat bulk comparison gives a weak inverse of its normal action including the conditional Dirichlet covariance. At fixed positive depth the diagonal falls as $1/(2\beta\sqrt{x})$, while the boundary covariance falls as $1/x$. At zero normal frequency an anchored boundary gives the finite image term $\min(r,r')/\beta$. If the boundary stiffness also vanishes, point evaluation at the boundary is unbounded in the gradient energy. [Weak action inverse](../UV/PositiveBulkGreenForm.lean) · [Limits](../UV/PositiveBulkGreenLimits.lean)

The positive normal comparison now has a common spectral test for its virtual orderings, retarded boundary response and vacuum noise. Under $\beta>0$ and $0<m_b^2<M^2$, the two directed layer orderings sum to $2\pi$ times the tested spectral entry, including its discrete mode and continuum. The boundary Stieltjes integral yields the analytic retarded propagator throughout the upper frequency half-plane. Its two frequency rims give the continuum noise with the shell Jacobians at fixed spatial momentum. A smooth nonnegative packet in the gap has zero continuum noise and strictly positive total noise from the bound mode alone. These conclusions concern the specified positive comparison action. [Layer contour](../UV/PositiveLayerContour.lean) · [Retarded response](../UV/PositiveBoundaryRetarded.lean) · [Noise and bound-mode witness](../UV/PositiveBoundaryNoise.lean)

For a centered conditional Gaussian field with a shared random depth, the connected fourth moment on a single test equals $3\operatorname{Var}(v)$, where $v$ is its conditional variance. If the two-point correlation decays at each depth almost surely and $v$ is square-integrable, the covariance of the squared fields tends to $\operatorname{Var}(v)$. This limit is strictly positive for a flat massive packet carrying nonzero-momentum weight and a nondegenerate depth law. The two transfer factors that determine $v$ use the squared norm on the locked unit sector plane. [Shared-depth proofs](../UV/SharedDepthSourceClustering.lean)

Additional equation proofs cover the reduced Hessian obtained by differentiating a stationary eliminated branch, the Fourier delta of the locked coordinates, and the strongly continuous unitary translation in oriented GT. For a positive physical one-particle residue, the inverse-square-root normalization acts on the positive eigenspaces. Its invertible extension fixes the kernel. Preserving the physical source pairing then fixes the source transformation to be the inverse adjoint. [Stationary Hessian](../UV/StationaryActionSchur.lean) · [Locked Fourier coordinates and translations](../UV/LockedFourierTransport.lean) · [Residue normalization](../UV/PhysicalResidueProjectors.lean) · [Source duality](../UV/ResidueSourceDuality.lean)

Seven labeled equations now have proofs for the closed-contour comparison on a fixed sector plane. In the physical GT coordinate, ordering the same two bosonic fields in opposite directions gives a sum equal to the two Wightman functions, also at equal GT. Smearing and ordering can give different results. A real kernel that exchanges two GT slices gives a discrepancy of $2i$ for two Pauli operators in a vector state. The free scalar greater function selects positive oriented momentum in each sector, and full momentum reversal supplies the other sheet. [Ordering and transfer](../UV/SectorPlaneContourOrdering.lean) · [Physical sheets](../UV/SectorPlaneContourSpectrum.lean)

For mass $m>0$ and depth $a>0$, each canonical virtual ordering has a distributional limit on compact Lipschitz four-momentum tests. Both the square root and the pole use the same finite-height vectorial displacement. On the timelike chart their sum has principal-value weight $-2\sin(a\sqrt{w})$ and shell weight $2\pi\cos(am)$. The physical free sum has only the shell weight $2\pi$. For **every** such $a,m$, Lean constructs a smooth compact test with zero physical sum and a strictly positive physical-minus-virtual difference. The test detects the discrepancy even at $\cos(am)=1$. A physical interpretation of both virtual orderings with the undressed Wightman functions would therefore require a correction. The identity fixes its sum and leaves the individual corrections and the construction of an interacting state open. [Virtual boundary limits](../UV/SectorPlaneVirtualContour.lean) · [Smooth test](../UV/SectorPlaneContourWitness.lean)

The free-outer-slope corollary now has a proof for the minimizing profile specified by the manuscript’s quadrature. In a nonzero angular sector, the same lowest radial state gives a finite, positive free normalization and an absolutely summable momentum integral for every fixed bare electromagnetic graph with fixed Fourier probes. This holds on the full reciprocal lattice of a fixed flat four-torus at positive mass, with a shared proper radius, charged lapse $\sigma^2=\kappa r$ for $\kappa>0$, and the Maxwell zero mode fixed. [Graph and normalization proof](../UV/FreeSlopeGraphs.lean)

Three separately indexed equations give quantitative tests of these preparations.

- For any admissible finite-curvature radius profile $f$, the normalized charged ground density divided by $f(r)e^{-2|j|s(r)}$ tends to a finite, strictly positive constant. The optical distance $s(r)$ is measured to any fixed interior radius. [Conformal density proof](../UV/ConformalGroundDensity.lean)
- For the fixed-slope quartic surface $f(r)=r^4$, the short-return limit is $L^{3/5}\log[L N_j(L)]\to-5|j|^{2/5}/3$. Its coefficient comes from radii near $(|j|L)^{1/5}$. [Return-rate proof](../UV/QuarticReturnRate.lean)
- For the two-band normal preparation, the marked response approaches the uncut nodal value exactly when $\sin^2(\theta_\delta/2)=o(\sqrt{\delta})$. Every relative phase gives the same Fourier modulus at every momentum, even when the cutoff responses to the magnetic probe differ. [Phase criterion](../UV/BoundaryPhaseCriterion.lean)

Four more labeled equations establish ring estimates for two quadratic transverse photon models. In the first model, the total spectral weight and first two moments of the measured pair continuum fix the squared mass of one massive neutral pole and the residues of both neutral atoms. Transferring its weight into that continuum preserves a positive spectral measure for every coupling fraction $0\le g\le1$. The exact signed remainder and a finite third moment give an absolutely finite four-dimensional radial integral at every positive ring order, including the linear trace and rings of the relative inverse action. The dynamics needed to produce that spectral transfer from charged states remain open. [Moment matching](../UV/PhotonReservoirMoments.lean) · [Spectral representation and signed error](../UV/PhotonReservoirTransfer.lean) · [Ring integrals](../UV/PhotonReservoirRings.lean)

In the second model, all insertions on a ring share the same depth $r=-\log U$, with $U$ uniformly distributed. Lean evaluates the expectation of the entire product, then proves absolute radial convergence at every positive order for $L>0$. The result concerns this prescribed Gaussian comparison and its shared-depth trace. [Shared-depth proof](../UV/PhotonLogDepthRings.lean) · [Manuscript discussion](../paper/expanded/UV.tex#L33245)

Four labeled equations test the photon that actually joins two insertions. With a fixed readout and the same record on both insertions, the fourth moment of the readout and the squared Hilbert–Schmidt norm of the insertion bound its first covariance change. A nonzero positive massive band at leading order then forces at least logarithmic radial divergence for a formerly purely massless photon, for every constant variation of its residue. For a general positive joint law the intensity covariance matrix bounds the response to a normalized source by its score variance, even with correlated intensities and a singular matrix. [Physical readout](../UV/PhotonSewingPorts.lean) · [Occupied-band proof](../UV/PhotonPositiveBand.lean) · [Covariance and variance bounds](../UV/PhotonIntensityCovariance.lean)

For the Jacobi model the normal continuum is retained in the determinant. Turning on its single bond with strength $g b_1$ gives the exact resolved determinant $1-g^2 b_1^2 a(X)t(-X)$. For one real transverse component the term of order $g^2$ has leading radial density $-g^2b_1^2/(32\pi^2X)$, giving a logarithmic divergence. Attenuating just that bond gives a second test. If the resolved logarithm is absolutely integrable in the ultraviolet and the massive photon readout has a positive spectral measure, the measure can charge only the two free Jacobi nodes, with their original weights. Lean recovers moments of orders zero through four from the readout itself. [Finite-rank determinant and inverse column](../UV/PhotonJacobiBond.lean) · [Ultraviolet cost](../UV/PhotonJacobiUltraviolet.lean) · [Two-node spectral obstruction](../UV/PhotonJacobiReadout.lean)

On the four-dimensional Euclidean sector plane, the projected vector propagator and the local Proca inverse agree on every conserved unit polarization. The internal trace also probes the longitudinal direction at the shifted momentum. For each pair of positive squared masses $s,r$, the zero-transfer contact cancels the bubble pointwise at $p=0$. At $p\ne0$ the full trace has radial density tending to $3\lVert p\rVert^2/(256\pi^2sr)$ per $dX$, where $X=\lVert q\rVert^2$. The positive limit yields a quadratic ultraviolet divergence in a momentum cutoff even with the contact included. [Propagator and trace identities](../UV/ProcaPlaneTensor.lean) · [Angular coefficient and nonintegrability](../UV/ProcaUltraviolet.lean)

The charged Dirac density has unit charge at zero transfer when the elastic blocks are ordinary and only the pair blocks carry the A4 mark. With the common spatial mark stripped, the commutator of opposite transfers has zero positive-band coefficient for a particle at rest. Along $k=p=t\hat n$ that coefficient tends to $1/2$ in every spatial unit direction for positive mass and depth. This gives a momentum-dependent obstruction to commuting charge generators built from this density alone. A separate kinematic identity applies when both bands use the same invariant mark. At equal relative rapidity the elastic and pair arguments give exactly the same normalized 248-dimensional ball characteristic, including at threshold. [Density and projectors](../UV/DiracDensityAlgebra.lean) · [Large-momentum limit](../UV/DiracDensityBoost.lean) · [Crossed marks](../UV/DiracCrossedMark.lean)

For either on-shell leg of mass $m>0$, projecting the normalized 248-dimensional A4 ball into that leg’s rest space gives the same signed form factor $H$ on the elastic and pair rays. For a pair with $S=Q^2$, the independently constructed rest frame has unit velocity $Q/\sqrt S$. Its projected displacement gives exactly $H$ when scaled by $L\sqrt S/m$. A spacelike transfer has a different stabilizer. Invariance under its boosts rules out a probability on future timelike normals and forces an orthogonal displacement to vanish almost surely. [Charged-leg measurement](../UV/RestShellKinematics.lean) · [Pair rest frame](../UV/RestShellPair.lean) · [Spacelike obstruction](../UV/RestShellSpacelike.lean)

In every ball dimension $n\ge5$, sampling four Euclidean sector coordinates and a fifth orthogonal unit coordinate from the same draw gives the characteristic at $L\sqrt{X+X^2/(4m^2)}$, where $X=|Q|^2$. In dimension 248 its entire continuation recovers $H$ on both physical rays through either character of the original vectorial pole prescription. The one-photon matrix vertex obeys the free Ward identity and its physical spinor matrix element equals $H$ times the Dirac current. For sufficiently small nonzero transfer and small $|P\cdot Q|$, its norm on a transverse unit polarization stays at least $1/2$ at arbitrarily large loop momentum. Establishing convergence of a complete graph would also require its propagators and contact contributions. [Joint shell integral](../UV/RestShellFiveCoordinates.lean) · [Orthonormal frames](../UV/RestShellFrames.lean) · [Ward vertex and lower bound](../UV/RestShellWardVertex.lean) · [Physical spinors and vectorial pole](../UV/RestShellPhysicalCurrent.lean)

For a positive-mass charged pair, the Dirac and Pauli spin amplitudes in an orthonormal beam frame give the integrated Sachs weights $2\tau:1$, with $\tau=S/(4m^2)$. Adding nonnegative weight from other final states gives a lower bound on the inclusive spectrum on either rim. A chiral mass shift $v$ mixes the magnetic insertion with a longitudinal spin singlet. Including that singlet gives the complete shifted density and makes its derivative strictly negative for every nonzero pair of complex couplings and every $0<v<S/4-m^2$. The derivative is integrable at the closing threshold. At positive depth the two-record A4 weight makes the integrated loss strictly smaller than the contribution required by the unshifted open pair. This rules out satisfying the optical lower bound by tuning the magnetic coupling in this particular weighted-cut model. [Angular and pole spectra](../UV/PauliCutSachs.lean) · [Rotated spin amplitudes](../UV/PauliCutTwist.lean) · [Strict weighted deficit](../UV/PauliCutDeficit.lean)

For the rectangular insertion, integrating the radial Hessian along the continued equal-mass line gives all its entries, including the vanishing mixed components. Coupling this tensor to an ordinary unit Dirac pole gives different transverse and longitudinal magnetic factors. Their contribution to the open pair is $12\pi^2\rho_{\rm pole}=\beta(|1+\kappa_T|^2+|1+\tau\kappa_L|^2/(2\tau))$. This is the pair contribution that a positive inclusive spectrum would have to accommodate. The calculation uses the physical unit spatial directions, and the A4 mark and its first two derivatives have the stated boundary values through both characters of the sector plane’s vectorial pole displacement. [Rectangular Hessian](../UV/PauliRectHessian.lean) · [Tensor contraction](../UV/PauliCutSachs.lean) · [Unit polarizations and pole limits](../UV/PauliCutPlane.lean)

The coherent harmonic normal boundary state has unit squared weight up to the squared-mass shift $a=R^2$, followed by $a^2/v^2$. Its resolvent logarithm is exactly an average of heavier logarithms with probability density $2a^2/v^3$ on $v>a$. For $R=m$, this changes the optical comparison at one loop. In both the Dirac two-current channel and the equal-helicity two-photon channel, the closed cut equals the open light-pair weight for $4m^2<S\le8m^2$. Above $8m^2$ the heavy terms contribute strictly positive weight to the subtraction. The two-current ratio then lies in $[(\tau-1)^{-2},1)$, where $\tau=S/(4m^2)$. These results use the stated mass-derivative cut representation. The two-photon calculation integrates the cited Born angular law and controls the singular derivative at threshold. [Harmonic resolvent and mass law](../UV/HarmonicExitResolvent.lean) · [Two optical channels](../UV/HelicityMassCut.lean) · [Normalized two-current ratio](../UV/HarmonicPairRatio.lean)

Four named results now cover the formal electromagnetic coefficients of the massive Gaussian straight-chord action on a fixed flat four-torus. The source uses the transverse Maxwell field with its harmonic mode fixed, unit polarizations, and fixed Fourier probes. Lean expands the finite spinor determinant with its open endpoint minors, identifies the Fourier coefficients of the original Wilson chords, pairs the Maxwell insertions, and eliminates the charged momentum constraints. The resulting positive sum includes the entire reciprocal lattice. [Source coefficient](../UV/HeatLinkSourceMatrix.lean) · [Fourier identification](../UV/HeatLinkSourceIdentification.lean)

- For any nonzero integer angular charge, the radial Friedrichs form has a normalized positive lowest state throughout the power family $d>1$. In the quartic and sextic examples its squared density and one zero-field determinant give a common probability law for every fixed graph. [Ground state](../UV/PowerRadialLaw.lean) · [Two-chart result](../UV/HeatLinkSourceResults.lean)
- At positive mass and lapse exponent $α>0$, the free normalization is finite exactly for $d-1>2α$. In that range one bound controls short common lapse, independent photon-time restrictions, and large internal momenta simultaneously. Its constants may depend on the graph. [Short-duration proof](../UV/HeatLinkSourceWindows.lean)
- On the quartic chart the sharp short-time collar bounds hold for the full spin determinant, and the absolute graph sum has finite radial mass for a positive trace-class input and for every positive Gibbs inverse temperature. Sewing at a shared readout remains integrable as both radius and time approach zero, including for a bounded positive incoming density. [Fixed collar](../UV/HeatLinkSourceGibbs.lean) · [Joint collar](../UV/HeatLinkSourceJointCollar.lean)

For the charged radial preparation, the first inverse duration moment gives integrability of the inverse square of the **midpoint radius**. This is the quantity sampled by the marked Dirac test. With the zero-visit coefficient set to zero, the test is finite in the lowest charged mode, the Gibbs state at any positive inverse temperature in a single charged sector, and the Gibbs state summed over all nonzero charges. The charged Green basis now supplies all three preparations in the Wilson graph theorem, including the normalized heat sum over all signed nonzero charges. [Ground and thermal graph proofs](../UV/WilsonFiniteChargedFibre.lean) [Joint return law](../UV/CompletionChargedReturnJoint.lean) · [Marked Dirac test](../UV/ChargedPreparationMagnetic.lean) · [Manuscript proposition](../paper/expanded/UV.tex#L6057)


The [machine-readable expanded inventory](../claims-expanded.json) indexes the front matter and each of the 701 section, subsection, and paragraph headings by line range. The index locates independent derivations, comparisons, characterizations, and counterexamples. The [equation checks](equations-expanded.md) separately record the equations with cited Lean proof evidence. Coverage of a numbered result does not extend to nearby material.

The integration of the archived equation proofs gives fourteen individual mappings for the current edition. These cover signed routing, Cauchy–Binet and Cramer identities, the Gaussian moment and zero-momentum bubble, the Ward coefficient, the spectral-mass limit, fixed-sector coordinate covariance and its coincidence bound, the radial contact norm, and two finite-matrix pole estimates. For the Euclidean Fourier formulas the law and all momenta belong to one chosen sector. The numerical bubble uses the scalar Euclidean comparison and the prescribed virtual-line convention of that subsection. The four Ward table entries have errors below $5\times 10^{-13}$ at $a=m_e=1$ and nonzero charge. The [archived proof report](remaining-verification.md) and [current equation index](current-source.md#labeled-equations) identify the source and scope of each result.

The fixed sector-plane model retains the diamond `(s, b_s)` and its assigned geometric-time carrier as a vector of norm one. The branch, positive boundary height, fixed pole unit, and running unit occupy separate slots. The scalar pole inverse is checked in the literal carrier quotient and both characters keep their prescribed denominator sides. The real clock, cut, and spatial variables use the manuscript’s intrinsic formulas.

In the equal-component chart with $K$ GT axes, the Gram determinant of the $K-1$ coordinate differences is $K$. Lean checks on test functions that their product of Diracs requires the factor $\sqrt K$ to give arclength along the unit carrier. The formula includes $K=1$ and retains the affine sector offset and the three spatial coordinates. The matter action on each copy consequently carries one factor $\ell_{\rm GT}^{K-1}$ and the vector $\sigma_s\sigma_\epsilon\hat p_{0,\diamond}$. [Coordinate differences and arclength](../UV/SectorPlaneNormalCoarea.lean) · [Normal coordinates and directed action](../UV/SectorPlaneNormalAction.lean)

An independently varied field source pairs with a Dirac on its own copy. For a positive source density $r$, the factor $1/r$ in that Dirac cancels the density in the integration slot. A varying density gives square roots at both kernel endpoints. On a common differentiable operator domain, differentiation produces the commutator with $(\partial\log r)/2$ and the corresponding derivative of the inverse. [Source identity and kernel transport](../UV/SectorPlaneSourceDensity.lean) · [Density and operator derivatives](../UV/SectorPlaneDensityVariation.lean)

### Two qualifications found by proof checking

The scalar residue formula in the paragraph after the positive-boundary proposition requires a one-dimensional nullspace, or a corresponding condition on the selected direction. For the Schur inverse at a first-order pole with kernel projection `P`, Lean proves that the residue and the compressed temporal vertex multiply to `qP` in either order. A normalized positive two-atom measure exhibits the distinction. Along the equal-weight unit slot vector its measured residue is `3/4`, its reciprocal diagonal slope is `2/3`, and the product of its measured residue and its diagonal temporal vertex is `9q/8`. The scalar reciprocal slope is a sharp lower bound for the measured residue along any unit null vector. For an arbitrary self-adjoint boundary with a bounded resolvent at the real center, the prescribed positive-height characters give the same residue matrix. This matrix is the spectral atom of the same measure that gives both energy moments. On any unit slot the vertical limits measure a real weight in [0,1], even if continuous spectral weight accumulates at that energy. The scalar equality holds on a one-dimensional kernel or in the corresponding residue eigendirection. [Source paragraph](../paper/expanded/UV.tex#L10348) · [Measured counterexample](../UV/ContinueSourceReviewBoundaryResidue.lean) · [Unbounded matrix and rank-one identities](../UV/ContinueRealPoleResidue.lean) · [Sharp bound on any unit null vector](../UV/ContinueRealPoleDirection.lean) · [Two-character atom test](../UV/ContinueRealPoleAtom.lean) · [Spectral identification](../UV/ContinueRealPoleSpectral.lean)

For the invariant-current comparison with positive mass and depth, the total contact cost is finite exactly when `e = 0` or `N ≥ 2`, for positive integer interval count `N`. The one-interval divergence statement in the proof needs a nonzero charge, or applies to the coefficient of `e²`. [Source paragraph](../paper/expanded/UV.tex#L24168) · [Exact contact criterion](../UV/ContinueSourceReviewInvariantPair.lean)

The [two manuscript edits](../paper/expanded/verified-qualifications.patch) give sufficient hypotheses for the two sentences above. The archived TeX remains the reference for the audit.

### Multiplicity of arrows in the visit-cycle proposition

The proposition fixes finitely many charged slots. Its proof expands each diagonal Schur term as a finite sum of arrow paths. With countably many parallel arrows, one slot already gives a counterexample. On the $n$th orthogonal block of dimension $2^n$, let $A_n=2^{-n-2}I$, extended by zero on the other blocks. Each arrow is finite rank, its trace is $1/4$, and its operator norm is $2^{-n-2}$. The operator-norm sum is $1/2$. The pivot $I-\sum_n A_n$ is invertible. Its perturbation has infinite trace, so the ordinary Fredholm determinant is undefined. The determinants on the first $N$ blocks tend to zero. The [corrected statement](../paper/corrected/visit-cycle.tex) requires finitely many arrows in total. Its [full proof](../UV/VisitDeterminant.lean) permits infinite-dimensional slots and arbitrary real weights in the closed unit interval. [Proposition](../paper/current/UV.tex#L1686) · [Counterexample and determinant limit](../UV/ManuscriptReviewNovInfiniteArrows.lean)

Lean also checks the finite-graph step used in the correction. In any finite directed multigraph, a nonempty closed walk contains a contiguous simple cycle, including a self-loop. Its total weight is at least one under the printed cycle test. When the arrows act diagonally in a common orthonormal basis, their individual Schatten sequence estimates then imply an absolutely summable nuclear expansion of the product along the walk. For weights 0, ½ and 1, Lean also proves the nuclearity of each such product on a common ambient Hilbert space when the arrows do not commute. Independently chosen bounded factors can appear at each occurrence of an arrow. The [general argument](../UV/VisitSchatten.lean) uses dyadic approximations for different Hilbert spaces and preserves the sum of real weights up to the required threshold. It does not use a common singular basis. [Cycle extraction](../UV/VisitCycleWordWeight.lean) · [Diagonal products](../UV/VisitCycleDiagonalWords.lean) · [Noncommuting products](../UV/VisitCycleHalfWeights.lean) · [Summable nuclear costs](../UV/VisitCycleTraceRepair.lean)

For one charged slot, summable nuclear costs now give a nonzero ordinary determinant on the contraction chart in every complete Hilbert basis, including for noncommuting arrows. A separate limit theorem controls the trace-norm error when bounded factors move on both sides of a nuclear arrow. For two different slots with a nuclear arrow in one direction and a bounded return, one may cut off both spaces independently before composing the arrows. The two elimination orders converge to the same ordinary Fredholm expansion at arbitrary coupling. This remains true for arbitrary finite-rank orthogonal cutoffs converging strongly to the identity on each slot, even if their ranges rotate or their ranks decrease along parts of the exhaustion. The one-slot nuclear pivot also admits these cutoffs. On the chart `‖T‖ ‖S‖ < 1` Lean identifies it with the nonzero exponential of the trace-log series. For general finite networks on the stated contraction chart, [Schur updates](../UV/VisitElimination.lean) preserve the active row bound and [the same determinant limit](../UV/VisitExhaustion.lean) holds in every order. The [open coefficient](../UV/VisitBerezin.lean) is obtained from the normalized finite Grassmann integral. [One-slot determinant](../UV/VisitCycleNuclearPivot.lean) · [Moving factors](../UV/VisitCycleMovingFactors.lean) · [Cyclicity](../UV/VisitCycleTwoSlot.lean) · [Independent cutoffs](../UV/VisitCycleIndependentSections.lean)

### Divergent moments of a closed transverse return

On the fixed cubic spatial torus, an early lifted chord of displacement `√r y` has half-variance asymptotic to `‖y‖/(16π√r)` for each nonzero `y`. Lean bounds the full two-time transverse Fourier expression, including the negative cross term from the reversed chord. On a positive-volume window of base points and displacements, a real mode with nonzero winding and transverse unit polarization has squared measured chord of order `r`. [Manuscript proposition](../paper/current/UV.tex#L19290) · [Reverse chord and radial moments](../UV/ClosedReturnRadialObstruction.lean) · [Two-time Fourier sum](../UV/ClosedReturnFourier.lean)

The endpoint estimate takes place in the five-dimensional neutral ball. When `0 < a ≤ 1/16`, the heat scale is between `a` and `2a`, and both endpoints have norm at most `a/2`, the free Gaussian density minus its boundary-exit contribution is at least `384/π^(5/2)` for the exit laws specified in the proof. A second proof works on continuous paths with independent free Gaussian increments: the endpoint measure of paths staying within radius `3/4` dominates this constant times central volume, including after projection onto the radius. The estimate counts a path at its first exit on each time grid and then passes to continuous time. [Density comparison](../UV/ClosedReturnKilledHeat.lean) · [First-exit estimate](../UV/ClosedReturnDirichletPaths.lean) · [Gaussian increments and radial law](../UV/ClosedReturnGaussianGrid.lean)

For any positive history measure containing the specified two-hop endpoint contribution, the early radial factor, both lifted heat densities, and the two ground-state factors give a divergent tenth moment of the Wilson cost `Y` and a divergent twelfth moment weighted by the squared measured chord `L²`. The result allows the Gauss cost and radial history to be correlated. For finite total mass and square-integrable chord, two source derivatives of the connected cosine response give the factor `−e² L²` inside the integral. In `u = e²`, the normalized tenth differences of the vacuum transform and twelfth differences of the reduced response tend to positive infinity as the step decreases to zero. Positivity controls the contribution of the other histories. [Endpoint weights](../UV/ClosedReturnEndpointLaw.lean) · [Path comparison](../UV/ClosedReturnWindow.lean) · [Source derivatives](../UV/ClosedReturnProbeResponse.lean) · [Charge orders](../UV/ClosedReturnChargeOrders.lean)

Lean passes a raw quadratic hopping coefficient through the vacuum logarithm and zero-source subtraction, even when the free partition depends on the source. The proof only needs the quadratic limit with an `o(g²)` remainder. [Hopping logarithm and normalization](../UV/ClosedReturnHoppingLog.lean)

For the specified bare coefficient the [radial transition estimate](../UV/ClosedFinishLower.lean) now supplies this positive contribution. The [two-hop contraction](../UV/ClosedFinishJet.lean) retains the two heat kernels with all their lifts and evaluates the Wilson and Gauss factors. The [vacuum and connected logarithms](../UV/ClosedFinishResult.lean) have the indicated divergences at `g²e²⁰` and `g²e²⁶`, respectively. The [squared current integral](../UV/SwitchedPhotonCurrent.lean) keeps the orientation of the reversed lifts. The argument does not establish minimality of either order.

### The return that changes angular sector

The conjugate pair of hops in Proposition `seam-switched-pair-uv` propagates with nonzero integer angular character between the visits. Write `b` for the smaller endpoint depth and `τ` for the dwell time. For opposite spatial lifts `z` and `−z`, Lean sums the actual transverse two-time covariance on the fixed cubic torus. The half-variance is at most `C ‖z‖² ((r−u)²/b⁴ + τ/b³)` for `0 < b ≤ 1`. Both terms vanish at coincident time and depth. On `0 < τ < b⁵`, Lean proves absolute integrability for every finite moment, jointly in depth, time, the Gaussian radial increment and the rescaled spatial lift with its reverse heat density. The radial Gaussian is folded toward the larger endpoint. Restriction to either half of that Gaussian only decreases the positive bound. [Manuscript proposition](../paper/current/UV.tex#L20468) · [Fourier cancellation](../UV/SwitchedReturnCovariance.lean) · [Two heat densities](../UV/SwitchedReturnHeat.lean) · [Joint short-time integral](../UV/SwitchedReturnShort.lean)

On a surviving radial path the angular action is `ℓ² ∫ X⁻⁸`. For `ℓ ≠ 0`, half of it absorbs every fixed power of a Coulomb cost bounded pointwise by `B(1+X⁻¹)`. During the first `b⁵/2` of a long dwell, a continuous path starting at `b` with variance-two Gaussian increments either stays below `2b` or crosses that level. The first case incurs angular damping of at least the strength needed for `exp(−1/(1024 b³))`. Lean controls the second case by counting the first crossing on a time grid and passing to continuous time. For a nonnegative continuation bounded by `M` the integrated weight is at most `3M exp(−1/(1024 b³))`. A separate estimate suppresses nonzero total winding by `exp(−L²/(32κb))` for total period of length at least `L` and both depths at most `2b`. [Angular and winding estimates](../UV/SwitchedReturnKilling.lean) · [Gaussian crossing probability](../UV/SwitchedReturnExcursion.lean) · [Integrated survival](../UV/SwitchedReturnSurvival.lean)

Lean also sums the pair of spatial heat densities over all net windings and integrates over the first lift, allowing any fixed polynomial power of the combined chord length. Restricting to nonzero windings preserves the exponential penalty after summation. Both exponential bounds integrate arbitrary fixed inverse depth powers against the remaining inverse-square-root dwell-time factor. [Winding sum and depth integral](../UV/SwitchedReturnWindingSum.lean)

For a continuous time-dependent spatial background on the slab, a probability average over translated torus points gives precisely the multiplier `exp(−r‖p‖)` on each spatial character. It preserves the transverse unit polarization of the probe used in the neutral example and reproduces its measured chord. The mixed Fréchet derivative of the two-link Wilson phase at zero background is `(ie)ᵐ` times the product of the signed sums of the two chord integrals. Its magnitude is at most the product of the probe supremum norms times `|e|ᵐ(‖z‖+‖w‖)ᵐ`. The short contractible joint integral tolerates all these probe insertions at every transverse moment. In the winding heat integral the insertions preserve the exponential gap penalty. [Harmonic readout](../UV/SwitchedProbeReadout.lean) · [Unit transverse mode](../UV/SwitchedProbeFourier.lean) · [Wilson derivatives](../UV/SwitchedProbeVariation.lean) · [Marked integrals](../UV/SwitchedProbeMarks.lean)

For two arbitrary lifted chords, Lean forms their signed transverse Fourier currents at their respective spatial endpoints and times. It bounds the integrated current square by the equal-time terms, uniformly in the winding. For a return along the reversed chord the cross term can be evaluated exactly: time-frequency integration gives `exp(−|p|τ)/(2|p|)` for a nonzero spatial mode at separation `τ ≥ 0`. The convergent mode sum, including this interference, yields the half-variance used in the short-time estimates. [Current and reversal](../UV/SwitchedPhotonCurrent.lean) · [Frequency integral and normalization](../UV/ClosedReturnFrequency.lean)

The scalar contraction can also be evaluated for moving depths and positions. With the constant Gauss mode removed, integrate the squared time Fourier transform of the signed particle–hole density against the instantaneous Coulomb multiplier. Summing over the spatial lattice gives exactly the time integral of the previously bounded dipole energy. This holds for measurable paths with positive depth almost everywhere on the occupied interval and integrable reciprocal depth. For depths in `(0,1]` with integrable inverse eighth power, half the nonzero angular killing absorbs every finite power of that frequency contraction. [Scalar frequency sewing and angular estimate](../UV/SwitchedCoulombSewing.lean)

For the angular-switched return the [spectral transfer](../UV/SwitchedFinishSpectral.lean), [increment bounds](../UV/SwitchedFinishIncrement.lean) and [connected derivatives](../UV/SwitchedFinishResult.lean) now cover both winding and contractible paths at order $g^2$. The proof allows simultaneous short dwell time and small depth. Higher hopping coefficients require their own estimates.

### Four-hop exchange at the radial tip

At fixed side length `L > 0` and heat coefficient `κ > 0`, Lean constructs an open, positive-volume family of closed quadrilateral lifts on the cubic spatial torus. For each sufficiently small starting depth `r`, the reciprocal lattice contains at least `A/r^(5/2)` qualifying modes, uniformly over this family. The short dimension of the mode box follows the first edge as the shape varies. Projecting the four signed chord currents transverse to each physical momentum and integrating over frequency gives a full Maxwell half-variance of at least `c/√r`. The bound holds at all four visit times and depths in `[r/2,2r]`. A single transverse sine mode with unit polarization detects the oriented area. On an open set of base points its measured circulation is at least `c′r`, including the depth-dependent readout on each edge. [Geometry](../UV/ExchangeGeometry.lean) · [Lattice count](../UV/ExchangeLatticeBox.lean) · [Physical modes](../UV/ExchangeCurrentWindow.lean) · [Full variance](../UV/ExchangeVariance.lean) · [Measured sine mode](../UV/ExchangeProbe.lean)

Each of the three ordered gaps ranges between `r⁸` and `2r⁸`, contributing a joint time volume `r²⁴`. Four heat densities with the three spatial Jacobians contribute at least `c/r^(3/2)`. Under the continuous Gaussian comparison with variance-two increments, the path stays within `r³` of its initial depth during all three gaps with probability at least one half for `0 < r ≤ 1/16`. On this event the endpoint ground waves, inverse-square potential and angular killing together contribute at least `c r⁴` for sufficiently small `r` and occupation bounded by two. [Time and heat factors](../UV/SwitchedExchangeWindow.lean) · [Radial comparison and ground waves](../UV/ExchangeRadial.lean)

Lean multiplies these estimates on the **same path**. With `d` probe factors and the `n`th power of the Maxwell cost plus any nonnegative Coulomb cost, the positive crossed density after the confined-path integral is bounded below by a constant times `r^(53/2 + d − n/2)`. At `n = 55 + 2d` the radial cutoff integral is at least `c log(R/ε)`. Removing the cutoff gives an infinite moment for the specified comparison, uniformly in admissible visit schedules and window geometry. The vacuum case uses moment 55 and the two-probe case uses moment 59. [Combined comparison and cutoff removal](../UV/ExchangeComparison.lean)

The full two-pair scalar cost can be used in this comparison. Lean sums the squared *combined* particle–hole charge over the nonzero lattice modes. Frequency integration gives the time integral of its instantaneous energy, including both cross terms. At positive depth `X` the energy is bounded by `104/(V d³ X)` for volume `V` and minimum reciprocal spacing `d`. Across the three short gaps the contribution is nonnegative and at most `1248 r⁷/(V d³)` on paths above `r/2`. On an occupied interval, half the nonzero angular killing absorbs every fixed power of this cost under the integrable inverse-eighth-depth hypothesis. [Two-pair Gauss contraction](../UV/ExchangeCoulomb.lean)

For the retraced histories, the winding-summed unmarked two-link mass is bounded by a constant times `u^(−3/2)` using just one endpoint depth `u`. Two such masses have integrable product to the power `p` for `1 < p < 5/3` when one endpoint from each pair has the neutral stationary marginal. This includes correlated endpoints. Lean also checks the two positive and two negative pairings in the product of the particle and hole determinants. If a normalized raw partition has a second hopping coefficient `a` and a fourth coefficient `b`, the fourth coefficient of its logarithm is `b − a²/2`. [Retraced masses](../UV/ExchangeDirectMass.lean) · [Pairing signs and logarithm](../UV/ExchangeConnectedLog.lean)

**The divergence survives the signed sum and the vacuum subtraction.** The [four-hop result](../UV/ExchangeDepthConclusion.lean) covers the [switched scalar action](../paper/current/UV.tex#L20632) for any nonzero integer angular shift ℓ. The proof starts from the two allowed vacuum words. The alternating word gives one direct history. In the two-pair word the two equal permutations retrace the original pairs, while each unequal permutation gives a negatively signed quadrilateral. The [occupied-site formulas](../UV/ExchangeDepthWords.lean) track which particle and hole remain after the first annihilation. The [angular multipliers](../UV/ExchangeDepthStages.lean) use the charges ℓ, 0, ℓ or ℓ, 2ℓ, ℓ. In particular, the two-pair interval pays **four** times the angular cost of a single pair.

The [ordered times](../UV/ExchangeDepthTimeVolume.lean) have unit Jacobian in the three gaps. [Unfolding the four heat links](../UV/ExchangeDepthCell.lean) leaves three independent relative displacements and one net winding. The [joint Maxwell readout](../UV/ExchangeDepthCommon.lean) uses all four timed currents in one Gaussian field. Its half-variance and the integrated squared total charge form a single nonnegative cost `Y`. The [signed Wilson integral](../UV/ExchangeDepthPathValue.lean) agrees with the sum of the sourced charts. The [dyadic slice limits](../UV/ExchangeDepthGridWord.lean) use one continuous radial history for each term, including both pairs when they overlap.

At small scale ρ the neutral ground law gives mass at least `c ρ⁵` to a starting depth in `(ρ, 3ρ/2]` and confinement in `[ρ/2, 2ρ]` over the three short gaps. Lean obtains this on the [stationary path law itself](../UV/ExchangeDepthBand.lean) from its dyadic increment moments. The three gap integrations cost `ρ²⁴`, the spatial change of variables `ρ^(9/2)` and the densities contribute `ρ⁻⁶`. With `j` probe factors and `n` powers of `Y`, a shell therefore contributes at least a constant times `ρ^(55/2 + j − n/2)`. It pays a fixed positive amount at `n = 55 + 2j`. Summing disjoint shells proves the [logarithmic lower bound](../UV/ExchangeDepthLogFloor.lean), including the factorial in the coefficient. Zero net winding already suffices.

The [direct estimate](../UV/ExchangeDepthDirect.lean) handles all marked orders even for overlapping pairs. In the [logarithm](../UV/ExchangeDepthLog.lean) the term `Z₂²/2` instead uses two independent copies. Its moments are finite as well. The vacuum case has `j = 0` and `n = 55`. Differentiating twice in a [smooth transverse source](../UV/ExchangeDepthSineSource.lean) contributes `−e² L²`, so the response uses `j = 2`, `n = 59` and electric order `2·59 + 2 = 120`. The [finite differences](../UV/ExchangeDepthObstruction.lean) do not require finiteness of all earlier moments. The [two-sided test in e](../UV/ExchangeDepthChargeJet.lean) also excludes a finite Taylor expansion through those orders. Neither estimate locates the first divergent order or settles the resummed theory at fixed nonzero hopping.

### Curvature contact on radial singlets

A neutral auxiliary field on the unit 248-ball samples a squared Maxwell curvature on a fixed Euclidean sector plane. The inverse fourth power in the contact changes the radial density to `248 r^243 dr`. Lean evaluates the angular average of the Gaussian comparison kernel and controls the integral after rescaling the radius by the square root of heat time. The weighted diagonal grows as `t⁻²` on singlets and as `t⁻¹²⁴` when every angular state runs in the trace. The full four-torus Fourier sum, including its zero mode, contributes another factor of order `t⁻²`. The [weak heat equation estimates](../UV/ShellHeatGaussian.lean) and [late-time bounds](../UV/ShellHeatTraces.lean) show that the full Gamma integral converges exactly for `d > 4` and `d > 126`, respectively. Equality gives logarithmic growth in the inverse short-time cutoff. Five integer transits pass the singlet test. The same calculation on the full angular space requires at least 127. [Manuscript threshold](../paper/expanded/UV.tex#L41297) · [Polar average](../UV/RadialSingletNeumann.lean) · [Locked-plane trace](../UV/RadialSingletPlane.lean)

For a single momentum slot with squared momentum `z`, Lean bounds the one-mark proper-time integral above and below by positive constants times `(1+z)^(2−d)`, uniformly in `z ≥ 0`. Summing its `j`th power over all four integer momentum coordinates gives the sharp condition `j(d−2) > 2`. At four transits the one-mark sum diverges and every such sum with two or more marks converges. The manuscript also needs the trace of the operator power `Tr(B(q)^j)`. For `j > 1`, an estimate on the power of the scalar trace alone cannot supply its lower bound. Lean now constructs the normalized smooth annular test in the radial probability law, computes its kinetic scaling, and proves the spectral and trace-power inequalities used with it. At the critical exponent the cube-cutoff lattice sum grows logarithmically. Identifying these spectral data with the Neumann operator and its singlet projection, and passing to the individual photon graphs, remain open. [Annular test](../UV/RadialSingletAnnulus.lean) · [Eigenvalue traces](../UV/RadialSingletEigenTrace.lean) · [Cutoff bounds](../UV/RadialSingletCutoff.lean). [Manuscript cycle criterion](../paper/expanded/UV.tex#L41356) · [Slot estimates](../UV/RadialSingletSlots.lean) · [Lattice sum](../UV/RadialSingletLattice.lean)

### Real electric charge in a measured Wilson link

For a real photon interval $X$ with finite polynomial moments, the $j$th charge derivative of its Wilson phase is $(-iX)^j e^{-ieX}$ in every finite $L^p$, $p\geq 1$. For a centered Gaussian, its norm is the standard-normal moment times the $j$th power of the standard deviation. Lean carries these derivatives through the translated reference kernel in Hilbert–Schmidt norm and through the restored first trace, including both orientations and their spin weight. At each finite charged Fourier cutoff, Lean also proves the exact signed sum for every charge derivative of the relative matrix determinant and each cofactor. Repeated marks may lie on the same entry. The trace-restored weight is smooth in real charge, and the positive free determinant gives smooth open charged entries locally at zero. [Manuscript corollary](../paper/current/UV.tex#L5132) · [Phase and Gaussian moments](../UV/WilsonChargePhase.lean) · [Torus insertion and trace](../UV/WilsonChargeInsertion.lean) · [Finite Fourier section](../UV/WilsonChargeSection.lean) · [All determinant placements](../UV/WilsonChargePlacements.lean)

For the two orientations of a single real connection, reversing the signed line integral translates its starting point and reverses its sign. The resulting torus transports are inverse isometries. At every finite charged Fourier cutoff, every real electric charge and $0\leq g\leq 1$, the real part of the spinor quadratic form is at least $m$ times the squared norm. Its inverse has norm at most $1/m$, independently of the cutoff. Chirality makes the determinant real, and continuation from $g=0$ gives strict positivity. Both first traces are real, so the finite trace-restored weight is also strictly positive. At $g=1$ all open Fourier entries are smooth on the entire real charge axis. [Transport and Fourier projection](../UV/WilsonChargeTransport.lean) · [Mass estimate](../UV/WilsonChargeAccretive.lean) · [Chirality and positivity](../UV/WilsonChargePositive.lean) · [Physical relative weight](../UV/WilsonChargePhysicalSection.lean)

On this fixed torus, Lean also removes the charged Fourier cutoff at nonzero photon coupling. For $m>0$, $w\geq0$, common lengths $1\leq h_j\leq2$ and $0\leq g\leq1$, the entire spin hop has norm at most $4(1+w)$. The joint square sum of the relative Fourier matrix is uniformly bounded. The determinants with the displaced first trace converge along every exhaustion of the reciprocal lattice. Positive lower and finite upper bounds independent of the field and cutoff persist in the limit. For jointly measurable paired unit phases under a common probability law, integration of the cutoff weights converges to a strictly positive finite partition. The Fourier matrix gives a bounded Hilbert–Schmidt operator $A$ on the full spinor space. Lean identifies the limit with the ordinary Fredholm determinant of $(I+gA)\exp(-gA)$, proves its nuclear factorization and retains the manuscript’s displaced first trace. This identification holds at arbitrary operator norm. The squared norms of the signed segment Fourier features sum at every positive shared depth. A single jointly measurable real Gaussian field realizes their exact finite-dimensional covariance, including the Dirichlet fluctuations. Lean proves the strictly positive finite relative partition under the original marked return at every $d>0$ and real electric charge. It checks the Bessel normalization and convergence of the averaged cutoff weights. This is the compact Wilson comparison action. The fixed-torus charge derivatives are treated below. Removal of the volume cutoff at general coupling and a native charged GCM completion remain open. [Finite determinant estimates](../UV/WilsonChargeDetBound.lean) · [Cutoff independence](../UV/WilsonChargeDetLimit.lean) · [Wilson square sum](../UV/WilsonChargeInfinite.lean) · [Positive lower bound](../UV/WilsonChargeVacuum.lean) · [Measurable partition](../UV/WilsonChargePartition.lean) · [Full Fredholm determinant](../UV/WilsonChargeFredholm.lean) · [Interval covariance](../UV/WilsonPhotonFeature.lean) · [Prepared partition](../UV/WilsonPhotonLaw.lean)

At a fixed real photon background there is an exact way to count connected charged visits in the physical Wilson determinant. Multiply each dressed insertion $Y=S_h(T_{h,b}-T_0)$ by an auxiliary parameter $z$. At $z=1$ the determinant ratio is the full physical ratio. Around $z=0$ its logarithm has linear coefficient $a_1(X)-\operatorname{Tr}(A_0Y)$. For $r\ge 2$ the coefficient is $(-1)^{r-1}\operatorname{Tr}(Y^r)/r$. Lean identifies that trace with the ordered sum over all spin and reciprocal-momentum labels, absolutely bounded by $\|Y\|_{\rm HS}^r$. This identifies the cyclic symmetry factor before averaging the dynamical photons. [Logarithmic Taylor series](../UV/WilsonChargeConnectedVisits.lean) · [Absolute charged paths](../UV/WilsonChargeVisitPaths.lean) · [Physical determinant](../UV/WilsonChargePhysicalCycles.lean)

For a closed charged cycle of $r\ge 2$ visits, every derivative of order $p$ in the real electric charge can also be taken under the common geometry and photon integral and the complete charged Fourier-spin sum. The absolute values of the individually labelled mark placements have finite total integral, even when several derivatives act on one link. At zero charge the derivative vanishes whenever $p<r$ because at least one unmarked hop difference then vanishes. The proof uses positive mass and depth, a nonnegative Wilson parameter, hop lengths in $[1,2]$, and the signed forward and translated reverse links of the compact Wilson action at $g=1$. At the first allowed order, $p=r$, the derivative is $r!$ times the path sum with exactly one mark on every visit. [Mixed trace and charge derivatives](../UV/WilsonChargeMarkedCycles.lean) · [Physical link marks](../UV/WilsonChargePhysicalLoopOrders.lean) · [Absolute placement bound](../UV/WilsonChargeCycleBudget.lean) · [Joint integral and derivative](../UV/WilsonChargeCycleAverage.lean) · [Leading charge multiplicity](../UV/WilsonChargeLeadingCycle.lean)

For the photon factor, Lean now integrates an arbitrary finite product of the actual signed Wilson intervals against the common Gaussian field and geometry law. It equals the sum over all labelled Wick pairings, including repeated marks, coincident endpoints and self-contractions. Each pair has its own four-momentum. Its covariance uses both segment characters and the transverse matrix at the same positive visited depth $L$. A pairing with $n$ edges costs at most $(C/\sqrt L)^n$ after the absolute momentum sums. The original normalized return has the required inverse moment at every positive marking depth. [Signed Fourier pair and depth bound](../UV/WilsonPhotonIntervalWick.lean) · [Full Gaussian and geometry expectation](../UV/WilsonPhotonAveragedWick.lean)

For positive mass and nonnegative Wilson parameter, both length Fourier estimates in `eq:g5W-Wiener` now hold for every charged momentum $k$. One smooth real reciprocal-length extension agrees with the physical spinor symbol throughout $[1,2]^4$. The sums of the operator norms of the actual Fourier coefficients are bounded by $C/p_k$ for the free inverse and $C/p_k^2$ after subtracting its principal inverse. The same constant works for all $k$. The extended mass stays positive even at the finitely many low momenta, where eight coordinate derivatives give absolute Fourier convergence and the series reconstructs the inverse. [Length Fourier reconstruction](../UV/WilsonWienerReconstruction.lean) · [Real extension](../UV/WilsonWienerRealExtension.lean) · [All charged momenta](../UV/WilsonWienerAllModes.lean)

The full zero-photon determinant $W_0$ also has an absolutely convergent Fourier expansion on the preparation box. Lean bounds the length Fourier norm of each subtracted mode logarithm by $C/p_k^2$ and sums over the charged lattice. For the displaced first trace $K(h)$, multiplying by $1-\cos h$ makes the Gaussian Fourier coefficients into summable differences. The remaining three-dimensional heat weight is integrable. A smooth reciprocal recovers $K(h)$ throughout $1\le h\le2$. Exponentiating the combined logarithm gives the physical determinant with its first trace included. Multiplying by the four original smooth preparation densities produces the correct weight on the full period cell and zero outside the preparation support. [Mode logarithms](../UV/WilsonWienerLogSum.lean) · [Displaced kernel](../UV/WilsonWienerDisplacedKernel.lean) · [Full weight](../UV/WilsonWienerVacuumWeight.lean) · [Physical length preparation](../UV/WilsonWienerPreparation.lean)

For any prescribed number of leading single-vertex loops in each of the four directions, Lean sums their independent four-component charged momenta against the Fourier coefficients of that **same prepared determinant**. The estimate is uniform over signs and frequency offsets. A further matrix multiplier on the four shared lengths costs its Wiener norm. Ordered charged lines with at least two vertices and a single line with its principal inverse subtracted have finite sums of coefficient norms under uniform vertex bounds. [Joint frequency estimate](../UV/WilsonWienerJointFrequency.lean) · [Prepared leading loops](../UV/WilsonWienerVacuumLoops.lean) · [Ordered charged lines](../UV/WilsonWienerChargedLines.lean)

An oriented Wilson hop carrying two opposite photon momenta gives a direct test of the order of operations. Take $m,w>0$, a hop along the unit axis $j$, and a nonzero Fourier momentum $q$ with $q_j=0$. At each fixed $h\in[1,2]^4$, the sum over $k\in\mathbb Z^4$ of the absolute values of the oriented spin traces diverges. Both marks measure the signed length, and the leading spin trace is $-2w/p_k$ times a phase and the two mark factors. The correction from the full inverse is absolutely summable. If each term is first integrated against the four smooth length densities and the common zero-photon determinant, the sum of the absolute values of those integrals is finite. This latter estimate holds for either orientation and every probe momentum. For any fixed pairing, Lean also controls the simultaneous charged and nonzero photon sums of the principal single-vertex terms after the original positive-depth return average. [Fixed-length divergence](../UV/WilsonWienerRawTrace.lean) · [Averaged spin trace](../UV/WilsonWienerTwoMark.lean) · [Paired photon and charged sums](../UV/WilsonWienerPairedLoops.lean)

For a single oriented closed Wilson hop at $g=1$, each of $n$ internal photons can have both ends on that hop. Lean sums the full spin trace with its exact free charged inverse, any fixed external marks of the visited field, the original four length densities, and the zero-field determinant. Each internal photon carries a nonzero four-momentum and the full visited covariance. The common marked-return probability at $d>0$ and division by the positive zero-field partition give a finite absolute sum for each finite $n$. When $m,w>0$ and all external transfers are perpendicular to the hop, the same contact gives a sharp test for any finite positive common depth law $\mu$ on $[0,\infty)$. For $n\ge1$ it is finite exactly when $\mu(\{0\})=0$ and $\int_{(0,1]} L^{-n/2}\,d\mu(L)<\infty$. The lower bound keeps just the charged mode $k=0$, where the full inverse is $I/m$, and nonzero photon momenta in the three-dimensional transverse slice. The coefficient multiplying this slice is nonzero for nonnegative smooth length densities each positive somewhere. A density $\beta L^{\beta-1}$ on $(0,1]$ thus passes exactly for $\beta>n/2$. This includes divergence at equality. The result concerns this specified contact and external marks. [Full spin-traced contact](../UV/WilsonWienerContact.lean) · [Retained charged constant mode](../UV/WilsonWienerContactZero.lean) · [Exact depth criterion and normalization](../UV/WilsonWienerContactDepth.lean)

At $g=1$, division by the earlier zero-photon weight gives the exact factor in the manuscript. The insertion $Y=S_h(T_{h,b}-T_0)$ uses the free propagator on the outgoing momentum. Its square-summable Fourier matrix gives a full Fredholm determinant. The operator $A_0Y$ has an absolutely convergent nuclear decomposition and trace. Thus the ratio is $\exp(a_1(X)-\operatorname{Tr}(A_0Y))\det_2(I+Y)$, including the negative crossed trace and the displaced first-trace difference. [Physical free division](../UV/WilsonChargeFactoredBlock.lean) · [Crossed trace](../UV/WilsonChargeDressedDet.lean) · [Exact weight ratio](../UV/WilsonChargeDressedWeight.lean)

For any finite signed path on the same photon draw, Lean now calculates the full variance as the squared norm of the signed sum of the physical Fourier features. Repeated visits and cross terms are included. The bound is proportional to the square of the sum of the absolute path coefficients divided by the square root of the common depth. The normalized marked return integrates every real power of the depth, with its exact Bessel value. As a result the phase of the entire path has all strong real charge derivatives in every finite $L^p$ for $p\geq1$. Its exact conditional expectation is $\exp(-e^2 V/2)$ for the joint path variance $V$. These estimates supply the interval moment step in the smoothness corollary. [Variance and moments](../UV/WilsonPhotonMoments.lean) · [Path phases](../UV/WilsonPhotonPaths.lean)

The full compact open propagator now has the same mass bound as its finite matrices. Uniform finite inverse estimates applied to the operator and its adjoint give a two-sided inverse of $I+gP^{-1}T$. The Galerkin solutions converge on every square-summable Fourier-spin source. After multiplication by the original principal covariance on the source slot, the operator norm is at most $1/m$. For the actual marked-return Gaussian law, every finite determinant minor of fixed charged probes, multiplied by any integrable scalar observable of the same draw, has a finite limit after division by the same positive partition as in the vacuum calculation. This covers fixed real charge and includes non-diagonal mode mixing. [Galerkin proof](../UV/WilsonChargeGalerkin.lean) · [Mass bound](../UV/WilsonChargeOpenMass.lean) · [Normalized correlations](../UV/WilsonPhotonCorrelation.lean)

At every finite derivative order $n$, the compact partition satisfies
$$
\frac{d^n Z}{de^n}(e)
=\int \frac{d^n W}{de^n}(e,y)\,d\mu(y)
=\lim_{s}\frac{d^n}{de^n}\int W_s(e,y)\,d\mu(y).
$$
Here $s$ runs over finite charged Fourier cutoffs and $W$ includes the displaced first trace. The result holds at every real electric charge and $0\leq g\leq1$, including $g=1$. A complex Taylor polynomial in an auxiliary variable reproduces the required real source derivatives through order $n$. A Cauchy estimate on this polynomial bounds each finite and infinite response by a polynomial of the spatial moments of the eight oriented intervals. Jensen’s inequality and the moments of the common Gaussian and marked return make this bound integrable. At first order the bound reduces to $C(8+\sum_{j,b}\int |X_{j,b}(x)|^2\,dx)$. The resulting smoothness on the real axis supplies no radius of convergence for the charge series. For its finite electric orders at zero, see the explicit vacuum coefficient formula below. [Full determinant derivative](../UV/WilsonChargeDetDerivative.lean) · [Uniform real derivative estimates](../UV/WilsonChargeVacuumOrders.lean) · [Smooth compact partition](../UV/WilsonPhotonVacuumSmooth.lean)

For arbitrary fixed square-summable charged sources $u_i,v_j$ and any square-integrable scalar observable $f$ of the same prepared sample, the normalized expectation of $f\det[\langle u_i,S(e)v_j\rangle]$ is smooth at every real charge. At each finite order, the derivatives of the normalized finite Fourier cutoffs converge to the derivatives of this full correlation. The proof inserts the probe row and column vectors into a bordered determinant. The Schur complement restores the exact incoming principal covariance and a trace shift cancels the extra probe dimensions. A square-integrable bound permits multiplication by $f$ before taking derivatives under the integral. At zero charge the finite determinant and quotient combinatorics are given below. [Bordered determinant](../UV/WilsonChargeProbeCut.lean) · [Normalized probe derivatives](../UV/WilsonPhotonProbeSmooth.lean)

The fixed external boundary photon modes in the manuscript admit this construction on the same marked return. Write $z=|p|^2>0$, $T=(1-e^{-Lz})/(Lz)$ and $\Phi=\Phi_L(z)$. Lean proves $T^2\le\Phi$. In each transverse mode a boundary quadrature can therefore use the visited Gaussian with coefficient $T/\sqrt{\Phi}$ and one independent Gaussian with coefficient $\sqrt{1-T^2/\Phi}$. All probes use the same two Gaussian draws. The joint characteristic function gives the ordinary boundary covariance $\Pi(p)/(2z)$ and the transfer $T$ from the boundary to the interval. Opposite Fourier modes carry conjugate amplitudes. Every finite product of these real boundary probes, including coincident ones, is square-integrable. For the joint boundary and charged correlation, Lean proves real-charge smoothness and convergence of every derivative of the normalized finite Fourier cutoffs. The normalized zero-charge formula with the physical boundary quadratures is given below. [Boundary modes and transfer](../UV/WilsonPhotonBoundaryMode.lean) · [Joint Gaussian law](../UV/WilsonPhotonJointBoundary.lean) · [Normalized boundary responses](../UV/WilsonPhotonBoundaryResponse.lean)

### Physical electric derivatives of the compact Wilson source

On the compact model at $g=1$, let $Y(e)$ denote the dressed hopping difference and $W_0$ the zero-photon weight. The real derivative of order $p$ of the logarithm of $W(e)/W_0$ at zero has a one-visit term from the displaced trace and crossed free trace. The other terms are cyclic traces with the factor $(-1)^{r-1}/r$ for $r$ visits. A partition of the $p$ labelled derivatives specifies the mark orders and permutation of the visits. Exponentiating yields all finite products of these cycles, with their multiplicities and the original $W_0$. Lean proves the resulting derivative identity under the average over the same return, lengths and Gaussian field. [Connected electric orders](../UV/WilsonChargeConnectedSource.lean) · [Full determinant](../UV/WilsonChargeElectricPartition.lean) · [Integrated vacuum coefficients](../UV/WilsonChargeVacuumCoefficients.lean)

For fixed charged Fourier labels, Lean computes the common Gaussian expectation of the product of the actual oriented hop derivatives. Each photon edge ranges over nonzero momenta, the spin hops retain their incoming translation factors, and the Fourier projection imposes the local conservation equation at each vertex. For a finite family of closed charged loops with at least two visits apiece, the joint sum over the independent charged momenta and the sewn photon momenta has finite integrated absolute weight. The one-visit leading term depends on the shared smooth length average. [Fourier projections of the physical hops](../UV/WilsonChargeWickProjectionHops.lean) · [Multiple closed loops](../UV/WilsonChargeWickProjectionLoops.lean)

The same calculation includes finitely many charged probes. The external minor gives a signed sum of permutations of open lines, each open inverse contributes its ordered positive-order insertions, and derivatives of the reciprocal partition give the normalization terms. With a fixed set of nonzero boundary photon quadratures, the theorem integrates the physical probes against the joint boundary and visit law. This establishes the coefficient identity at the level of operator products and their averages. Identifying every term with a fully resolved graph and justifying all simultaneous momentum sums is a further claim. [Open and closed insertions](../UV/WilsonChargeElectricProbes.lean) · [Normalized coefficients](../UV/WilsonChargePreparedProbeOrders.lean) · [Boundary quadratures](../UV/WilsonChargeBoundaryElectricOrders.lean)

For any finite two-packet open chain the signed sum over all internal Fourier-spin slots and the starting momentum equals its actual operator matrix element. The expansion into physical forward and reverse hops retains the free inverse on the outgoing slot and the translation character of the incoming momentum. Each closed loop contributes one independent charged momentum when its net transfer vanishes. A mixed graph may contain closed loops, both parts of the single-visit split and open chains with arbitrary $L^2$ packets, all on the same sampled lengths with the same vacuum factor. The absolute bound applies after the common length integration in the leading single-visit terms. [Packet expansion](../UV/WilsonChargeOpenJetsPaths.lean) · [Physical spin choices](../UV/WilsonChargeSpinWick.lean) · [Conservation and independent momenta](../UV/WilsonChargeWickProjectionRouting.lean) · [Joint graph bound](../UV/WilsonChargeWickProjectionGraphs.lean)

For an ordered open word with positive visit orders $j_1+\cdots+j_r=p$, the Taylor coefficient carries $1/\prod_i j_i!$. For a connected closed word with $r\ge2$ visits the additional factor is $(-1)^{r-1}/r$, preserving the cyclic trace order. These formulas apply to each finite derivative, including the physical displaced and crossed corrections at one visit. On the product of the return and length laws, the boundary-tested product of actual dressed entries with the zero-photon determinant retained is an explicit sum over positional Wick pairings. Mixed edges inject one of the two Hermitian momenta of a fixed boundary probe. Pure boundary pairs contribute their Gram factors. This gives zero for an odd total number of marks. The absolute graph bound includes these external factors inside the same smooth length average. [Open coefficients](../UV/WilsonChargeOpenJetMultiplicity.lean) · [Closed coefficients](../UV/WilsonChargeClosedJetMultiplicity.lean) · [Boundary-tested entries](../UV/WilsonChargeBoundaryRoutedOrders.lean) · [Graph bound with external modes](../UV/WilsonChargeBoundaryGraphBound.lean)

The [normalized derivative theorem](../UV/WilsonSmoothEndpoint.lean) assembles these ingredients on one probability space. Its [Taylor formula](../UV/WilsonSmoothTaylor.lean) divides the signed partition and numerator families by the corresponding factorial and includes the reciprocal vacuum in the normalized family. The Wick pairs are evaluated inside the charged paths. A [separate estimate](../UV/WilsonFinishOrders.lean) bounds joint momentum sums after the common length average. The proof does not require a bijection to arbitrary routing records. In the [represented curvature chart](../UV/WilsonSmoothMeasure.lean) the zero-interaction ratio is one before integration, with the Haar conversion explicit. The finite-volume partition is positive for every real charge at $g=1$.

### Soft transverse response of the Wilson determinant

For the two transverse plane-wave sources, the actual Wilson hopping operator is smooth in both complex amplitudes in Hilbert–Schmidt norm. Finite Fourier cutoffs retain all four spin components. With $R\ge1$, $w\ge0$, $M\ge8(1+w)$ and $1\le h_i\le2$, the zero-source matrix is invertible on every such cutoff. Lean differentiates the negative logarithm of its relative determinant to obtain the exchange trace minus the two-photon contact trace, with the full zero-field propagator in each differentiated hop. The transverse momentum condition fixes the Fourier shift and its sign. After restoring the displaced first trace, the finite responses converge to the previously estimated routed response. Lean also proves convergence of the mixed derivatives of the determinant weights themselves. At fixed box radius, mass, Wilson parameter, charge and complex source radius, a single bound controls the finite and infinite weights over all allowed lengths, probe directions and reciprocal modes. [Source derivatives](../UV/CompletionWilsonSoftSourceJets.lean) · [Finite physical traces](../UV/CompletionWilsonSoftFourierJets.lean) · [Uniform determinant bound](../UV/CompletionWilsonSoftUniformSource.lean)

At zero source the limiting restored determinant is strictly positive. This allows its relative logarithm to be defined in a neighborhood of zero and differentiated after cutoff removal. The resulting full complex mixed derivative divided by $(2\pi R)^4$ differs from $-4e^2wh_j^2K_R(h_j e_j)/M$ by at most $C(w)e^2/M^2$ in complex modulus. The proof identifies the complex remainder as an absolutely summable series and matches $K_R$ with the four-dimensional periodic Gaussian image integral at the same displacement. This verifies both lines of the fixed-length display. For $w>0$, fixed sufficiently large $M$ and $e\ne0$, the real part stays below a negative constant along $q=1/R$. [Source equation and proposition](../paper/expanded/UV.tex#L5067) · [Positivity at zero source](../UV/CompletionWilsonSoftZeroWeight.lean) · [Local logarithm and sign](../UV/CompletionWilsonSoftLogLimit.lean) · [Complex error and image kernel](../UV/WilsonSoftComplexResponse.lean)

For a probability law on the common length vector $h\in[1,2]^4$, write $W(h,z)$ for the restored determinant and $Z(z)=\int W(h,z)\,d\nu(h)$. At a nonzero transverse Fourier mode, the two first source derivatives vanish for each $h$. Consequently the real mixed derivative of $-\log(Z(z)/Z(0))$, divided by the physical volume, is exactly the mean of the fixed-length responses under $d\nu_0(h)=W(h,0)\,d\nu(h)/Z(0)$. Lean proves that this is a positive probability law and justifies both differentiations under the integral. The components of $h$ may be correlated. With an independent nonnegative return depth, the response multiplied by the expected squared transfer is eventually at most $-c(w)e^2/M$ along the unit axial lattice mode at physical momentum $1/R\to0$, for fixed $w>0$, sufficiently large fixed $M$, and fixed $e\ne0$. [History measure and cutoff limit](../UV/CompletionWilsonSoftHistoryMeasure.lean) · [Vanishing one-photon derivatives](../UV/CompletionWilsonSoftZeroJets.lean) · [Differentiation under the integral](../UV/CompletionWilsonSoftHistoryJets.lean) · [Averaged Hessian and soft sign](../UV/CompletionWilsonSoftHistoryHessian.lean)

At the level of two interval insertions in the joint Gaussian field, subtracting the boundary two-point expectation cancels the vacuum pairing. The two surviving pairings attach the boundary modes to the two interval insertions in the two possible orders. Equal mode energies give a squared return-transfer factor, and coincident insertions retain the factor of two. Separately, the second electric derivative of the measured Wilson determinant contains both the term with two first derivatives of the source and the contact term with its second derivative. Their finite-section sum converges to the derivative of the infinite determinant. At varying radius the centered Wick contractions and the positive vacuum partition now give the order-two coefficient of the ordinary inverse boundary covariance per physical volume. [Boundary coefficient](../UV/CompletionWilsonSoftRadiusBoundaryResponse.lean) [Boundary contractions](../UV/CompletionWilsonSoftBulkPairing.lean) · [Second electric derivative](../UV/CompletionWilsonSoftQuadraticJet.lean)

The finite second electric derivative now has an explicit expansion in real and imaginary Fourier coordinates. Its numerical coefficients are evaluated at the field-independent zero source. Two first-order insertions use independent spatial integration variables, and the contact uses a single position twice. The connected contractions and their two return transfers can be integrated over the prepared geometry and the photons together on the reference torus. The contact retains its factor of two. The constructed interval fields at physical radius give the negative bound along the nonzero modes $q=1/R$ after both operations. [Varying-radius sign](../UV/CompletionWilsonSoftRadiusPhysicalSoftSign.lean) [Finite coordinates](../UV/CompletionWilsonSoftFiniteJetCoordinates.lean) · [Spatial integral kernels](../UV/CompletionWilsonSoftSpatialMarks.lean) · [Jointly integrated pair and contact](../UV/CompletionWilsonSoftIntegratedPairing.lean)

### Continuum heat links and radial readouts

For positive mass, width and readout scale, the [common-sink proof](../UV/CommonSinkSewing.lean) integrates mixed graphs with two $L^2$ endpoints per open chain, including the case without closed loops. Under the rooted no-bridge condition two distinct mixed attachments per closed component also give a uniform convolution bound at zero total transfer. For the normalized mass integral of the complete marked inverse, the flat-leg Ward identity and mixed differences give one factor $e^{-a|p|}\min(1,|p|)$ per unit-polarized leg. Sewing these vertices gives integrable photon loops and an $O(|p|^2)$ proper two-point bound at each finite order. At conserved momenta, cyclic translation inside the loop integral gives the mass derivative of the polarized logarithm. The zero limit at infinite mass fixes its normalization. This proves the estimate for the complete relative determinant vertex with its common delta removed. [Mass identity](../UV/HeatLinkLogBridge.lean) · [Polarized graphs](../UV/HeatLinkLogSewing.lean) [Marked inverse](../UV/HeatLinkMarkedInverseJet.lean) · [Each-leg bound](../UV/HeatLinkSoftDeterminant.lean) · [Sewing](../UV/HeatLinkSoftSewing.lean) [Open chains](../UV/HeatLinkSoftNovOpen.lean) · [Component attachments](../UV/HeatLinkSoftNovCuts.lean) · [Photon sewing](../UV/HeatLinkSoftNovClosed.lean)

For each marked, anchored Wilson string with at least two massive free inverse slots, Lean integrates the physical matrix convolution jointly over displacement and the auxiliary mass and obtains one soft factor per designated leg. This includes the identity contact in the free inverse. The complete coefficient uses the [polarized logarithm at conserved momenta](../UV/HeatLinkLogSewing.lean). The separate question of differentiation of the full normalized finite-volume source is tracked under the heat-link theorem. [Physical free kernel](../UV/HeatLinkSoftNovKernel.lean) · [Integrated marked string](../UV/HeatLinkSoftNovConvolution.lean)

The rough-curvature corollary needs a radial measurability hypothesis for its claim about ordinary integrals. At the first of two vertices, choose the real angular profile $2\cos\theta$ on a Lebesgue-nonmeasurable set of radii and $2\cos(2\theta)$ elsewhere. At the second vertex use $2\cos\theta$ throughout. Both profiles have zero mean and squared angular norm two at every radius. Outside the chosen set the frequency differences at the two vertices cannot match, so every closed route vanishes. Inside it the charged route $(2,1)$ has strictly positive integrated weight. That same set can therefore be detected even after summing the absolute weights of all routes. Lean proves that the full canonical heat sum fails joint almost-everywhere measurability on the duration-radius space and that one signed heat route has no ordinary Lebesgue integral. [Counterexample](../UV/RoughCurvatureTwoVertexObstruction.lean) · [Source corollary](../paper/expanded/UV.tex#L6620)

The [corrected corollary](../paper/corrected/rough-curvature.tex) assumes that $r\mapsto\widehat b_i(r,\ell)$ is almost-everywhere measurable for each vertex and integer frequency. Under this condition the proof gives the displayed constant, all independent positive durations, the absolute routing sum, and the one-insertion cancellation. Without it the separately defined radius-first lower integral retains its upper bound. The obstruction concerns measurability, even for bounded angular profiles. [Qualified heat-trace theorem](../UV/CompletionRoughCurvatureAEMeasurable.lean) · [Radius-first bound](../UV/ExpandedRoughCurvatureActual.lean)

The zero-mean assumption on the curvature probe matters at every order. When the magnitude of its angular mean stays above a positive constant near the tip at every vertex, disjoint radial shells each contribute a fixed positive amount to the neutral Green word. This gives infinite absolute cost for bare Gaussian curvature, whose multiplier is $-12$. A measured curvature with a zero-mean angular factor satisfies the previously checked upper bound. The [bare proper-time divergence](../UV/RoughCurvatureCorrected.lean) follows from the heat-to-Green identity and the radial change of variables at every order at least two. For the free-slope geometry the variational quadrature gives the actual coefficient $f_*(r)/r^4\to\sqrt C/56$ and the variable-profile barrier identity. [Curvature divergence](../UV/ManuscriptReviewNovCurvature.lean) · [Free-slope quadrature](../UV/ManuscriptReviewNovFreeSlope.lean)

### Lowest torus modes of the Wilson heat link

For the native one-loop bubble and its direct contact, both zero-transfer derivatives pass through the full charged lattice sum at each positive reciprocal spacing. With the original spin trace and orthogonal unit directions, this normalized curvature tends to the strictly positive continuum Maxwell coefficient for every positive mass and width. For an external transfer that moves with the lattice, division by $|p|^2$ needs a rate. Lean proves that an exponential winding error suffices down to $|p|=1/R$, including bounded antiperiodic winding phases, and bounds the normalized count of a shifted soft ball by $(2ε+d)^4$ at mesh $d$. The uniform finite-difference proof yields every fixed power of the mesh for all the charged vertices. It proves the graph limit without requiring exponential accuracy. [Manuscript proposition](../paper/current/UV.tex#L8231) · [Native torus curvature](../UV/HeatMaxwellTorusCurvature.lean) · [Winding and soft limits](../UV/HeatMaxwellWindingEstimate.lean) · [Lattice count](../UV/SoftTorusCellCount.lean)

### Fluctuating charged midpoint

On the quartic chart, Lean evaluates the inverse duration moment by substituting `t = r²/L`. For positive order `p`, the short-duration integral is finite exactly when the midpoint law integrates `r^(−2p)`. The mass of the full return, at order zero, is finite exactly when the law integrates `log(1/r)`. For a normalized solution of the charged radial eigenvalue equation the resulting single duration probability has every positive inverse moment and passes the Wilson photon budget at all finite orders. For every nonzero signed angular charge, the Green inverse of the quartic Friedrichs form supplies a strictly positive normalized lowest mode. The heat preparations also exist after summing over all nonzero signed charges. The full interacting source still requires a separate construction. [Positive quartic ground state](../UV/ChargedPositiveLowest.lean) · [Charged heat preparations](../UV/ChargedHeatPreparation.lean). [Gamma identity](../UV/ChargedBridgeMoment.lean) · [Free normalization](../UV/ChargedBridgeNormalization.lean) · [Normalized Wilson test](../UV/ChargedBridgeWilson.lean)

### Checked comparisons

For the positive boundary-channel proposition both descriptions now construct one another. A finite set of charged slots coupled to an arbitrary self-adjoint boundary gives a normalized positive signed-energy matrix measure, and every such matrix measure with finite trace second moment gives a boundary realization. All nonreal resolvent entries, both energy moment matrices and the common temporal charge insertion are checked. This includes continuous spectrum. The qualification about degenerate residues above applies to the following paragraph. [Forward block and temporal insertion](../UV/ContinueCayleyBoundaryEquivalence.lean) · [Reverse realization](../UV/ContinueNaimarkSchur.lean) · [Named proposition](../paper/expanded/UV.tex#L10299)

For the fixed-width Wilson heat link on the Euclidean sector plane, the native two-mark response divided by the squared external momentum has a strictly positive limit for every positive mass and width. The constant term cancels only after both the bubble and direct contact are included. Lean derives the limit using the unit longitudinal and transverse vectors and the original four-momentum integral. [Native soft limit](../UV/ContinueHeatMaxwellQuotient.lean) · [Zero-transfer cancellation](../UV/ContinueHeatMaxwellZero.lean)

For the massive boundary Gaussian at fixed positive depth, the raw quartic tilt has a negative reflected expectation at sufficiently small positive coupling. The Wick-ordered tilt exists for all nonnegative couplings and admits every polynomial in boundary smearings from the free covariance-form domain. A quadratic observable still violates reflection positivity at sufficiently small positive coupling. [Raw quartic](../UV/ContinueOSGaussianRealization.lean) · [Wick-ordered quartic](../UV/ContinueOSMassiveWick.lean)

For the inclusive oscillator comparison, Lean constructs the spectral projections of the actual closed position operator. The on-cut exponential gives Poisson weights. With the stated mass ladder and nonzero charge, the unsubtracted ultraviolet tail converges exactly when `4 Δ b ≥ 1`. At equality the inclusive density decays as a positive constant times `M^(-1/4)`. This result concerns the specified comparison on the selected Lorentzian plane. [Oscillator construction](../UV/ContinueOpeningResolved.lean) · [Manuscript](../paper/expanded/UV.tex#L17059)

For the protected three-compression comparison, the winding signs, endpoint phases and closed-loop center factors enter the finite-graph bound. For the local Abelian curvature contacts, the finite Fourier-cutoff covariance and an explicit real external probe give both directions of the graph convergence criterion. [Winding comparison](../UV/ContinueMomentumRoutingFinal.lean) · [Curvature contact criterion](../UV/ContinueOmegaResultContactTheta.lean)

For scattering packets with a conserved total-momentum density, localization on measurable sets proves the optical identity almost everywhere, with a pointwise version for continuous densities on the support. The interacting physical construction and the cut-amplitude identification are separate inputs. In the unit-speed angular comparison, the actual infinite Jacobi matrix has a largest positive eigenvalue with a one-dimensional eigenspace and verified reciprocal `3.78984 < m*L < 3.78985`. The constant mode is cyclic. The Chebyshev modes have the stated zonal Laplacian eigenvalues and are orthonormal for the normalized semicircle measure. [Packet theorem](../UV/ContinuePhysicalPacketFibres.lean) · [Infinite angular eigenvalue](../UV/ContinueAngularMassEigen.lean) · [Zonal harmonics](../UV/ContinueAngularMassHarmonics.lean) · [Constant mode](../UV/ContinueAngularMassCyclic.lean)

At zero background and zero spatial momentum, the two independent A4 ball marks fix the charged Wilson time marginal for every isometric four-coordinate readout. Reflecting in the unit time axis cancels the three spatial spin terms. Lean integrates all sixteen Dirac-matrix entries and evaluates the inverse times `γ_parallel`. At hopping weight `1/4`, the endpoint has two simple positive rest energies `M₊ < M₋`. In the convention `Z/(M−z)` the higher energy has negative weight, including a negative quadratic weight on an explicit unit spinor. Each spin block also has infinitely many distinct nonreal poles. Both characters of the prescribed energy rim recover the stated real-pole coefficient. This rules out a positive charged spectral measure for this endpoint. [Manuscript proposition](../paper/expanded/UV.tex#L27112) · [Two-mark law](../UV/ContinueWilsonShellLaw.lean) · [Integrated Wilson matrix](../UV/ContinueWilsonShellEndpoint.lean) · [Matrix spectral weight](../UV/ContinueWilsonSpectralWeight.lean) · [Nonreal poles](../UV/ContinueWilsonNonrealPoles.lean) · [Vectorial rim](../UV/ContinueWilsonChargedRim.lean)

The same two A4 marks give a normalized four-dimensional displacement density supported in the closed ball of radius `2L`. Its Fourier transform is the square of the single-shell characteristic function. For a continuous real connection Lean integrates the spin-weighted Wilson hop on continuous test spinors, proves endpoint gauge conjugation and computes repeated field variations of every finite order. A constant connection shifts the momentum in the full free symbol. Contracting a link insertion with its transfer gives the finite difference of that symbol on each spinor component. Both the link and a unit-direction plane-wave test transport to the sector chart. [Gauged source](../UV/ContinueWilsonGaugeLink.lean) · [Displacement density](../UV/ContinueWilsonDisplacementDensity.lean) · [Link variations](../UV/ContinueWilsonLinkMarks.lean) · [Momentum Ward identity](../UV/ContinueWilsonMomentumWard.lean)

For a closed polygon of perimeter `P`, Lean proves exact transversality, vanishing current at zero transfer, the bound `‖J(Q)‖ ≤ min(P, ‖Q‖ P²)`, and the directional limit of `J(r u)/r` for each unit vector `u`. In a transverse photon connecting two closed polygons the two currents cancel the soft Maxwell denominator. The actual projected A4 shell has square-integrable Fourier multiplier on the four-plane, so each sewing and finite products on independent momenta are absolutely integrable. The proof averages a Gaussian window of the squared transform and removes the window with a uniform bound. This supplies the integrated estimate required here without invoking a Bessel asymptotic. [Manuscript proposition](../paper/expanded/UV.tex#L27001) · [Polygon current](../UV/ContinueWilsonPolygonCurrent.lean) · [Soft limit](../UV/ContinueWilsonSoftPhoton.lean) · [Transverse sewing](../UV/ContinueWilsonPhotonSewing.lean)

For a closed charged circulation, each marked hop uses its complete spin factor `I−γ·d/(2L)`. Its four-spinor operator norm on the displacement support is at most two. Every finite collection of unit-direction insertions has an absolutely integrable momentum transform, uniformly under arbitrary shifts by the other transfers and path fractions. The absolute integral of the ordered spin trace is summable over all positive hop lengths and every allocation of a fixed number of labeled photon marks, including repeated marks at a hop, for `0≤2λ<1`. The manuscript chooses `λ=1/4`. [Bounded shell density](../UV/ContinueWilsonShellDensityBound.lean) · [Fourier estimate](../UV/ContinueWilsonShellFourier.lean) · [Physical shell sewing](../UV/ContinueWilsonActualShell.lean) · [Marked spin hop](../UV/ContinueWilsonMarkedHop.lean) · [Spin trace](../UV/ContinueWilsonCirculation.lean) · [Complete hop-length sum](../UV/ContinueWilsonHopSum.lean)

For a fixed number of photon insertions in the A4 Wilson model, the hard estimate integrates open charged chains tested at both ends by square-integrable four-spinors alongside any finite number of closed charged loops. The bound includes zero-hop local identities, every labelled placement and every independent positive hopping length. Endpoint packets may be shifted by the same photon momenta as the charged loops. Independent chords use the ordinary transverse Maxwell factor. Dependent tree transfers use the specified positive infrared cutoff for this hard estimate. [Joint mixed graph](../UV/ContinueWilsonHardMixed.lean) · [Open-chain bound](../UV/ContinueWilsonOpenChain.lean) · [Graph routing](../UV/ContinueWilsonIncidenceRouting.lean)

For the soft two-point calculation, four-dimensional Fourier inversion with factor `(2π)⁻⁴` closes the ordered spin trace at minus the sum of its other displacements, including a one-hop return at zero. Mixed derivatives of the product of the actual Wilson link phases agree with the sum of all placements, including the factor `i` per derivative. Integrating the path fractions gives the geometric currents on that same polygon. The two ends of each internal photon control its soft Maxwell denominator even as several transfers vanish together. Lean integrates the chord momenta, averages the closed polygons and sums the cyclic determinant weights. The limiting coefficient is absolutely convergent. [Pointwise density](../UV/ContinueWilsonContinuousDensity.lean) · [Trace closure](../UV/ContinueWilsonTraceClosure.lean) · [Polygon source derivatives](../UV/ContinueWilsonPolygonVariations.lean) · [Absolute convergence](../UV/ContinueWilsonAbsoluteTwoPoint.lean)

On each connected contracted two-point graph that stays connected after a photon edge is deleted, the transverse amplitude divided by `‖Q‖²` has a common finite limit as the Euclidean four-vector `Q→0`. Thus the amplitude has zero constant term. The normalized A4 law, spin trace and closed currents transform together under orthogonal changes of coordinates. The result holds for every transverse unit polarization, even one varying discontinuously with momentum. Transport through the chart for `◇=(s,b_s)` preserves the momentum and polarization norms. The ordinary transverse Maxwell tree has normalized coefficient one. [Rotation of the spin trace](../UV/ContinueWilsonSpinRotation.lean) · [Full momentum limit](../UV/ContinueWilsonTransverseLimit.lean) · [Chart transport and tree normalization](../UV/ContinueWilsonTransverseCoefficient.lean)

At fixed order, the two external marks are distinguished and each internal photon pairs two separate mark occurrences. Lean enumerates the Wick partners with their multiplicities, assigns marks to charged components, builds their actual edge incidence and selects connected diagrams that survive each photon-edge deletion. The same finite-limit theorem holds for their finite sum with any fixed scalar weights. Deriving the exact normalized weights and identifying the connected one-particle-irreducible coefficients with the infinite-plane source expansion remain open. The photon estimate here concerns the Euclidean perturbative coefficient. The charged boundary calculation uses the sector’s signed positive height and stored unit pole direction for both characters. [Wick partners and graph construction](../UV/ContinueWilsonWickTwoPoint.lean) · [Vectorial charged pole](../UV/ContinueWilsonChargedRim.lean)

In the separate normal-circle comparison, the massive oriented Dirac cover kernel has the full angular-frequency numerator `m−iγ·p−iγ⁵ξ`. The two one-sided limits at zero differ by exactly `γ⁵`, and the specified value at zero is their midpoint. With `r` unit-polarized vertices, the ordered open chain has an absolute displacement integral bounded by `2^(r+1)(4/m)^r exp(−m|z′−z+wL|/2)`. This bound is uniform in the four-momenta through the line. The sum over integer windings converges uniformly for endpoints in one period, including coincident endpoints. [Oriented cover transform](../UV/ContinueNormalCoverFourier.lean) · [Open-chain integral and winding sum](../UV/ContinueNormalOpenDirac.lean)

For a closed loop at nonzero winding, the normal displacements sum to wL. One displacement has length at least |w|L/r, and its propagator supplies decay in the independent four-momentum for any routed transfers. The absolute integral over the other r−1 displacements and the four-momentum decays exponentially in |w|. At zero winding, the five-component Euclidean Dirac multiplier has operator norm exactly (m²+‖p‖²+ξ²)⁻¹ᐟ². With r ≥ 6 insertions the corresponding five-dimensional power is integrable. In the continuum four-dimensional isometric A4 readout, these closed-loop terms, tested open spinor lines and hard transverse photons have a jointly finite integral of the norm, summed over the independent windings. The oriented sector chart transports unit polarizations and carrier transfers together. The extra spacelike normal frequency ξ enters through γ⁵. [Manuscript proposition](../paper/expanded/UV.tex#L26622) · [Nonzero winding](../UV/ContinueNormalWindingIntegral.lean) · [Zero winding](../UV/ContinueNormalZeroLoop.lean) · [Joint graph and sector chart](../UV/ContinueNormalProtectedGraph.lean)

On any full reciprocal four-lattice, cell comparison gives uniform bounds over all carrier shifts for both types of protected loop. Zero winding still integrates a continuous normal frequency. For open lines, translated samples of Schwartz spinor packets have uniformly finite square sums. [Lattice cells](../UV/ContinueNormalLatticeCells.lean) · [Charged loops](../UV/ContinueNormalLatticeLoops.lean) · [Mixed lattice graph](../UV/ContinueNormalLatticeGraph.lean)

For every linear A4 readout of rank at least three, slicing the actual normalized shell ball down to a disk gives |χ(p)| ≤ C/(1+‖p‖)² in all shell dimensions n ≥ 3. The two incidences provide a fourth inverse power. A chart constructed from the range of the readout exposes three observed carrier coordinates, and the ordinary Maxwell denominator controls the fourth. The joint graph theorem integrates all independent chord momenta, routed dependent photons, charged variables and external tests. It sums the absolute integrals over the winding assignments. In the continuum, dependent photons use the fixed infrared scale. On any finite torus the harmonic photon is fixed and every nonzero reciprocal mode is retained, including on dependent edges. The exact shell transform has the Poisson–Bessel representation and satisfies the upper bound C(1+‖p‖)^(-(n+1)/2) in every dimension n ≥ 2. On every hard continuum region the positive scalar photon majorant is integrable exactly when the readout rank is at least three. This converse allows graphs to acquire additional decay from their fermion factors. [Sharp shell bound](../UV/ContinueFiveBallSharp.lean) · [Rank criterion](../UV/ContinueFiveBallRankObstruction.lean). [Ball transform](../UV/ContinueNormalShellDecay.lean) · [Readout chart](../UV/ContinueNormalRankReadout.lean) · [Massless photon estimates](../UV/ContinueNormalMaxwellModes.lean) · [Joint graph and winding partition](../UV/ContinueNormalRankGraph.lean)

On the normal circle of length L, the periodic kernel has Fourier coefficients L⁻¹ times the two-sided Euclidean Dirac inverse at ξⱼ=(2πj+θ)/L. For the convention ∂z+iθ/L, a closed displacement +wL carries the phase exp(−iwθ) and a factor L from the common center. For an open line the displacement is z′−z+wL and the phase is exp(−iθ((z′−z)/L+w)). Lean expands the ordered periodic words in these windings and interchanges the absolutely summable lifts with the normal-coordinate integral at fixed carrier momenta. Fourier inversion at zero total displacement identifies the zero-winding coefficient with L/(2π) times the ordinary continuous-frequency trace integral for r ≥ 2. For r ≥ 6 the latter is also absolutely integrable in the independent four-momentum. For the admitted connected graphs, the finite relative determinant gives the signed closed-word coefficients, and the affine inverse gives the open-word coefficients. A spanning-tree parametrization enforces conservation of each momentum transfer. The winding sum retains the center factors and endpoint phases. [Circle modes and sector chart](../UV/ContinueNormalHolonomyCoefficient.lean) · [Zero-winding Fourier inversion](../UV/ContinueNormalZeroIdentification.lean) · [Integrated periodic words](../UV/ContinueNormalPeriodicIntegral.lean)

The integration starts at the actual marked positions on ℝ/ℤ. For a closed word, its initial position and its successive oriented differences have product Haar measure. On returning to physical length, the initial position contributes exactly one factor L. For an open word, fixing both endpoints gives a measure-preserving map from the internal positions to the free increments, with no integrated center. The resulting vertex integrals equal the winding sums, with the positions and matrix factors kept in their original order. [Closed marked positions](../UV/ContinueNormalCircleCoordinates.lean) · [Open marked positions](../UV/ContinueNormalOpenCoordinates.lean)

In the separate three-compression comparison, Lean checks the finite one-loop photon obstruction. Each transverse insertion contains two charged A4 form factors. At zero transfer the spin trace before the two factors of i is 4(D−2⟨u,k⟩²)/D² for a unit polarization u and D=m²+‖k‖²+ξ². After the four-dimensional angular average, the numerator in the magnitude becomes m²+ξ²+‖k‖²/2. The sum over all shifted normal modes of the absolute four-momentum integrals is finite. For any holonomy, one mode has |2πj+θ| ≤ π, where the actual shell characteristic has strictly positive real part in every shell dimension at least five. This gives a strictly negative constant in the manuscript’s convention for −log|det|. The finite-transfer proof takes the limit through the mode sum and the full four-momentum integral for any fixed unit polarization. On the transverse plane the bare Maxwell term ‖Q‖² tends to zero, so the same constant remains in the one-loop inverse propagator. Finite Fourier sections of the affine operator yield the exact signed cyclic coefficients of the negative log determinant and the ordered inverse coefficients for open endpoints. Each loop can carry any circle mode, including one-insertion vacuum loops. A positive mass, positive depth and the stated infrared prescription give joint integrability over routed photon and carrier momenta, together with absolute summability over independent modes. These results cover the specified comparison at fixed positive order. [Determinant coefficients](../UV/ContinueCompressedModesWords.lean) · [Continuum and reciprocal-lattice integrals](../UV/ContinueCompressedExterior.lean). [Manuscript proposition](../paper/expanded/UV.tex#L26826) · [Spin trace](../UV/ContinueNormalAllLegsSpin.lean) · [Shell positivity](../UV/ContinueNormalLegProfile.lean) · [Integrated Hessian](../UV/ContinueNormalLegHessian.lean) · [Transverse limit in the oriented sector chart](../UV/ContinueNormalLegTransfer.lean)

The filled-sea reference test now includes the equivalence between a constant scalar vacuum functional and commutation with the occupied projector. The finite-space proof uses the normal-ordered current and the actual Euclidean evolution. Its continuum necessity uses the existing positive particle–hole response on the tested window. The ordinary massive Dirac sea has a divergent unsubtracted static response at nonzero transfer. The two boost obstructions for the repaired exact-shell model now follow directly from covariance and positivity of integrated spectral tensors on the fixed plane. [Reference functional](../UV/ContinueSourceReviewPulse.lean) · [Dirac response](../UV/ContinueSourceReviewDirac.lean) · [Integrated spectral obstruction](../UV/ContinueRepairResultSpectralBand.lean).

For the free flat massive scalar at positive Poisson depth, a smooth compact probe supported at oriented GT length at least one has an exactly null reflected boundary covariance and a strictly positive mixed covariance. The four source entries therefore give a negative joint reflected norm. Lean checks the local massive derivative, Fourier inverse, support separation, positive Euclidean covariance, both sector charts, and the same obstruction for every nonzero finite law on positive depths. [Fourier resolvent](../UV/ContinueOSResolvent.lean) · [Joint reflection witness](../UV/ContinueOSJointWitness.lean) · [Sector transport](../UV/ContinueOSJointPlane.lean) · [Depth mixtures](../UV/ContinueOSDepthMixture.lean)

For the two interacting boundary tests, the unsubtracted and Wick-ordered quartics have strictly negative right slopes for their respective linear and centered quadratic probes under a jointly measurable Gaussian realization with the stated covariance and Wick moments. The proofs derive spacetime integrability, the four point contractions, the coincidence bound, and the Wick partition estimates. Lean constructs the jointly measurable massive field at positive depth. Under each normalized tilt, its corresponding probe has negative reflected expectation for every sufficiently small positive coupling. [Point contractions](../UV/ContinueOSPointSource.lean) · [Unsubtracted quartic](../UV/ContinueOSQuarticLaw.lean) · [Wick-ordered quartic](../UV/ContinueOSWickRealization.lean)

In the constitutive optical example, calibration of the tangent-ball volume gives the stated sampling exponents. The constrained magnetic extension gives the transverse oscillator with squared frequency k²+Lk³ and the exact frequency integral on a nonzero spatial mode. In the independent Dirichlet fluctuation model, the complete rectangular Wilson current has infinite time-smeared variance at every positive depth. A quadratic number of transverse odd modes survive in each sufficiently large shell. The [charged estimate](#the-physical-electromagnetic-quotient) now holds at arbitrary finite hopping for the two constrained weights. [Sampling volume](../UV/ContinueConstitutiveVolume.lean) · [Magnetic symbol](../UV/ContinueConstitutiveMagnetic.lean) · [Closed current and shell variance](../UV/ContinueOpticalNormalVariance.lean)

The positive-shell coarea proof derives the weight `1/(2κ)` and the branch-routed measure as a pushforward of the full covector. The shell limit holds on compact continuous tests in all four momentum coordinates and includes the massless regular sheet. The spin and discrete support delta normalize against the induced spatial measure. The opposite-side pair at common height has mass `π/h`. For a uniform first-order height expansion of the tested numerator, the zeroth shell coefficient determines whether the limit can be finite and the first height coefficient gives its contact term. The same-side square converges to the same finite part with the prescribed signed imaginary delta derivative. A simple normal zero with nonzero derivative gives two-sided logarithmic comparisons for the absolute integral on a half chart. A quadratic zero gives a bound on the entire finite chart independent of height. [Four-momentum shell proof](../UV/ExtendShellMeasure.lean) · [Coincident shells](../paper/expanded/UV.tex#L16640) · [Contact bounds](../UV/NextShellContact.lean)

The tested canonical covariance can be differentiated under the full regular chart integral at each positive height with the density held fixed. The limit uses the principal value for the unit variation and the finite part and delta derivative for the possibly transverse-dependent shell velocity. The complex numerator jump on the full compact product chart is stable under uniformly vanishing `C¹` errors. [Transverse response](../UV/ExtendTransverseResponse.lean) · [Transverse jump](../UV/ExtendTransverseJump.lean)

For the undamped fixed virtual carrier and every nonnegative mass, the four-momentum boundary is the sector-signed shell delta plus the evolution-signed directed principal value. At the cone tip the explicit angular subtraction gives the conjugate-Poisson principal value on compact Cartesian C² tests. [Fixed-carrier boundary](../UV/FixedCarrierShellBoundary.lean)

The stable-half principal branch gives the prescribed timelike phase. For positive mass and nonnegative depth, the full coefficient jump holds on compact Lipschitz real four-momentum tests across the branch edge. The principal value uses a normal coarea chart, with exact Jacobian on each axial sheet, and the ordinary inverse away from the shell. Its value is independent of the chart width. The shell term has coefficient `−2πi cos(am)` on the unselected two-sheet delta. At zero mass, the single-line jump holds on compact continuous real four-momentum tests through the cone tip. The Cartesian proof bounds the branch remainder by the locally integrable inverse square root of the absolute shell invariant after subtracting the same-height unit pole. The full jump has the timelike sine term and the unweighted delta on both axial sheets. Both limits reconstruct in the original directed quotient. For positive mass, Lean also checks the full stable-half scalar jump with its literal running numerator. It gives the signed real-boundary-weighted principal value and the sine residue on the difference of the axial sheets. Each prescribed side has its own full complex limit on compact Lipschitz tests. Its on-shell phase is `exp(iηam)`, its shell measure is the difference of the sheets with weights `1/(2ω)`, and the subtracted off-shell term is absolutely integrable. [Separate massive sides](../UV/ScalarLineSide.lean) · [Running principal value](../UV/MassiveRunningPole.lean) · [Full running jump](../UV/VerifyMassiveRunningJump.lean) · [Massive jump](../UV/ContinueStableMassiveJump.lean) · [Massless jump](../UV/ResumeStableCone.lean)

The four-momentum polar change of variables derives the normalized angular density `(1−u)/(π√(1−u²))` for the Lorentzian shell invariant on the unit sphere and the area factor `2π²`. Lean evaluates the simple and squared pole averages at each positive height in either orientation. On compact radial tests that equal one near the tip, the uncontracted square has imaginary part `ηπ² log(href/h)` with a uniformly bounded remainder. A smooth compact test witnesses the signed divergence. For the unweighted longitudinal quadratic numerator, the angularly integrated coefficients have an integrable radial majorant and the corresponding diagonal pairings have exact finite boundary limits on continuous compact radial tests. Spatial coordinate permutations and sign flips give one-third of the spatial trace for each diagonal entry and zero for all mixed entries. The full nonradial angular disintegration uses both axial sheets and the actual spatial unit sphere. Lean derives uniform normal value, slope, and Taylor remainder bounds from compact Cartesian C² tests and obtains the unweighted simple and quadratic squared-pole limits through the tip. [Polar change of variables](../UV/ContinueConePolar.lean) · [Angular density](../UV/ContinueConeAngularLaw.lean) · [Square log estimate](../UV/ContinueConeSquareLog.lean) · [Quadratic limits](../UV/ContinueConeTensorLimit.lean) · [Spatial and mixed components](../UV/ContinueConeTensorComponents.lean) · [Nonradial boundary](../UV/AdvanceConeAngularBoundary.lean)

At nonnegative depth the massless stable-half longitudinal coefficient splits into a double pole, an inverse-cube principal root term, a simple pole, and a residual bounded by the locally integrable inverse square root. Cartesian integration by parts uses the actual momentum from the quadratic numerator to move the derivative onto a compact test. This gives the fractional term through the tip in every pair of intrinsic unit directions. Combining all four terms gives the complete longitudinal coefficient and its directed boundary limit on every compact Cartesian C² test. For the physical running numerator, the axial sign folds the two normalized sheet amplitudes into their half-difference. With the stable-half kernel at nonnegative depth, the same-height simple and longitudinal terms converge on compact Cartesian C² tests through the tip. In the fractional term, differentiating the running sign adds the axial trace of the inverse root with coefficient twice the depth times the axial derivative component. The trace converges in the three spatial coordinates with the integrable inverse norm. The ghost and resolved Maxwell templates use this limit, the fixed pole unit and the exact two covariant momentum slots. The scalar readout at zero axial momentum is a measurable totalization on a null set. [Running angular limits](../UV/ExtendRunningAngularBoundary.lean) · [Axial trace](../UV/VerifyRunningFractional.lean) · [Directed templates](../UV/VerifyRunningLines.lean) · [Exact split](../UV/AdvanceStableSquare.lean) · [Cartesian fractional term](../UV/AdvanceStableCartesian.lean) · [Complete C² longitudinal limit](../UV/AdvanceStableLongitudinalSmooth.lean)

The scalar line also has a common-height boundary whenever the kernel has the stated local shell-subtraction bound. Every scalar profile of real class C¹ satisfies this bound at every nonnegative mass and arbitrary real depth parameter. For the stable-half profile, the positive-mass proof uses a bound on its prescribed side and the zero-mass proof handles the square-root singularity explicitly. Tests vanishing in a strip around zero axial frequency form a domain where multiplication by the running sign preserves C² and the extracted and directed descriptions agree. [Shell subtraction](../UV/ScalarKernelBoundary.lean) · [Kernel hypotheses](../UV/ScalarProfileBounds.lean) · [Axial multiplier domain](../UV/ScalarMultiplierDomain.lean)

For each fixed compact support, Lean constructs the complete complex test space with norm given by the maximum of the uniform norms of the test, its first derivative, and its second derivative. The stable-half scalar, ghost and resolved Maxwell limits yield continuous coefficient functionals in this norm. Their values reconstruct in the original directed quotient. A jointly C² multiplier can also vary with the same boundary height. This gives the full massless Maxwell template for every real-C² scalar profile, every real gauge parameter and both intrinsic unit directions through the cone tip. The proof gives an order-at-most-two bound on each compact support. General momentum routings and identification with a completed source Hessian remain open. [Test space](../UV/SectorPlaneTestSpace.lean) · [Boundary estimates](../UV/SectorPlaneBoundaryFunctional.lean) · [Stable lines](../UV/SectorPlaneLineDistributions.lean) · [Moving tests](../UV/SectorPlaneMovingTests.lean) · [Maxwell multipliers](../UV/SectorPlaneGaugeMultiplier.lean) · [Gauge data and Euclidean inverse](../UV/SectorPlaneGaugeData.lean)

For two uncut scalar lines carrying the same four-momentum on one locked sector plane, both normalized running units enter the product. They give the factor `−η₁η₂` off the null axial hyperplane, where `ηᵢ = σₛ σ_εᵢ`. Both lines use the same positive pole height in the fixed unit direction. Lean classifies the principal stable-half product for every pair of nonnegative depths and masses. A boundary here is a continuous linear functional on each compact Cartesian C² test space obtained by integrating the original directed product and then sending the common height to zero. [Two-line definition](../UV/SectorPlaneScalarProduct.lean) · [Necessary and sufficient condition](../UV/SectorPlaneStablePairCriterion.lean)

| Shells | Prescribed sides | Common-height boundary |
| --- | --- | --- |
| Distinct squared masses | Either choice for each line | Exists, including when one mass is zero. [Distinct-shell proof](../UV/SectorPlaneStableProduct.lean) |
| Equal positive mass | Same | Exists on tests crossing either mass sheet. The Euler integration-by-parts identity reduces the undressed square to a simple pole, and the stable-half multiplier is smooth on the prescribed side near the mass shell. [Squared pole](../UV/SectorPlaneMassiveSquare.lean) · [Stable-half proof](../UV/SectorPlaneStableMassiveSquare.lean) |
| Equal mass, including zero | Opposite | Multiplication by the height gives the finite shell residue `π exp(iη₁(a₁−a₂)m) Sₘ(f)`, where `Sₘ` integrates over both mass sheets with their coarea weights. A smooth compact test has nonzero residue, so the unscaled pairing diverges at order `1/h`. [Residue](../UV/SectorPlaneStablePinch.lean) · [Witness](../UV/SectorPlanePinchWitness.lean) |
| Both masses zero | Same | On a smooth compact radial test equal to one near the cone tip, the extracted imaginary part is `−ηπ² log(1/h) + O(1)`. The stable-half depth correction stays bounded. [Angular estimate](../UV/SectorPlaneFractionalAngle.lean) · [Cone-tip witness](../UV/SectorPlaneMasslessStableSquare.lean) |

The obstructions arise on compact four-momentum tests. Large-momentum damping alone cannot control either singular pole limit. For globally real-C² profiles the distinct-shell and positive-mass same-side existence proofs also apply at arbitrary real depth parameters. [Manuscript’s regular-shell calculation](../paper/expanded/UV.tex#L16640) · [Manuscript’s four-dimensional cone calculation](../paper/expanded/UV.tex#L16882)

At positive mass the same prescribed side admits every finite order of the bare repeated pole with a compact test of sufficient differentiability. The exact finite-height Euler identity reduces a pole of order `n+1` to the simple pole paired against an iterated differential operator on the test, with the full factor `(m²−iηh)^(−n)`. The limit gives the principal-value and mass-shell functional on that differentiated test. A jointly differentiable multiplier can move with the common height. For the original product of `n+1` stable-half scalar lines at any nonnegative individual depths, the positive-mass same-side boundary holds on compact Cartesian `C^(n+2)` complex tests. The finite-height numerator retains the product of the running units and combines the stable-half depths by addition. [Euler reduction](../UV/ContinuePoleOrderEuler.lean) · [Moving tests and directed power](../UV/ContinuePoleOrderMoving.lean) · [Actual stable-half product](../UV/ContinuePoleOrderLines.lean)

For two translated routings on one plane, a compact test whose support has no common zero of the two denominators yields a continuous boundary functional for a jointly C² numerator. The finite-height identity decomposes the product into two translated simple poles with smooth coefficients. The literal scalar proof uses each routed momentum's own normalized running unit. It covers real-C² profiles when the shifts agree in the axial slot or the support avoids both axial-zero slices. Stable-half profiles at nonnegative depth are covered on these supports where both routed invariants also stay away from zero. In the symmetric rest routing at nonzero transfer, the shells meet exactly when the absolute energy is at least the sum of the masses or at most their absolute difference. The proof gives the axial coordinate and transverse radius of the intersection. For equal mass the first such energy is `2m`. On that common shell at positive transfer the running signs are `+1` and `−1` for the two routed lines. A nonzero real null transfer cannot join two equal-mass timelike shell momenta. [Translated-pole estimate](../UV/ContinueShiftedPole.lean) · [Actual scalar lines](../UV/ContinueShiftedScalar.lean) · [Shell geometry](../UV/ContinueShiftedShellGeometry.lean) · [Threshold argument in the manuscript](../paper/expanded/UV.tex#L31593)

Above the equal-positive-mass rest threshold `t > 2m`, both actual shifted shells meet on the sphere of radius `r = √((t/2)²−m²)`. The normal derivatives are independent with determinant `−4tr` in the unit axial and radial directions. The exact four-momentum change of variables retains the spatial unit-sphere average, its area `4π`, and the density `r/(4t)` in the two real normals. The original stable-half scalar lines converge on compact Cartesian C² tests near the whole common sphere at every pair of nonnegative depths and prescribed sides. The limit contains the tensor principal value and both signed single-shell terms. In the double-shell term the two running signs are `+1` and `−1`. The `η₁η₂` from the running numerators cancels the same factor in the pole contact, leaving the geometric coefficient `−π³r/t` times the tested average and the phase `exp(i m(η₁a+η₂b))`. This is an analytic boundary on one locked plane. Sum-threshold tangencies in the local positive-mass rest chart are treated below. Other momentum routings and complete-graph physical cut matching remain open. [Unit directions and Jacobian](../UV/ContinueTransverseKinematics.lean) · [Independent-normal formula](../UV/ContinueTransverseChartMoving.lean) · [Original directed product](../UV/ContinueTransverseRestBoundary.lean)

At the exact equal-positive-mass rest threshold `t = 2m`, the two distinct routed lines meet only at the zero loop covector. The independent-normal chart degenerates there. The exact common-height axial roots give a near denominator gap of order `r²` as the spatial radius `r` tends to zero, and the original three-dimensional spatial measure supplies the compensating factor `r²`. For real-C¹ scalar profiles and compact Cartesian C² tests in the axial strip, the original directed pairing converges to a radial integral of axial principal values and signed shell evaluations. It keeps both routed running units, the same positive height for both inverses, and the spatial unit sphere. The literal stable-half profiles at nonnegative depths satisfy the same limit if the test is also supported in `‖q⊥‖ ≤ m/8`, where both routed arguments stay on their timelike rims. [Threshold roots](../UV/ContinueRestThresholdRoots.lean) · [Gap and radial majorant](../UV/ContinueRestThresholdRadial.lean) · [Original scalar limit](../UV/ContinueRestThresholdScalar.lean) · [Manuscript pinch analysis](../paper/expanded/UV.tex#L31593)

The local rest sum-threshold result also covers two unequal positive masses. Lean starts with the symmetric shifts `±(m₁+m₂)/2` and translates axially to the unique common shell point at `((m₁−m₂)/2,0)`. The same positive pole height is used for the two directed inverses. The routed running units remain opposite, with sides determined by the two evolution labels. The exact compensated radial weight tends to `A₁A₂/(A₁+A₂)` with `Aᵢ = √(mᵢ²+r²)+mᵢ`. The literal stable-half pair has a boundary on compact Cartesian C² tests in the translated strip `|q∥| ≤ min(m₁,m₂)/2` and `‖q⊥‖ ≤ min(m₁,m₂)/8`. The limit uses axial principal values and signed shell evaluations integrated over the actual spatial unit sphere and radial measure. [Threshold limit](../UV/ContinueThresholdExpansionStable.lean) · [Kinematics and radial weight](../UV/ContinueThresholdExpansionGeometry.lean)

On a fixed regular shell chart, Lean extracts the first character from the literal product of a directed numerator and the vectorial inverse. The one-sided analytic pairing carries the principal value and the shell term with sign `−iηπ`. On the compact test support the proof allows uniform convergence of the numerator and its first derivative. It reconstructs each boundary in the same quotient and gives the jump as the principal value of the numerator difference and `−iπ` times the shell integral of their sum. [Coefficient and jump](../UV/ContinueCutBoundary.lean) · [C¹ multiplier](../UV/ContinueCutMultiplier.lean) · [Manuscript equations](../paper/expanded/UV.tex#L16724)

The physical Hilbert adjoint gives the unitarity identity and its forward channel sum for normalizable packets under the stated unitarity and completeness hypotheses. The channel measure includes the exact signed one-particle shell factor. Extracting the sharp-momentum coefficient, including its common momentum distribution, and matching physical cuts with analytic discontinuities of complete graphs remain open. [Physical adjoint](../UV/ResumeOpticalOperator.lean) · [Channel resolution](../UV/ResumeOpticalResolution.lean)

Use `verified` when the Lean statement and its premises cover the complete named result. Use `partial` when a specific clause, supporting estimate, or restricted case has a checked proof. A `pending` entry has no cited proof of the revised claim. The unified quantum source postulate, physical Osterwalder–Schrader completion, and cut–discontinuity matching remain source assumptions. They are not added as trusted Lean axioms.

The marked-network Green product and alternating polygon criterion now include zero edge masses. The routed calculation gives the exact shifted Gaussian for full-column-rank routing. Under positive edge masses, bounded shifts and transverse marks bounded below by positive multiples of one depth, the normalized nested absolute integral with fixed momentum and time-power weights is bounded by a finite inverse power of that depth. An arbitrary finite list of literal displacement readouts gives an exact polynomial times the coherent Gaussian. The corresponding joint bound supports one common positive depth law with a sufficient inverse moment. The same bound transfers through the Jordan total variation of a signed law and through a positive norm-dominating measure for the real and imaginary costs of a complex law. [Displacement products](../UV/VerifyNetworkMarkedPolynomial.lean) · [Marked common law](../UV/VerifyNetworkMarkedLaw.lean) · [Mass-zero endpoint](../UV/AdvanceNetworkMassless.lean) · [Routed integral](../UV/AdvanceNetworkRouted.lean) · [Joint cost](../UV/AdvanceNetworkJoint.lean)

For finite retained Gaussian scores, the literal seam Fourier integral gives the determinant of the full seam-and-score Gram matrix. At full row rank its normalized mass is `(2π)^(−2(c+L)) B_M^(−2)`. Rank loss gives an infinite unweighted mass. Lean proves the Schur minimum, the score-shear invariance, and the inverse-block cofactor formula using actual score-row deletions. For every real momentum-weight exponent `h ≥ 0`, the literal weighted integral is comparable to the unweighted mass times the stated cofactor factor. The ordered-width powers give the necessary and sufficient strict face inequalities under the stated two-sided product weight. Equality on any face causes divergence, and an upper weight bound alone suffices for convergence. [Manuscript proposition](../paper/expanded/UV.tex#L3504) · [Schur form](../UV/ContinueRetainedGaussianSchur.lean) · [Literal seam coefficient](../UV/ContinueRetainedGaussianSewing.lean) · [Degenerate case](../UV/ContinueRetainedGaussianDegenerate.lean) · [Weighted sewn integral](../UV/ContinueRetainedGaussianMomentTransport.lean) · [Width criterion](../UV/ContinueRetainedFacesGaussian.lean)

For the relative Wilson interaction on a fixed four-torus, each positive mixed derivative of the endpoint survives subtraction of the field-independent reference. Every routed finite graph with the massive free Dirac inverse, cube-averaged contacts, fixed Fourier probes and zero-mode-fixed transverse photons has absolute momentum sum at most `B r^(−2αL−2P)`. Here `0 < r ≤ 1`, `σ² = κr^α` with `κ, α > 0`, `L` counts closed charged cycles, and `P` counts sewn photon lines. Integrability of that one inverse moment suffices to integrate the absolute graph over all momenta and the common depth. The constant can depend on the graph shape, mass, lattice and width parameters. [Graph estimates and shared-depth theorem](../UV/RelativeChordGraphs.lean) · [Manuscript proposition](../paper/current/UV.tex#L9758)

For the relative Wilson interaction `Y_b = T_b − T₀`, Lean now bounds the kernel uniformly in the real electric charge. On one period cell its absolute row integral is at most `4Γ(5/2)/σ`. Each spin entry integrated against a unit-modulus wave costs `O(V/σ²)` after squaring, and the full squared spin-kernel integral costs `O(V/σ⁶)`. For the actual massive free Dirac propagator on an arbitrary full-rank reciprocal lattice, summing the spin and frequency costs after multiplication by the propagator gives a squared Hilbert–Schmidt bound of `O(σ⁻⁴)`. The two Fourier estimates follow from Bessel’s inequality applied to the normalized cell waves and the actual endpoint. The singular massive heat lift at distance `ρ > 0` costs at most `4m/ρ² + 16/ρ³`. Pairing the inverse-cube singularity and a bounded regular part with the Gaussian derivative envelope gives an integrable trace test of order `σ⁻⁴` on the locked sector plane. [Manuscript proposition](../paper/current/UV.tex#L9758) · [Relative endpoint estimates](../UV/RelativeChordEndpoint.lean) · [Fourier spin sums and ordinary determinant](../UV/RelativeChordModes.lean) · [Singular lift and trace test](../UV/RelativeChordTrace.lean)

At `σ² = κr`, `κ > 0`, a determinant bounded by `exp(C/r²)` is integrable against the minimizing radial envelope `r⁴ exp(−A/r³)`, `A > 0`, even with any fixed extra inverse power of depth. This proves the radial estimate needed for differentiated terms. The periodized massive Dirac heat lift now recovers the exact free spin matrix on every dual torus character. At distance `d > 0` from the period lattice its norm is bounded by a lattice-dependent constant plus `(4π)⁻²(4m/d² + 16/d³)`. After summing all periodic images and all sixteen spin terms, the absolute double integral of the relative Wilson endpoint paired with the returning Dirac kernel is bounded by `VC/σ⁴`, uniformly in real charge. For a continuous field this is a Bochner-integrable kernel contraction. Every finite filtered trace equals the corresponding position integral with the filtered returning kernel. [Absolute spin pairing](../UV/RelativeChordPairing.lean) [Massive heat lift and Fourier coefficients](../UV/RelativeChordGreen.lean) · [Uniform torus bound](../UV/RelativeChordTorus.lean) [Radial estimate](../UV/RelativeChordTrace.lean) · [Manuscript determinant bound](../paper/current/UV.tex#L9792)

For a nonempty finite set of momenta `E`, weighting mode `k` by the number of pairs in `E × E` with difference `k` divided by `|E|` gives a nonnegative Fourier averaging density of integral one. The ordinary determinant of this finite weighted matrix has modulus at most `exp(C/σ⁴)` uniformly in `E`, the real charge and the continuous background. Growing cubes recover every fixed frequency. At minimizing width, the same integrable radial majorant controls all these finite determinants. The second regularized determinant of the unweighted matrix converges over all finite Fourier-spin sections. If the diagonal traced over the four spin components is absolutely summable over momenta, the ordinary unweighted determinant converges along every exhaustion by complete momentum spin blocks and inherits the exponential bound. The [smooth periodic readout proof](../UV/ChordFinishNuclear.lean) establishes nuclearity on every flat four-torus. The [Maxwell calculation](../UV/ChordFlatVacuum.lean) includes the nonconstant readouts of the specified minimizing preparation. [Fourier matrix](../UV/RelativeChordFourierBlocks.lean) · [Filtered return and trace](../UV/RelativeChordFourierAverage.lean) · [Normalized weights](../UV/RelativeChordPositiveWeights.lean) · [Determinant limits and radial domination](../UV/RelativeChordDeterminantLimit.lean)

For any positive heat width and an external field `t u` in a unit direction of the locked sector plane, unfolding the periodized chord gives the exact shifted block `kinetic(q + e t u) − kinetic(q)`. Its product with the massive free inverse has summable block norms for every positive width. For `0 < σ ≤ 1` the double cell integral agrees with the square-kernel operator used in the general field-uniform bound. Lean constructs the rank-one nuclear expansion on the full Fourier-spin Hilbert space. The ordinary determinant is strictly positive, and its real logarithm is the absolutely convergent sum of the manuscript’s shifted log densities over all reciprocal momenta. The sum is even in the external amplitude. Each inversion-symmetric finite section has vanishing first variation at zero and retains the direct contact in its second variation. As the reciprocal spacing decreases to zero, the log divided by the physical volume `(2π/d)⁴` tends to the continuum integral with normalization `d⁴p/(2π)⁴`. This is an externally applied constant test. The Maxwell integration retains its fixed zero mode. [Chord unfolding](../UV/RelativeChordLiftedColumn.lean) · [Nuclear expansion](../UV/RelativeChordConstantNuclear.lean) · [Positive ordinary determinant](../UV/RelativeChordConstantProduct.lean) · [Finite-section response](../UV/RelativeChordConstantResponse.lean) · [Per-volume limit](../UV/RelativeChordConstantVolume.lean)

At fixed positive mass and heat width, the constant-field log density admits two derivatives in the amplitude along every unit direction of the Euclidean sector plane. A single integrable momentum bound controls the logarithm and both derivatives on each bounded amplitude interval. Differentiation commutes with the infinite Fourier sum, the continuum integral and the limit of increasing physical boxes. The first derivative at zero field vanishes in the full box and continuum. An orthogonal reflection carries any unit test into any other, so each continuum directional Hessian at zero equals one quarter of its trace. [Differentiation of the log](../UV/RelativeChordDifferentiatedLog.lean) · [Volume limit](../UV/RelativeChordHessianLimit.lean) · [Unit-direction identity](../UV/RelativeChordSoftIsotropy.lean)

For two external probes with transfers `p` and `−p`, Lean evaluates the positive-logarithm combination of the direct two-mark contact and the two single-mark insertions with massive free inverses. Their signed sum tends to that same Hessian as the transfer tends to zero. In a growing cubic box the reciprocal spacing and transfer may approach zero at independent rates, including along nonzero allowed transverse probes. Each probe contributes its harmonic factor. The proof uses the full spin trace and the original Euclidean sector-plane chart. [Wilson marks and spin identity](../UV/RelativeChordSoftIdentity.lean) · [Simultaneous soft and volume limits](../UV/RelativeChordSoftLimit.lean)

The absolute continuum momentum integral has a bound proportional to `1 + σ⁻⁴`, uniform in external transfer and unit direction. Thus the continuum soft limit passes through one common probability law with a measurable positive heat width, finite inverse fourth moment and a measurable nonnegative harmonic width. For a fixed mass-independent law the soft coefficient tends to `−3e²⟨σ⁻²⟩/(16π²)` as the mass decreases to zero. Its product with the squared mass tends to `3e²⟨σ⁻⁴⟩/(32π²)` at large mass. For nonzero charge at least one positive mass makes the soft graph vanish in every unit direction. At fixed positive width the [Cartesian matrix-square calculation](../UV/ChordSoftSquare.lean) proves that the integral of the trace of $(Dh)^2$ before Fourier normalization is $3\pi^2/(2\sigma^4)$. The trace of $Dh$ integrates to zero. The [unexpanded determinant and differentiation argument](../UV/ChordFinishUnits.lean) covers arbitrary full-rank period cells with the stated background moment and radial hypotheses. [Manuscript calculation](../paper/current/UV.tex#L9836) · [Width bound](../UV/RelativeChordSoftWidth.lean) · [Common-depth graph limit](../UV/RelativeChordSharedSoft.lean) · [Mass limits](../UV/ContinueRelativeSoftDeterminant.lean)

The same relative chord has the exact tree factor `g(x) = exp(x)(1+2x)`, with `x = m²σ²`. The on-shell continuation uses the prescribed branch, height and pole unit and the Breit transfer uses an actual unit vector. The outside-phase normalization has strictly negative soft response at each positive fixed width. A single bounded-width common-law outside normalization also gives a strictly negative average under the stated inverse-moment condition. With the factor inside the phase, the soft coefficient scales quadratically, so positive normalization preserves each matching zero. [Tree factor](../UV/ContinueRelativeCharge.lean) · [Breit limit](../UV/ContinueRelativeChargeBreit.lean) · [Depth normalization](../UV/ContinueRelativeChargeNormalization.lean) · [Single outside normalization](../UV/ContinueRelativeChargeAverage.lean) · [Manuscript analysis](../paper/expanded/UV.tex#L9778)

The [common-depth fourth-order theorem](#fourth-order-response-at-a-common-depth) derives the lattice estimates and the positive variance limit for the paired relative Wilson comparison.

For [chirality-preserving endpoint maps](../UV/SpectralChiralBlock.lean), the opposite-chirality projection kills the scalar mass term. The operator norm of the remaining slash matrix is exactly the momentum norm. Lean proves the integrated bound with the stated endpoint growth and inverse moment.

The [finite inverse half-moment test](../paper/current/UV.tex#L11170) concerns the free vector symbol averaged over one momentum-independent positive lapse law. Lean [bounds the fixed-lapse tail](../UV/SpectralLapseTail.lean) by $\pi/\sqrt a$ and [sums the discrete ray](../UV/SpectralLapseRay.lean) at $z_n=m^2cn^2$, $n\ge 1$. With $a=m^2\tau$ the proof gives
$$
\sum_{n\ge1}\frac{z_n\overline F_V(z_n)}n
\le \sqrt c + \frac{1+\pi}{2}\mathbb E[a^{-1/2}].
$$
The first term improves the manuscript's $2\sqrt c$. Beyond the first $\lceil 1/\sqrt{ac}\rceil$ samples, a bounded primitive of the hyperbolic secant and a monotone correction bound the entire tail by telescoping. A common unsubtracted positive Stieltjes law would make the sampled $z_n\overline F_V(z_n)$ nondecreasing from a positive first value, contradicting summability. This argument uses only the samples on this ray.

The [restored-source calculation](../UV/RestoredResponse.lean) differentiates the inverse between momentum slots. The incoming end carries the regular heat-core inverse. In the two-sided analytic factorization, assigning $qP$ to the on-shell forward probe gives residue $2q$ in the logarithmic probe derivative of the outer determinants. The spin factor follows from the explicit rest projector on the chosen carrier. These are local analytic results before the sector-plane vectorial boundary value.

The [one-line Gaussian estimate](../UV/HeatLineCoincidence.lean) attains the Gamma budget exactly in the massless case. The same file proves divergence of the massless coincidence average for the zero-winding half-order selector, with the value $1/(32\pi^2r^2)$ at fixed positive depth.

For the positive spectral-weight obstruction, Lean shows that matching the free carrier pole up to inverse-cubic little-o error forces a positive scalar spectral measure to be the free atom on a unit axial eigenspinor. The same eigenspinor obeys the exact two-frequency inequality for a positive probability representation. In the charged Hilbert-space comparison, the resolvent variance identity and the effect of strictly positive reweighting give the conditional contradiction with a nontrivial transverse perturbation. The explicit Gaussian cosine coefficient is nonzero after the actual free inverse. For the [charged open covariance on both carrier grids](#the-charged-open-covariance-on-both-carrier-grids), the interacting kernel estimate and support argument now give the required contradiction. [Manuscript proposition](../paper/expanded/UV.tex#L10154) · [Scalar rigidity](../UV/ContinueRelativeSpectralMoment.lean) · [Two-frequency test](../UV/ContinueRelativeSpectralTest.lean) · [Conditional exclusion](../UV/ContinueRelativeSpectralObstruction.lean) · [Cosine coefficient](../UV/ContinueRelativeSpectralMark.lean)

The directional-power theorem now gives a necessary and sufficient test for the literal absolute momentum integral. It covers nonzero complex polynomial insertions, positive real line exponents and arbitrary fixed affine route shifts. The real symmetric precision must be positive semidefinite, the drift must vanish on its kernel, and the common kernel of the precision and all routes must be zero. For every subset `S` with `dim K_S > 0`, the strict inequality is `2∑_{e∈S}νₑ > dim K_S+n_{K_S}(P)`. The degree is attained on a nonzero restriction to an actual real affine ray. The proof preserves the complete polynomial under the absolute value, accounts for all simultaneous scales by ordered Schwinger sectors, and shows that equality forces divergence. The theorem applies to source terms whose absolute integrands have the displayed model form. [Original-model criterion](../UV/ContinueNetworkPowerCriterion.lean) · [Ordered Schwinger sectors](../UV/ContinueNetworkOrderedFlags.lean) · [Polynomial degree](../UV/ContinueNetworkPrecisionDegreeChart.lean) · [Manuscript theorem](../paper/expanded/UV.tex#L3275)

For the specified quartic curvature action on the mean-zero four-torus, every pairing in the Gaussian expansion of an actual action power gives a routed graph with its exact covariance factors and multiplicity. The theorem includes vacuum graphs and arbitrary finite elementary Fourier insertions, including repetitions. A spherical cutoff omitting a probe gives a zero contribution. After integrating over the common finite depth law, the absolute momentum tail of each graph is bounded by `C(G,s) M^(−s)` for every fixed `s > 0`, uniformly in the spherical cutoffs. The complete relative determinant gives zero weight to a possible zero-depth atom in the unrestricted graph. [Manuscript theorem](../paper/expanded/UV.tex#L3924) · [Wick pairings](../UV/CurvatureWickMatchings.lean) · [Graph incidences](../UV/CurvatureWickIncidence.lean) · [Action identity and tails](../UV/CurvatureWickGraphs.lean)

The spectral cross coefficient has the exact continuum-plus-atom Stieltjes form in each admitted case, and Lean rules out ordinary signed measures at the generic embedded pole. The actual Jordan total-variation transform has the checked leading term `2 exp(aM) log(a²x)/(π²x)` with an error of order `1/x` for each admitted spectrum at positive depth, including the threshold and embedded sine-zero cases. The proof of uniqueness recovers the actual Jordan parts from a single reference-weighted total-variation bound via compact moment determinacy. Both diagonal entries of the positive matrix completion equal that variation. [Sharp tail](../UV/ContinueCrossTailSharp.lean) · [Uniqueness](../UV/ContinueCrossUniqueness.lean) · [Matrix completion](../UV/ContinueCrossTailCompletion.lean) · [Spectral measure](../UV/VerifySpectrumCrossMeasure.lean)

For a smooth state with a finite squared-density law, the midpoint cost is finite exactly when the first nonzero normal Taylor jet has degree `j` with `2j > b`, where `b` is the measured normal dimension. The proof derives the Taylor remainder from the smooth state and checks the strictly positive angular coefficient on the actual unit sphere. The critical radial power gives the logarithm at equality. For a normalized shared-return law with finite first uncut mean and nonzero magnetic coefficient, the actual double-tag coefficient has a right cutoff limit that is finite exactly when the coincident atom vanishes and the local inverse fourth moment is finite. For the normalized odd-oscillator density, the same variance grows as `C(1−2^(−1/2))/(π^(3/2)√δ)`, so this higher-order obstruction occurs even though the uncut mean is finite. [Smooth midpoint](../UV/ContinueVisitSmoothMidpoint.lean) · [Double-tag limit](../UV/ContinueVisitVarianceLimit.lean) · [Odd-oscillator asymptotic](../UV/ContinueVisitOscillator.lean) · [Visit equations](equations-expanded.md)

If the source retains the basepoint, the actual marked law `ν(dr)|φᵣ(y)|²dy` disintegrates through `y−r`. Under finite integrated normal kinetic energy, almost-everywhere vanishing of the continuous fiber at its own basepoint is equivalent to finiteness of the joint return cost. The integrated Hardy bound has coefficient `2/π`. For a represented real symmetric collar heat kernel satisfying the semigroup diagonal and the stated short-tip and determinant bounds, the actual weighted Hilbert–Schmidt basis sum equals the diagonal integral on the same radial coordinate and is jointly integrable in proper time. Constructing the singular kernel with those hypotheses remains open. [Marked Hardy proof](../UV/ContinueVisitMarkedHardy.lean) · [Hilbert–Schmidt identity](../UV/ContinueCollarHSIdentity.lean) · [Joint proper-time bound](../UV/ContinueCollarHSJoint.lean)

In the two-block transverse Maxwell comparison, the actual Schur complements cancel under the internal trace at quadratic order. The quartic coefficient of the relative log determinant tends to −1/2 at large Euclidean squared momentum. Its four-momentum integral fails absolute convergence on the locked plane. The Gaussian marking result checks the degree factor in the trace of the measured Hessian for finite homogeneous photon polynomials in diagonal covariance coordinates, including vanishing variances. For measure-preserving reorderings of complete contractions, it also checks the absolute sewing bound and the positive-band obstruction. [Internal doublet](../UV/SectorPlaneDoublet.lean) · [Marked Gaussian Hessian](../UV/MarkedPhotonMonomial.lean) · [Continuum sewing](../UV/MarkedPhotonSewing.lean)

For a jointly stationary law with an ergodic photon marginal, a translation-covariant two-port kernel that is translation invariant almost surely is independent of the photon field. Every finite test projection then gives half the trace of the mean kernel times the photon covariance, including for signed integrable entries. The manuscript's free-Maxwell mixing argument and the identification of the two-port weight from a completed source require their own proofs. [Manuscript proposition](../paper/expanded/UV.tex#L42313) · [Ergodic sewing proof](../UV/ErgodicPhotonSewing.lean)

In the four-dimensional, normal-independent SU(2) specialization, the background Feynman Hessian has two shifted and three unshifted vector polarizations. The scalar ghost enters with weight −1 for each charged root. Lean obtains the magnetic and zero-field heat traces by localizing the operators on the same measurable region of positive finite four-volume. For every real normal background v, division by that volume and extraction of the quadratic magnetic response give −7/[2(4π)²] times the integral of exp(−tv²)/t over ε < t < T. At fixed T, the difference between that integral and log(T/ε) is at most (T−ε)v². This bare gauge response therefore diverges even with the normal polarization and ghosts included. [Manuscript proposition](../paper/expanded/UV.tex#L4125) · [Continuum Hessian](../UV/CompletionRootMagneticBackgroundAction.lean) · [Vector heat generator](../UV/CompletionRootMagneticVectorClosure.lean) · [Common-region response](../UV/CompletionRootMagneticSourceIdentification.lean) · [Ultraviolet bounds](../UV/RootMagneticResponse.lean)

For the rigid charge, the actual spatial solid angle sends an axial projection onto the uniform interval law with weight `2π`. Lean derives the two closed angular factors, the Coulomb prefactor and the positive angular exponent for nonzero charge and subluminal nonzero velocity. With the exact angular Laplace exponent, the scalar emitted-energy law is the convolution of a gamma law with a compound Poisson law. It is absolutely continuous and its near-threshold density is asymptotic to `C x^(α−1)/Γ(α)` with the displayed angular coefficient. The stated neutral transverse covariance has a positive atom on transverse tests at the prescribed carrier energy. The [Fock-space proof](../UV/RigidFinishEndpoint.lean) identifies these laws from the unshifted Hamiltonian in the total exponential Gram representation. The threshold is both the Rayleigh infimum and the least approximate spectral energy. [Solid-angle factors](../UV/ContinueRigidSphereFactors.lean) · [Scalar density edge](../UV/ContinueRigidSphereSupport.lean) · [Neutral atom and Coulomb prefactor](../UV/ContinueRigidSphereRadial.lean) · [Manuscript proposition](../paper/expanded/UV.tex#L44281)

For the transverse Abelian curvature block, the energy uses orthogonal unit momentum and polarization vectors on the chosen sector plane. At each squared frequency `y=ω²≥0`, the bounded continuous curvature coefficients and the two positive lower bounds determine a unique normalized half-line energy minimizer. Lean constructs it directly from coefficients given on the ray and proves its exact variational energy gap. The same solution minimizes the complex Fourier-mode energy, with equality fixing the amplitude pointwise and its weak slope almost everywhere. The boundary-flux derivative is the integral of `b_parallel u²`. The interior derivative is minus the integral of the positive Dirichlet kernel against `b_parallel u`. The kernel has flux jump −1. At every positive readout depth, frequency independence is equivalent to vanishing temporal curvature along the entire ray. The two constant pairings have the same static flux and extension, and their respective finite-frequency readouts are `exp(−r√(k²+ω²))` and `exp(−rk)`. A positive temporal strip gives the reciprocal-cosh bound, including finite time derivatives and the width-mixture estimate. [Manuscript proposition](../paper/expanded/UV.tex#L17307) · [Transverse mode](../UV/ContinueTemporalPolarization.lean) · [Transfer construction](../UV/ContinueTemporalExistence.lean) · [Minimizer and derivative formulas](../UV/ContinueTemporalMinimizer.lean) · [Complex Fourier modes](../UV/ContinueTemporalComplexMode.lean) · [Constant pairings](../UV/ContinueTemporalConstantPairings.lean) · [Optical attenuation](../UV/ContinueTemporalStripMixture.lean)

For a finite closed current in the signed arclength representation after overlap splitting, the tangents have norm one. Fourier inversion gives the strictly positive transverse slice coefficient in the normalized shell limit `R⁻³D_R → cφ ∑ mⱼ²Lⱼ`. A nonzero positive unsubtracted photon spectrum gives infinite response whenever the net current is nonzero. Fatou gives the averaged shell lower bound, and positive probability of a nonzero net current suffices for divergence of the averaged response. With both current marks smeared spatially at the same positive depth `r`, a finite total spectral weight `M₀` gives the upper bound `M₀L²/(16π²r²)`. This integrates over every carrier frequency and uses the actual four components of the conserved current. [Manuscript proposition](../paper/expanded/UV.tex#L17405) · [Shell limit](../UV/ContinueThinCurrentRadial.lean) · [Ensemble](../UV/ContinueThinCurrentEnsemble.lean) · [Spatial smearing](../UV/ContinueThinCurrentSmearing.lean)

For the Wilson heat link at fixed positive width, the finite bubble and direct contact on orthogonal unit directions give the signed radial integral, including its sphere normalization. Both radial branches together give a positive density on `0<y<exp(−1)/2`. For every integer `n≥0`, the exact nth derivative of the coefficient in `x=(ma)²>0` has strict sign `(−1)ⁿ`. The mixed variation of the finite-slot negative log determinant gives the bubble and contact. Gaussian bounds on their continuum four-momentum integrals justify both derivatives and identify the soft limit at the physical width. [Manuscript formula](../paper/expanded/UV.tex#L8603) · [Two-mark jet](../UV/ContinueHeatMaxwellSignJet.lean) · [Radial coefficient](../UV/ContinueHeatMaxwellSignResponse.lean) · [All mass derivatives](../UV/ContinueHeatMaxwellMassDerivatives.lean)

For the free vector coefficient of that same heat link, Lean verifies the entire integer-indexed Lambert pole locus at `a,m>0`, proves simplicity, and computes the nonzero residues. Exactly one pole is real. It has positive weight and is approached on both characters using the prescribed signed height and fixed pole unit. Infinitely many other poles lie off the real axis. A positive squared-mass Stieltjes transform is holomorphic near each of them, including after polynomial contact terms are added. The unmodified free coefficient also fails the positive unsubtracted spectral test on the positive Euclidean axis. This obstruction concerns the retained open field in this chart. [Manuscript equation](../paper/expanded/UV.tex#L8644) · [Lambert branches](../UV/ContinueHeatLinkBranches.lean) · [Residues](../UV/ContinueHeatLinkPoles.lean) · [Spectral and contact test](../UV/ContinueHeatLinkSpectralTest.lean) · [Vectorial sector-plane rim](../UV/ContinueHeatLinkSectorRim.lean)

### Unit-speed photon with fluctuating depth

The [proposition](../paper/current/UV.tex#L18339-L18470) asks about a single real transverse mode of spatial magnitude $k>0$ on the selected sector plane. Its spatial polarization is a unit vector orthogonal to the unit momentum direction. The depth is the **same dynamical position** $0<r\le r_*$ for all the modes. The midpoint and endpoint readouts have difference $d_r(k)=e^{-rk/2}-e^{-rk}$. The magnetic square of this difference is a constitutive choice.

**Free inputs.** The [final theorem](../UV/OpticalEndpointLightResult.lean) takes the [free product eigenbasis](../UV/OpticalEndpointLightProduct.lean), nonnegative vacuum-referenced levels with finite sublevel sets in both factors, and positivity of the two free Euclidean transfers. The free ground probability turns the product ground into the constant one. The unselected oscillator coordinates have unit second moment in these units and are independent of the radial position in that *free* probability. Only $\mathbb E_0[r^{-4}]<\infty$ is needed here. The [free product calculation](../UV/OpticalEndpointLightFreeTransfer.lean) and [heat deficit argument](../UV/OpticalEndpointLightHeatForm.lean) give compactness and modulus contraction. No such properties of the coupled Hamiltonian are supplied as inputs.

**Unsubtracted magnetic square.** The white-coordinate coefficient of a mode is $G_k=e\sqrt{k}\,d_r(k)/2$. The [full sum](../UV/OpticalEndpointLightIntegrated.lean) of $G_j^2\xi_j^2$ over the other modes is almost surely finite. Its square root defines a [closed graph](../UV/OpticalEndpointLightFreeGraph.lean) on the free form domain. Truncating moduli at one proves [density](../UV/OpticalEndpointLightTotal.lean). For the separate continuous-time slab estimate the [exact covariance](../UV/OpticalEndpointLightGreen.lean) and [positive relative trace](../UV/OpticalEndpointLightSlab.lean) give the fourth inverse-depth bound without a momentum cutoff.

**Selected ground.** In a phase-rotated number basis $y=i(a^\dagger-a)/\sqrt{2k}$. The [oscillator identity](../UV/OpticalEndpointLightSeparation.lean) separates its kinetic square, $k^2(1+e^2d_r(k)^2)y^2/2$, and the remaining form with the free vacuum reference $-k/2$. This keeps the vacuum contraction. Compactness yields a [complete spectral resolution](../UV/OpticalEndpointLightFrame.lean). For vectors with zero vacuum component, [lowering the occupation by one without the square-root weight](../UV/OpticalEndpointLightLowering.lean) saves at least $k$ times the squared norm. It follows that the bottom has [nonzero overlap](../UV/OpticalEndpointLightOverlap.lean) with the free product and every state less than $k$ above it has zero odd part. [Normalized long-time evolution](../UV/OpticalEndpointLightShift.lean) selects a ground vector $\Psi$ even in the presence of a degeneracy.

**The measured covariance.** In the chosen natural units a transition with carrier frequency $ν_i$ contributes mass $2ν_i|\langle i|y|\Psi\rangle|^2$ at $s=ν_i^2$. The [cosine transform](../UV/OpticalEndpointLightCovariance.lean) is $G(\omega,k)=\int (\omega^2+s)^{-1}\,d\rho_k(s)$ for every $\omega\ne0$. The odd-sector bound places the support in $s\ge k^2$ and eliminates any static contribution. Weighted occupation estimates justify both [commutator sum rules](../UV/OpticalEndpointLightSumRule.lean),

$$
\int d\rho_k=1,\qquad
\int s\,d\rho_k=k^2+4k\|G_k\Psi\|^2
  \le (1+e^2\delta_k)k^2,\qquad \delta_k=\min(1,r_*^2k^2/4).
$$

Convexity gives the lower comparison and support gives the upper one. Hence

$$
\frac{1}{\omega^2+(1+e^2\delta_k)k^2}\le G(\omega,k)\le\frac{1}{\omega^2+k^2},\qquad
\Pr\bigl(|s/k^2-1|\ge\varepsilon\bigr)
\le\frac{(2+\varepsilon)e^2\delta_k}{\varepsilon^2}.
$$

The [limit](../UV/ContinueRadialPhotonConcentration.lean) permits changing spatial volumes. At each finite $k>0$, if $e\ne0$ and the radial marginal is absolutely continuous, [a single spectral value](../UV/OpticalEndpointLightSpread.lean) would give an eigenvector of the [nonconstant multiplication operator](../UV/OpticalEndpointLightNonconstant.lean). Its level sets are null. At least two atoms therefore carry positive weight. The limiting speed and finite-momentum spread concern the same interacting law. This direct operator proof does not require identification of a conditional path determinant with the Hamiltonian transfer. Deriving this constitutive choice from a chiral action remains separate.

At a two-angle seam the diagonal Gauss average selects the integral weights `(q,−q)`. Lean differentiates the actual character and gives its energy as `q² uᵀMu/det M`, with `u=(1,1)`. The two positive metrics built from the normalized diagonal and relative axes share the same volume factor and single-leg energies, while their neutral-pair energies are `2q²/r⁸` and `2q²`. The latter potential multiplies the slab integral by a positive factor bounded above and below. The model radial power first fails integrability at the tenth variance moment. The [charged marginal](../UV/SelectionFinishMarginal.lean) and [slab transfer](../UV/SelectionFinishAmplitude.lean) prove the distinction for the actual one-hop response, including the Gauss cost. For nonzero q the singular pair preparation has all moments and the constant pair preparation first fails at electric order twenty. [Manuscript proposition](../paper/expanded/UV.tex#L19394) · [Angular metrics and unit axes](../UV/ContinueSeamAngularMetric.lean) · [Character energy](../UV/ContinueSeamAngularCharacter.lean) · [Slab and moment bounds](../UV/ContinueSeamAngularTransfer.lean)

The [direct spectral proof](#flat-normal-holonomy-and-the-magnetic-trace) gives the relative heat-trace limit and divergence for the periodic Friedrichs operator. The [bridge calculation](../UV/ContinueNormalHolonomyBridgeLaw.lean) remains an independent conditional derivation.

**Horizontal magnetic comparison** ([manuscript](../paper/current/UV.tex#L7078)). Summing the stated Landau levels gives the [scalar coefficient](../UV/ContinueNormalHolonomyMagnetic.lean) $q=1/[6(4\pi)^2]$ and a uniform fourth-order remainder. Two distinct traces enter the proposition.

* **Full normal trace.** [MagneticBridgeTrace](../UV/MagneticBridgeTrace.lean) integrates over interior radii and a fixed probability law on continuous fluctuations. It kills paths leaving $(0,1)$, includes both inverse radial clocks and sums every angular mode. For this representation $t T_t(0)\to1/10$ and $t$ times the magnetic heat loss tends to $b^2/[60(4\pi)^2]$. The bounded positive measurable diffusion rate can vary along the surviving path. The convergent series in the field has coefficients indexed by $k$ at degree $k+2$. For every $k\ge2$ their absolute integrals against $dt/t$ are finite near zero.
* **Fixed preparation.** [MagneticPreparation](../UV/MagneticPreparation.lean) uses complex matrix elements, with an absolute bound obtained from two contracting endpoint marginals. Dividing the heat difference by $b^2$ gives $q$ times the zero-field heat operator in the operator-norm limit. For a positive summable mixture of unit vectors, strong continuity at zero gives a quadratic coefficient tending to $q$ times the sum of weights. For measurable entries and a countable mixture, the integrated error on $0<x\le y<\delta$ is bounded by $\eta\log(y/x)$ for any prescribed $\eta>0$ once $\delta$ is sufficiently small.

[Constant diffusivity](../UV/MagneticNormalSpectrum.lean) admits a direct spectral calculation. Lean uses the reciprocal eigenvalues of the canonical radial Green operators, including the neutral mode and all charged modes. The resulting complex heat operator is a strongly continuous contraction. The horizontal Landau sum at the specified degeneracy converges in operator norm. At every constant $\kappa>0$, this gives the quadratic response and the fixed-preparation divergence without a path representation.

**Variable radial diffusivity.** The direct proof works in the complete complex normal mode space. Let $x$ denote a horizontal eigenvalue, $M=\kappa_+$ and $W=M-\kappa$. In [each radial channel](../UV/MagneticRatePhysical.lean), $M-W$ acts as multiplication by $\kappa(r)$ almost everywhere. In general it does not commute with $H$. The [time-ordered series](../UV/MagneticRateMoments.lean) retains that order. With $E(t)=e^{-tH}$ and $A_0(t)=E(t)$, its recurrence is

$$
A_{n+1}(t)=(n+1)\int_0^1 u^n E(t-tu)\,W A_n(tu)\,du,
\qquad
U_x(t)=e^{-tMx}\sum_{n=0}^{\infty}\frac{(tx)^n}{n!} A_n(t).
$$

The [generator proof](../UV/MagneticRateGenerator.lean) identifies the right derivative at zero on its full domain. The [uniqueness proof](../UV/MagneticRateIdentification.lean) compares two strongly continuous contraction semigroups on each normal eigenvector and then on their dense span. Thus $U_x(t)$ is the heat evolution for $H+x\kappa$. The [Landau and free-plane integrations](../UV/MagneticRateLandau.lean) use the same per-unit-volume normalization as the scalar comparison. The [operator series](../UV/MagneticRateBands.lean) gives $qE(t)$ as the coefficient of $b^2$ before tracing either normal endpoint. For a [positive trace-class operator](../UV/MagneticRateState.lean) $\rho\ne0$ with any nuclear decomposition, the proof first pairs the loss with $\rho$ and takes the field limit in the complex trace. Only then does the diagonal action of $E(t)$ reduce the result to nonnegative weights in the normal eigenbasis. The [proper-time logarithm](../UV/MagneticRateResponse.lean) has coefficient $q\,\mathrm{Tr}(\rho)>0$. The preparation may have off-diagonal entries in that basis.

**Cartesian momenta and a uniform magnetic error.** Write $u=\|p\|^2$ in one free horizontal plane. The disk of squared radius $u\ge0$ has area $\pi u$, so the [pushforward](../UV/MagneticRatePlaneMeasure.lean#L47) of $d^2p/(2\pi)^2$ is $du/(4\pi)$ on the positive ray. With $b\ne0$, fix the position $x$ in the field plane and let $\psi_{n,|b|}$ denote its normalized oscillator modes. The [joint integral](../UV/MagneticRatePlaneRoot.lean#L29) for the magnetic diagonal is

$$
\sum_{n\ge0}\int_{\mathbb R^2}\frac{d^2p}{(2\pi)^2}
\int_{\mathbb R}\frac{dk}{2\pi}\,
|\psi_{n,|b|}(x+k/b)|^2\,
U_{(2n+1)|b|+\|p\|^2}(t).
$$

It converges absolutely in normal operator norm for every $t>0$. Integrating in $k$ gives $|b|/(2\pi)$ at every root and for either sign. The free diagonal uses two independent Cartesian planes. Denote the free diagonal minus the magnetic one by $D_b(t)$, with $D_0(t)=0$, and put $q=1/[6(4\pi)^2]$. For one constant $C$ depending on the admissible medium, [Lean proves](../UV/MagneticRatePlaneResult.lean#L19)

$$
\|D_b(t)-b^2 q E(t)\|\le C b^4 t^2
\qquad (b\in\mathbb R,\ t>0).
$$

Inside a fixed strip $|b|t\le r$ the even magnetic series has an [absolutely summable tail](../UV/MagneticRatePlaneMajorant.lean). Outside it the [free heat bound](../UV/MagneticRatePlaneGlobal.lean) controls both terms. This is an operator estimate before the normal trace. To use it with a fixed positive trace-class $\rho$, divide by $b^2$ at $b\ne0$ and pair with $\rho$. The error then tends to zero whenever $bt\to0$. Strong convergence of $E(t)$ at zero gives the [simultaneous limit](../UV/MagneticRatePlaneJointLimit.lean#L44)

$$
\lim_{\substack{t\downarrow0,\ bt\to0\\ b\ne0}}
\frac{\operatorname{Tr}(\rho D_b(t))}{b^2}=q\operatorname{Tr}(\rho).
$$

For fixed $b\ne0$ and $\rho\ne0$ the unexpanded loss has a strictly positive limit, giving [nonintegrability](../UV/MagneticRatePlaneFixed.lean#L17) against $dt/t$. The identity on the infinite normal space is outside the trace-class hypothesis. The full trace needs its own estimate.

For the unweighted trace one heat interval in every ordered product has length at least $t/(n+1)$. The [absolute trace estimate](../UV/MagneticRateTrace.lean) costs at most $T_{t/(n+1)}(0)\lVert W\rVert^n$. Since $\lVert W\rVert\le M-\kappa_-<M$, the linear factor $n+1$ fits within a geometric bound with ratio strictly below $M$. This justifies exchanging the [normal and insertion sums](../UV/MagneticRateSum.lean) in every countable orthonormal basis. The [short-time limit and higher-order integrals](../UV/MagneticRateTail.lean) follow for the actual variable-rate evolution. The proof of the named result uses no identification of a conditional bridge law.

For a rough angular curvature profile, the full sum of absolute cyclic Green terms satisfies the stated bound with constant `(2/3)√(1+π²/12)` per vertex. The critical angular cancellation is the zero Fourier coefficient between two consecutive neutral intervals. The radial substitution derives the exact weighted measure. The independent-duration form follows when the positive heat kernels have the displayed Green integrals. The [canonical spectral family](../UV/RoughCurvatureCorrected.lean) now supplies the actual independent-duration estimate and the divergence for the unmodulated curvature profile. [Angular Parseval bound](../UV/ContinueRoughCurvatureAngular.lean) · [Joint Green estimate](../UV/ContinueRoughCurvatureBound.lean) · [Independent-duration identity](../UV/ContinueRoughCurvatureDuration.lean)

For the periodic charged comparison, the nonzero windings remain summable in proper time with any finite degree in the time and winding factors. The literal magnetic density diverges at zero for every fixed holonomy because the normalized full heat trace retains a positive portion of the zero-winding term. The remaining source derivation includes the complete charged orbital, spin and contact coefficients at arbitrary positive external order. [Winding time estimate](../UV/ContinueChargedWindingTime.lean) · [Magnetic divergence](../UV/ContinueChargedWindingMagnetic.lean)

For the massive pair cut, the axial change of variables uses a unit axis and two orthogonal coordinates. The pushforward of the original spin-summed scalar measure gives the exact invariant-mass density on the entire open threshold ray, including the Fourier normalization and the common moving-frame energy denominator. The unsubtracted tail is finite at each fixed transfer. Before spectral integration, the absolute integral of each physical spin-tensor entry is uniformly bounded on compact spatial-transfer balls for all real external frequencies. Applying the two external field strengths to the two ordered terms gives a quadratic bound at zero directly in the original relative-momentum variables. The Lorentz transformation of each physical spin fiber is now checked with the covariant 2E normalization for the particle and the antiparticle. The quadratic Dyson coefficient is verified for the implemented pair-source insertions. Identification with the full smooth-background transfer remains open. [Spin-fiber covariance](../UV/PairCurvatureSpinLift.lean) · [Vacuum coefficient](../UV/PairCurvatureVacuum.lean) · [Endpoint probes and cutoffs](../UV/PairCurvatureDressing.lean) [Moving-frame measure](../UV/ContinuePairBoostMass.lean) · [Physical Dirac spin sum](../UV/ContinuePairBoostSpin.lean) · [Original two-source bound](../UV/ContinuePairBoostRawResponse.lean)

For overlapping routed regions, Lean proves absolute convergence of the original massive Euclidean momentum integral under the joint projected-prefix moments. The theorem retains the four coordinates, arbitrary real affine shifts, positive line exponents and the original routed faces. It uses the nonnegative real characteristic of the complete displacement law, represented by a bounded complex density over a finite positive measure. Exact Gamma factors, a shifted Fourier Gaussian bound and a polynomial dilation estimate give the full positive-time integral, including mixed small and large durations. Applying this result to a charged action requires deriving the positive majorant. Massless lines require separate infrared control. [Manuscript proposition](../paper/expanded/UV.tex#L42004) · [All duration orderings](../UV/ContinueSewnFlagSectors.lean) · [Original momentum integral](../UV/ContinueSewnFlagMomentum.lean)

At equal held positions, Lean integrates the literal normal heat kernels on the labelled multigraph and obtains the exact Gaussian normalization and complementary forest polynomial. A forest selection becomes a spanning tree when the held vertices are identified. The squared minors give coefficient one, and every self-loop stays in the complementary products. A two-sided comparison with the product duration density yields the strict inequality for every nonempty set `S`, with exponent loss `(n⊥/2)(|S| − rank C_{I,S})`. Equality on any such set diverges. The two-serial-segment example gives the exact power of `t₁ + t₂`, and its common corner adds the condition `η₁ + η₂ > n⊥/2`. For each fixed derivative order, uniform bounds on the relative duration derivatives give the same majorant for the ordinary source derivatives of the integrated kernel. [Manuscript calculation](../paper/expanded/UV.tex#L42063) · [Forest formula](../UV/ContinuePinnedNormalForest.lean) · [Strict duration criterion](../UV/ContinuePinnedNormalNetwork.lean) · [Serial example](../UV/ContinuePinnedNormalSerial.lean) · [Source derivatives](../UV/ContinuePinnedNormalJets.lean)

For finitely many independent marginal loop coordinates sharing a positive displacement measure, Lean derives the Fourier–Schwinger pairing under the stated nonnegativity of the characteristic. Correlations of the displacements remain in the measure. The complex-density form uses a measurable density of modulus at most one over a finite positive dominating measure, a real nonnegative characteristic and a finite joint envelope. Each kernel equals the normalized order-zero Bessel function off coincidence and has infinite positive integral at coincidence. Lean bounds the difference from the logarithm uniformly when `0 < μ|d| ≤ 2`. The linear depth readout along unit vectors has finite bare energy for every finite list of lines. Both exact coincidence and the smooth depth profile `exp(−1/r²)` give divergent bare energy. The latter has no atoms in its two-history displacement law and fails because its logarithmic moment is infinite. [Exact positive and complex pairings](../UV/ContinueSewnFlagLogPairing.lean) · [Logarithmic remainder](../UV/ContinueSewnFlagLogBounds.lean) · [Linear depth profile](../UV/ContinueSewnFlagLogMoments.lean) · [Smooth divergent preparation](../UV/ContinueSewnFlagFlatDepth.lean)

For the positive word records, the free-group identity coefficient defines a cyclic positive trace. The finite current has inclusive weight equal to the sum of squared amplitudes for every momentum. More generally, in a positive Hilbert channel with a bounded density over a finite variation measure, the average of the squared amplitude on `[R,2R]^4` tends to the sum of squared vector atomic masses. A nonzero atom forces infinite bare energy if the positive sewing weight is bounded below by `c‖k‖^(−p)` there for all sufficiently large `R`, with `p ≤ 4`. Applying the criterion to a completed action requires deriving that channel, measure and lower bound. [Manuscript word identity](../paper/expanded/UV.tex#L42214) · [Manuscript atomic criterion](../paper/expanded/UV.tex#L42233) · [Free-group trace](../UV/ContinueSewnWordTrace.lean) · [Atomic cube limit](../UV/ContinueSewnFlagDisplacementAtoms.lean) · [Divergence](../UV/ContinueSewnFlagAtomObstruction.lean)

The one-scale Gaussian comparison has a normalized displacement law and a unit `L²` pointer for each displacement. Lean identifies the Bochner superposition with the coordinate reading integral and obtains the inclusive squared norm `(2/3)² exp(−2ℓ²‖k‖²/3)`. For the specified independent copies, the normalized inclusive weight is the exact Gaussian of the sum of squared affine momenta at the marks. Injective routing gives absolute integrability against every fixed polynomial growth bound. A physical action would have to supply the common width and independence of the preparation. [Manuscript formula](../paper/expanded/UV.tex#L42276) · [Hilbert-space calculation](../UV/ContinueSewnFlagResolutionHilbert.lean) · [Independent routed product](../UV/ContinueSewnFlagResolutionRouting.lean)

For the finite momentum-mixing test, Lean proves the conditional quadratic correction and its dependence on the orthogonal projection onto the span of the centered quadratics in real `L²`. In the concrete independent Gaussian preparations with the shared coordinate `b = a + σz`, the open mean port is `(d−1)(1+σ²) I`, direct sewing gives `d(d−1)(1+σ²)`, and the closed bare expectation is `σ²d(d−1)`. The centered correction is exactly `−d(d−1)`. At zero mixing the common background variation vanishes pointwise and an open unit-coordinate probe has positive second derivative for `d ≥ 2`. The weak Gaussian integration-by-parts form and convergence as the projections exhaust the continuum remain open. [Manuscript calculation](../paper/expanded/UV.tex#L42354) · [Conditional projection and exact Gaussian example](../UV/ContinueMarkedPhotonMomentumMixing.lean)

For the analytic chart criterion on marginal faces, Lean derives a positive-power sublevel estimate from nonidentity of one actual projected displacement component on each connected chart. The proof finds a unit direction at stationary zeros, estimates slices, and uses compactness. An original paired density in Lᵖ with p>1 retains a positive exponent after Hölder's inequality. All finite joint logarithmic moments follow even for correlated faces. With the stated mass, residual power and characteristic bounds, the chart result feeds directly into absolute integrability of the routed graph. [Manuscript criterion](../paper/expanded/UV.tex#L42114) · [Sublevel bound](../UV/ContinueSewnAnalyticMoments.lean) · [Graph theorem](../UV/ContinueSewnAnalyticRouting.lean)

For the prepared two-band comparison with fixed a,σ>0 and 2|g|<m, Lean checks absolute convergence of each constructed ordered vacuum or two-point graph over its charged paths and photon chord momenta, including the sum over all independent hop counts. Both parts of the graph estimate are explicit. Signed time intervals and Gaussian hops close on the same path, and its conserved current is sewn with the transverse Maxwell projector or instantaneous Coulomb covariance. Two external unit polarizations give a bound C(ω²+‖p‖²) after integration. At zero hopping the normal-ordered filled vacuum has unit amplitude for each bounded real scalar readout. On the finite symmetric slab, the two onsite-inverse/hopping operators have square-summable columns, and their product has a convergent nuclear expansion. Independent finite sections of either slot converge to the same ordinary Fredholm determinant for arbitrary real hopping. For |g|<m it equals the exponential of the convergent series of actual closed position cycles. The per-volume proof starts directly with the continuum based logarithm. Identification with finite-slab determinants for arbitrary periodic probes remains a separate question. [Manuscript proposition](../paper/expanded/UV.tex#L42542) · [Onsite vacuum](../UV/ContinueOrderedCurrentVacuum.lean) · [Closed graph and two-point bounds](../UV/ContinueOrderedEnvelopeSum.lean) · [Slab operators](../UV/ContinueTwoBandFourierNuclear.lean) · [Slab determinant](../UV/ContinueTwoBandSlabRelativeDeterminant.lean)

At a shared depth r with a=r and σ²=κr, Lean bounds the actual switched log determinant on the rectangular slab by C r^(-3/2). For continuous real periodic backgrounds the reversed Wilson polygon conjugates each signed cycle, and the absolutely convergent logarithm is real. Under a joint probability law on such backgrounds and depths with finite expectation of exp(c/r³), the averaged determinant is strictly positive and finite, including all fixed inverse-depth polynomial weights. The instantaneous Gaussian scalar field in the proposed Maxwell–Coulomb law requires a separate realization. [Switched determinant](../UV/ContinueTwoBandSwitchedDeterminant.lean) · [Uniform bound](../UV/ContinueTwoBandSwitchedDepth.lean) · [Joint depth and field average](../UV/ContinueTwoBandSwitchedMeasurable.lean)

For the two-band density loop, the actual two-slot massive inverse has the exact operator norm `1/√(ξ²+m²+v²)`. Comparing factors at the same four-momentum gives absolute convergence of every finite relative temporal trace with a bound independent of its external shifts. Lean derives the literal bubble and the single-contact trace. Every finite directional derivative of the Gaussian hop admits an integrable Gaussian majorant, with all polarizations of unit norm. Averaging over the original straight-link parameter cube preserves uniform `L¹` and supremum bounds under arbitrary shifts. The resulting multiplier products give integrable single-contact and mixed words. With nonzero charge and hopping, sewing the same bubble along an independent instantaneous Coulomb frequency has the source's nonzero compact-uniform scaled limit and its absolute integral diverges. The finite relative Schur identity is checked directly. The translation-invariant coefficients now follow by taking the normalized trace density of the relative log determinant at each fixed order. Convergence of the determinant itself in an infinite volume with external fields is a separate question. [Manuscript comparison](../paper/expanded/UV.tex#L42705) · [Shift-uniform relative words](../UV/ContinueTwoBandRelativeWord.lean) · [Gaussian contact multipliers](../UV/ContinueTwoBandGaussianMarks.lean) · [Exact Coulomb obstruction](../UV/ContinueTwoBandCoulombTail.lean) · [Finite Schur identity](../UV/ContinueTwoBandRelativeSchur.lean)

The normalized real-space Gaussian and every straight-link variation give the claimed Fourier multiplier with unit spatial polarizations. On a fixed rectangular spatial torus the finite occupied-orbital Gram determinants converge to a strictly positive onsite overlap. At each fixed transfer the onsite trace has zero frequency integral, although its full four-dimensional absolute integral diverges. Only the occupied-to-empty transition survives the frequency integral of the relative bubble. The trace of the two true spectral projectors equals one quarter of the squared difference of the normalized Bloch vectors. Using this weight in the positive Coulomb representation gives an absolutely convergent integral over all eight original momentum coordinates for every real hopping at fixed positive mass and widths. Its value is strictly positive exactly when the hopping and charge are both nonzero. [Fourier-transformed Wilson marks](../UV/ContinueTwoBandFourierLink.lean) · [Vacuum overlap](../UV/ContinueTwoBandFourierVacuum.lean) · [Exact frequency integral](../UV/ContinueTwoBandSpectralIntegral.lean) · [Positive Coulomb coefficient](../UV/ContinueTwoBandCoulombSpectralEnergy.lean)

The signed finite-slab trace now unfolds into its periodic Wilson polygons. Translating a multiply marked polygon gives the plane wave of its total incident four-momentum. Integrating the relative positions against a Schwartz packet gives exactly the unique tree flow with angular normalization `(2π)^(-4n)`. For arbitrary Hermitian odd Schwartz hopping, the independently constructed rooted Fourier graphs have a joint absolute integral over charged momenta, photon momenta and interpolation parameters. For the fixed-width onsite preparation, the [localized determinant derivatives](../UV/CTRootedGraph.lean) and [open inverse derivatives](../UV/CTOpenInverse.lean) stabilize on finite Fourier sections. The [signed primitive](../UV/CTTorusSewLinks.lean) and [sewing formula](../UV/CTTorusSewPhysical.lean) retain the endpoint phases of the gauged torus model. The continuum result concerns closed matter components without an internal photon bridge. [Marked loop translations](../UV/ContinueOrderedCurrentTranslation.lean) · [Relative-position integral](../UV/ContinueOrderedCurrentVertexConservation.lean) · [Rooted continuum graph](../UV/ContinueOrderedCurrentRootGraph.lean) · [Graded torus graph](../UV/ContinueTwoBandGradedGraph.lean)

At fixed positive hopping width and `2|g| < m`, the mixed derivative of the neutral based logarithm equals its absolutely summable series of charged Fourier integrals. Multiple marks can occupy one signed carrier interval, including at zero frequency. The affine offset contributes the phase of the total incident carrier frequency. Frequency balance cancels this phase. The sum over explicitly lifted marked periodic windings converges to the derivative when time and spatial volume grow at independent rates. The graphwise joint estimate now includes the complete placements and neutral logarithm weights. Identifying every finite-slab periodic determinant coefficient with this volume limit is a separate problem. [Charged Fourier series](../UV/ContinueOrderedCurrentLogFourier.lean) · [Marked winding limit](../UV/ContinueOrderedCurrentLiftedDensity.lean) · [Unit carrier and readouts](../UV/ContinueOrderedCurrentLockedMarks.lean)

Two uniform samples on one Wilson visit interval give the exact triangular distance law. The full visit covariance on unit readouts contains the multiplier `2(Lz−1+exp(−Lz))/(Lz)²`, with value one at zero argument. It is bounded above and below by positive constants times `1/(1+Lz)`. For the diffusion marked at displacement `d>0` halfway through its return, the product of the two heat densities and length weight gives `exp(−L−d²/L)/(2πL)`. Its mass and every inverse moment are finite. [Double sample and covariance](../UV/ContinueWilsonVisitInterval.lean) · [Uniform reciprocal bounds](../UV/ContinueWilsonVisitBounds.lean) · [Return and moments](../UV/ContinueWilsonMarkedReturnLaw.lean)

For the Wilson comparison on a four-torus of period `2π`, the four unit-axis transverse projections give a concrete sharp test. Their complete photon budget grows like `L^(−1/2)` at small positive depth and diverges at zero depth. With `n ≥ 1` photons sharing one depth, its nth power integrates exactly when the depth law gives zero mass to 0 and has finite `L^(−n/2)` moment on `(0,1]`. Restricting the sewn momenta to a single transverse lattice slice proves necessity for the explicitly reduced connected one-visit current response. This uses one finite nonzero charged length measure on `[1,2]` for all the marks. For a general diagonal covariance, the one-visit contraction has the same finiteness test as the four-axis budget since its integrated length factor satisfies `m² J(m) → 2∫w`. The first charged trace supplies this length law explicitly. The four-torus heat trace at displacement ±h on the unit axis gives a positive bounded inverse kernel K(h) on [1,2]. The two oriented spin traces each equal −2w. Their sum gives the real first coefficient in the manuscript with uniform proper-time cutoff error. The same sharp test holds for boundary probe pairs after their single harmonic transfers. For arbitrary mixed photon directions the absolute sum is bounded by (8B(D))ⁿ. [Four-axis budget](../UV/ContinueWilsonVisitTorus.lean) · [Sharp depth criterion and marked return](../UV/ContinueWilsonVisitBudgetLaw.lean) · [Single-visit response](../UV/ContinueWilsonVisitResponse.lean) · [General length test](../UV/ContinueWilsonVisitLengthTest.lean) · [Charged first trace](../UV/ContinueWilsonVisitTraceLimit.lean) · [Boundary probes](../UV/ContinueWilsonVisitBoundaryTransfer.lean) · [Mixed photon sewing](../UV/ContinueWilsonVisitMixedSewing.lean)

The Wilson charged sums now include loops of arbitrary finite length. Two visits suffice for a uniform four-dimensional bound at every momentum transfer. A single visit leaves an axial factor bounded by `106/(1+|m|)` after the perpendicular sum. Loops in the same direction use one Fourier transform of the common length density at the signed sum of their axial frequencies. Expanding a finite product of segment marks gives that transform with its actual powers of the length, including at zero frequency. [Charged loops](../UV/ContinueWilsonChargedLoops.lean) · [Common axial sum](../UV/ContinueWilsonChargedShared.lean) · [Marked length integral](../UV/ContinueWilsonMarkCharacters.lean)

For each constructed routing with `n` internal photons, the absolute sum over *all* charged and photon loop momenta is at most `C(8B(D))ⁿ`. The constant is uniform in the covariance and in the momentum transfers. This result includes open charged propagators, closed charged loops, mixed photon polarizations and momentum constraints. It integrates against the marked-return measure at every finite order. The positive single-contact response detects the sharp depth condition. Each fixed-order coefficient of the bare Wilson determinant now has an explicit graph expansion, including the one-visit vacuum term, spin matrices and open paths. [Source and momentum identity](../UV/WilsonFiniteSourceProjection.lean) · [Sharp photon and depth criteria](../UV/WilsonFiniteSourceCriteria.lean) The compact vacuum result above covers the cutoff limit for measurable paired phases. [Routed sums](../UV/ContinueWilsonCharacterRouting.lean) · [Shared-depth implication](../UV/ContinueWilsonGraphDepth.lean) · [Exact budget and necessity](../UV/ContinueWilsonGraphCriterion.lean)

Lifting a Fourier wave to the selected affine plane adds the phase from its GT frequency times the offset `b_s`. That phase cancels at frequency balance. The finite-height Lorentzian denominator retains the two conjugate pole characters with the sector/evolution sign. The signed hop length plays its own role in the Euclidean translation. [Locked modes and pole unit](../UV/ContinueWilsonSectorModes.lean)

On the same normalized torus, the charged Green kernel has Fourier coefficient `[(m+4w)(1+|k|²)²]⁻¹` in every mode of a complete Hilbert basis. For any scalar square-integrable multiplier `f` and any translation `a`, the Hilbert–Schmidt norm squared of `P⁻¹ M_f U_a` equals `‖K_P‖₂² ‖f‖₂²`. At physical visit coefficient `g=1`, the two signed free shifts give the exact sine and cosine spinor symbol, its positive mass gap and its Clifford inverse. The pointwise inverse and its deviation from the reference propagator have uniform bounds of orders `pₖ⁻¹` and `pₖ⁻²`, respectively. The [length Fourier estimates](../UV/WilsonWienerAllModes.lean) feed into the finite-order normalized graph expansion above. [Reference kernel and exact norm](../UV/ContinueWilsonReferenceKernel.lean) · [Free spinor symbol](../UV/ContinueWilsonFreeSymbol.lean) · [Pointwise estimates](../UV/ContinueWilsonFreeDecay.lean)

At `g=1` and zero photon coupling the free Wilson weight itself is a positive determinant limit. The exact four-spin determinant is positive at every Fourier mode. Removing its linear trace from the mode logarithm gives a remainder bounded uniformly on the allowed lengths by `C(1+|k|²)⁻⁴`. The complete product keeps the separately computed displaced first trace. It is bounded above and bounded away from zero and has a finite, strictly positive integral under any probability preparation on the allowed length box. At nonzero photon field the [trace-restored cutoff limit](../UV/WilsonSmoothInduced.lean) accounts for the mixing of Fourier modes. [Mode determinant](../UV/ContinueWilsonFreeDeterminant.lean) · [Uniform remainder](../UV/ContinueWilsonFreeVacuum.lean) · [Product limit and normalization](../UV/ContinueWilsonFreeNormalization.lean)

### Flat-endpoint radiation and thermal spectral weight

On the transverse slice specified in the manuscript, Lean derives the exclusive on-shell four-spinor tree row with all photon orderings from the flat endpoint operators. The calculation uses real unit directions and transverse polarizations. At positive mass and depth, inclusion of the stated infrared tests makes its squared cut absolutely integrable through 124 photons for the uniform 248-ball. A smooth normalized preparation on the same ball gives absolute integrability at every fixed finite photon count. The vectorial pole height can be removed under these integrals for either sector-plane character. The estimate leaves the uniform preparation at 125 photons open. [Manuscript formula](../paper/current/UV.tex#L40923) · [Endpoint derivation](../UV/OpenRadiativeFlatAction.lean) · [Uniform preparation](../UV/OpenRadiativeUniform.lean) · [Smooth preparation](../UV/OpenRadiativeMany.lean)

For the free heat-smeared pair current, Lean derives the continuum density at zero spatial transfer, including the spin factor of two and the three-dimensional Fourier normalization. It also constructs the signed matter operators on the full occupation Hilbert space, proves their canonical anticommutation relations, and sums the spatially phased heat smearings in operator norm. The photon creation and annihilation coefficients give the exact canonical commutator and oscillator energy on the dense finite-occupation domain. [Manuscript proposition](../paper/current/UV.tex#L18541) · [Free current density](../UV/ThermalPairContinuum.lean) · [Matter field construction](../UV/ThermalPairSmearedCAR.lean) · [Standing-mode domain](../UV/ThermalPairStandingCore.lean)

The normalized cubic standing waves come from unit transverse vector potentials. Their spatial curls and decaying harmonic extensions give the exact magnetic factors for the normalized modes. At fixed positive depth in the cubic box, the sum of all magnetic modes defines a symmetric perturbation bounded by the photon half-energy. A large positive shift gives a compact resolvent and a self-adjoint Hamiltonian on the full free kinetic domain. Finite occupation cuts converge in its graph. Its complete complex eigenbasis has a finite Gibbs trace at every positive inverse temperature. A displaced standing oscillator gives a concrete test of the domain distinction. Its normalized position operator raises the highest occupied level, so its finite-occupation domain contains no nonzero eigenvector at nonzero coupling. [Curl and harmonic extension](../UV/ThermalPairStandingCurl.lean) · [Hamiltonian realization](../UV/ThermalPairCubeRealization.lean) · [Finite-domain test](../UV/ThermalStandingDomainObstruction.lean)

The weak spectral argument evaluates position, momentum and current once on each actual eigenstate. The canonical position and momentum contact on the full photon form domain, together with the weak oscillator equations and the energy bound, gives photon mass one, mean squared carrier frequency k², and the stated low-energy fraction. In the realized cubic model the two weak oscillator identities and contact apply to every normalized standing mode. They give the connected Dyson formula at every nonzero signed Matsubara index using this same spectrum and partition function. At nonzero coupling the actual current supplies an upward transition, and the photon measure has positive weight on both sides of the free shell. [Weak canonical contact](../UV/ThermalPairWeakCanonical.lean) · [Weak spectral sum rules](../UV/ThermalPairWeakSpectrum.lean) · [Cubic Gibbs spectrum](../UV/ThermalPairCubeSpectrum.lean) · [Nonzero current witness](../UV/ThermalPairCurrentWitness.lean)

On the full free occupation space, finite words of fermionic modes separated by ordered heat intervals have the normalized Gibbs Wick expansion with its signed contractions. At each signed half-integer Matsubara frequency the two endpoint heat factors give the exact charged propagator used in the graph estimate. The Gaussian photon law gives the magnetic pairings, and the conserved routing chart yields joint absolute convergence of each represented finite graph at fixed mass, depth, temperature and box size. Using one factor `1/(βL³)` per independent loop gives a bound uniform for `L≥L₀>0` and `β≥β₀>0`, with mass and both smearings fixed and positive. The corresponding zero-temperature bare contractions have an absolute integral over all independent real frequencies and spatial momenta. At fixed nonzero spatial wave number `k`, the exact normalized Matsubara chord sum is `k exp(−2rk) coth(βk/2)/2`. Its low-temperature limit equals the corresponding real-frequency integral. The two external transverse curls give a quadratic soft bound. [Fermionic Wick traces](../UV/ThermalPairCARTraceOrdered.lean) · [Charged Fourier line](../UV/ThermalPairCARTraceFourier.lean) · [Magnetic graphs](../UV/ThermalPairGraphWick.lean) · [Uniform torus bound](../UV/ThermalPairGraphUniform.lean) · [Zero-temperature integral](../UV/ThermalPairGraphContinuum.lean) · [Magnetic frequency sum](../UV/ThermalPairGraphMatsubara.lean) · [Soft bound](../UV/ThermalPairGraphMagnetic.lean)

On the complete Gibbs space, the thermal trace has an exact finite-order Duhamel expansion. The canonical free occupation basis and heat agree with those used in the CAR trace. Each positive-time insertion is the same projected interaction applied after free heat, including on vectors with infinitely many occupied-state components. At order `N`, the remainder contains `N` insertions and a single interacting heat block. Reserving part of the longest heat interval and using a free-energy comparison gives a bound `M_N|g|^N` uniformly on any fixed bounded real coupling interval. The time-gap Jacobian is one. At every interior gap point the full diagonal is the absolute sum over independent magnetic mode choices at the insertions, with each summand built from the physical mode acting after free heat. The integral of the absolute value of each mode trace is summable over all assignments. This lets the full time integral pass through the mode expansion at each finite order. The complete single-mode normal-ordered Bose trace has the exact balanced Wick factor at every order. [Cubic Gibbs expansion](../UV/ThermalPairCubeGibbsExpansion.lean) · [Physical free insertion](../UV/ThermalDuhamelFreeBasis.lean) · [Trace and simplex exchange](../UV/ThermalDuhamelIntegralTrace.lean) · [Mode trace](../UV/ThermalPairModeTrace.lean) · [Integrated mode expansion](../UV/ThermalPairModeTime.lean) · [Single-mode moments](../UV/ThermalPairPhotonLadderMoments.lean) · [Time coordinates](../UV/ThermalDuhamelTimes.lean)

On the same full occupation basis, the physical photon creation and annihilation rows preserve the finite-occupation core and obey the canonical commutators. Every finite ordered multimode Gibbs diagonal is absolutely summable. Exact Bose cyclicity gives its Wick contractions with their Euclidean time factors. The two-point trace for the unit real standing magnetic readout is diagonal in the mode label. Its signed integer Matsubara transform is the magnetic graph line $k^2 e^{-2rk}/(\nu^2+k^2)$. For the realized standing-mode interaction, each independent mode assignment factors into the charged-current trace and this photon Wick value with the free photon partition. The equality holds in the integrated coefficient with absolutely summable mode contributions. [Photon Wick reduction](../UV/ThermalPairPhotonOrdered.lean) · [Magnetic Fourier line](../UV/ThermalPairPhotonFourier.lean) · [Standing-mode factorization](../UV/ThermalPairPhysicalModeWick.lean) · [Integrated coefficients](../UV/ThermalPairPhysicalModeIntegral.lean)

At arbitrary charged momenta the spatial vertex projection gives exactly the two allowed signed transfers and preserves both endpoint heat factors. The two real quadratures enforce opposite windings at a bilinear photon contraction. Their two unit polarization frames give the same transverse projector. The full projected current is the corresponding operator-norm sum of sharp charged pairs and their adjoints. Each spin-pair momentum sum is absolutely convergent. The charged factor equals the ordered CAR trace on the joint Gibbs space, with the same photon partition. Both charged fields at a vertex have the same creation direction, so their internal contraction vanishes. At every fixed mode assignment and time the actual charged trace reduces to an absolutely convergent sum of CAR Wick values. The integrated coefficient is the sum of the simplex integrals of the products of the two Wick factors, taking the charged sum at fixed modes and times. [Vertex projection and momentum conservation](../UV/ThermalPairInteractionPairProjection.lean) · [Projected current series](../UV/ThermalPairProjectedCurrentSeries.lean) · [Charged Gibbs trace](../UV/ThermalPairCurrentTrace.lean) · [Integrated charged and photon Wick values](../UV/ThermalPairSharpCurrentWick.lean)

Equal-time collisions have Lebesgue measure zero. The integral of any integrable symmetric time-cube function is `n!` times its gap-simplex integral. At a pair vertex the two signed half-integer charged frequencies have an integer sum. For any fixed Fourier assignment, the full time cube projects onto the exact integer conservation condition at each vertex. A single charged line at fixed spatial winding has a divergent sum of absolute Matsubara coefficients. For both directions of a physical sharp pair, the two-line Fourier sum is absolutely convergent, with a reversed external transfer under reflection. At fixed volume the two-point trace of the full Hermitian current in a unit real standing mode is an absolute sum of squared matrix elements over matching spins and momenta. Its time integral at every signed Matsubara frequency, including zero, has the exact thermal occupation factor times $2D/(\nu^2+D^2)$, where $D=E_p+E_q$. The integral uses Lebesgue carrier time. [Ordered time and frequency conservation](../UV/ThermalPairTimeRouting.lean) · [Divergent individual line](../UV/ThermalPairChargedFourierTail.lean) · [Both thermal orders](../UV/ThermalPairCARPairOrders.lean) · [Standing current susceptibility](../UV/ThermalPairStandingResponse.lean)

For a rooted charged cycle of any length at least two, Parseval first pairs two square-integrable lines on the thermal circle. The resulting Fourier coefficients are absolutely summable, so each subsequent integrable line can be sewn by an ordinary integral. For the physical half-integer-twisted CAR lines this gives the exact spatial and temporal sum of the corresponding signed routed cycle. The theorem includes every independent offset, the reversal $n\mapsto -n-1$, the spatial heat factors and one $1/\beta$ per line from normalized Haar measure. The exact sum also holds for every prescribed routed graph with labelled charged cycles and magnetic photon chords. [Thermal circle convolution](../UV/ThermalPairCircleCycle.lean) · [Charged trace on the circle](../UV/ThermalPairCARPairFourier.lean) · [Routed cycle equality](../UV/ThermalPairRoutedCircle.lean) · [Routed graph integral](../UV/ThermalPairRoutedGraphTime.lean)

The free Gibbs expectation of the full standing current vanishes. For a unit transverse polarization, summing the physical spin labels gives the manuscript’s factor of two, and summing both signed transfers in a real standing wave gives a single reciprocal-lattice sum. At fixed positive cubic side, mass and smearing, any signed Matsubara sampling approaching a real frequency as the inverse temperature grows gives the printed vacuum susceptibility, including at zero frequency. The limit is strictly positive. [Manuscript formula](../paper/current/UV.tex#L18614) · [Spin and winding reduction](../UV/ThermalPairStandingMomentum.lean) · [Connected response and zero-temperature limit](../UV/ThermalPairStandingVacuum.lean)

The spatial volume and inverse temperature can grow simultaneously at arbitrary relative rates for this free current. The signed Matsubara frequency and the allowed nonzero spatial momentum can approach any prescribed real frequency and spatial transfer. Step functions on the physical reciprocal cells have the exact cell volumes and a common integrable Gaussian bound. This identifies the finite Gibbs response with the positive continuum momentum integral in the limit. At zero spatial transfer this current response is exactly the Stieltjes transform of the printed density above squared carrier frequency $4m^2$. Approaching zero through nonzero modes preserves the distinction between the current and the spatially constant magnetic photon, whose curl vanishes. [Reciprocal cells](../UV/EuclideanLatticeGaussianLimit.lean) · [Joint free limits](../UV/ThermalPairStandingBulk.lean) · [Spectral density from the boxes](../UV/ThermalPairStandingDensity.lean)

For every finite even ordered CAR word the Gibbs trace equals the signed sum over labelled perfect matchings. Each edge uses the actual two-letter trace at its time difference. In a nonzero matching of the physical sharp currents, the two slots at every vertex have opposite edge ends, each charged mode is preserved on its edge, and following the contractions gives permutation cycles of positive even length. The real magnetic two-point function has a uniformly convergent Fourier series on the whole thermal circle. Its frequencies can be summed under the integral of any integrable time factor. The [proper sum](../UV/PairProperOrders.lean) selects the connected diagrams that survive deletion of every single internal photon edge. Its bound holds for arbitrary fixed symmetry factors. A general continuum limit of those coefficients is a separate question. [Charged Wick expansion](../UV/ThermalPairCARMatchings.lean) · [Cycles of physical pair vertices](../UV/ThermalPairChargedOrbits.lean) · [Magnetic Fourier inversion](../UV/ThermalPairPhotonCircle.lean)

A quantitative spectral test applies at every positive squared frequency. For a positive spectral measure with unit mass and mean squared carrier frequency $a$, a set of mass $w$ separated from $a$ by at least $d$ and bounded above by $U$ forces the covariance to exceed the free value by at least $d^2 w/((x+a)^2(x+U))$. Only the first moment is needed. [Manuscript bound](../paper/current/UV.tex#L17787) · [Resolvent inequality](../UV/ThermalPairTransitions.lean)

For one real transverse Gaussian coordinate of free variance $C_0$, two integrations by parts recover the connected response with the actual first and second weight derivatives and the common partition. On the minimizing surface the inverse-cubic radial suppression absorbs the inverse-square growth of the marked determinant majorant, including every inverse-depth power. The two extracted harmonic factors give an explicit bound at each integer ultraviolet power. For a magnetic mode, one changed nonzero Matsubara sample and a normalized error of order $o(x^{-3})$ already exclude every positive squared-frequency measure for that readout. The first spatial reciprocal direction and its orthogonal unit polarization give the stated squared curl factor. The [exact measured covariance](#spectral-rigidity-of-the-measured-transverse-photon) now has the required rapid tail by a direct independent-coordinate comparison. For the fixed-depth heat link the [nonzero carrier witness](#an-observable-change-in-the-magnetic-channel) now proves a change in the actual magnetic channel. [Gaussian response](../UV/RevisionPhotonGaussian.lean) · [Radial and frequency bounds](../UV/RevisionSpectrumRadialMarks.lean) · [Magnetic obstruction](../UV/RevisionMagneticReadoutTest.lean)

The common-depth thermal bound uses the complete free fermion and transverse-boson occupation sum. A lower form comparison in a complete interacting eigenbasis bounds the Gibbs trace without pairing the two spectra eigenvalue by eigenvalue. For a cusp density bounded near zero by a constant times `r⁴ exp(−A/r³)`, the strict margin `βDg² < A` makes the normalization and every finite inverse-depth moment finite, where `D/r³` bounds the coefficient of the interaction energy cost. On the same occupation space, summing the squared annihilation rows with their true nonzero Maxwell frequencies recovers the full photon energy of every state in its form domain. This gives the projected magnetic form estimate with the matter current and photon rows acting on one state. The measured photon weight uses this same normalized depth law. [Manuscript corollary](../paper/current/UV.tex#L18697) · [Free trace](../UV/ThermalFockTrace.lean) · [Box-uniform heat bound](../UV/ThermalPairUniformBox.lean) · [Current projections](../UV/ThermalPairModes.lean) · [Maxwell occupation form](../UV/ThermalPairMaxwellForm.lean) · [Trace comparison](../UV/ThermalPairForm.lean) · [Depth law](../UV/ThermalPairDepth.lean)

For the calibrated optical spinor, the first variation of the straight Wilson exponential gives the same radial spin matrix at both ports and has a nonzero transition between opposite Dirac bands. The common radial ground-state overlap and the two ends of the Wilson chord give finite, strictly positive projected weight on the full relative momentum lattice and in the continuum. For the explicit neutral radial eigenfunction the atom is at energy $2m$ for every nonzero external momentum, so it lies outside the forward cone for $|P|>2m$. For a chosen positive angular ground state of energy $λ_ℓ$ the projected atom is at $2m+λ_ℓ−λ_0$. The construction of the other radial ground eigenpairs and identification with the complete separated two-current coefficient are open. [Manuscript spectral test](../paper/current/UV.tex#L22916) · [Displacement-space Wilson variation](../UV/OpticalCurrentWilson.lean) · [Spin trace](../UV/OpticalCurrentCone.lean) · [Continuum estimate](../UV/OpticalCurrentAtom.lean) · [Neutral ground and calibrated width](../UV/OpticalCurrentCalibration.lean) · [Box and angular projection](../UV/OpticalCurrentBox.lean)


For the neutral-tip proposition, the form-resolvent proof differentiates the vacuum column in hopping. For a unit vacuum orthogonal to the endpoint pair, differentiation of their normalized amplitude gives the time integral of the unperturbed one-pair matrix element, with the Duhamel minus sign. The free pair eigenchannel at gap $2m$ yields the mass $(1-e^{-2mT})/(2m)$ times the hop overlap. The operator inputs include the actions of the free resolvent and the hopping form on the prepared vacuum. [Form resolvent](../UV/NeutralTipSlabVariation.lean) · [First hopping derivative](../UV/NeutralTipDuhamelColumn.lean)

A common equal-time Gaussian field on the three-dimensional reciprocal lattice gives $e^{-e^2 W_r(z)/2}$ for the lifted Wilson chord. With the separation fixed after creation, the subsequent Coulomb energy uses the evolving radius along the same path. Capping this potential at $N$ leaves its time integral unchanged for each positive continuous history once $N$ exceeds a path-dependent bound. On the smooth Dirichlet core, the error in the spatial Coulomb quadratic form is at most $4C^2/(9N)$ times the quartic radial kinetic energy, with $C=26/(Vd^3)$ for reciprocal spacings at least $d>0$. [Transverse Fourier readout](../UV/NeutralTipWilsonVacuum.lean) · [Weighted Hardy and Coulomb form estimates](../UV/NeutralTipCoulombForm.lean)

At the hop itself, Lean constructs both constant endpoint waves in a complete spatial basis. Applying the finite fermionic hopping sum to the onsite vacuum kills the annihilation term and gives a norm-convergent sum of particle–hole states. For a spatial cell of volume $V$, each constant wave contributes $V^{-1/2}$. Unfolding the sum over all lifts and integrating the origin contributes $V$. For any bounded measurable separation weight $G$ with $|G|\leq 1$, the photon expectation of the resulting pair overlap is exactly
$$
\int_{\mathbb R^3}G(z)\exp[-e^2 W_r(z)/2]\,G_{\kappa r}(z)\,\mathrm d^3z.
$$
This holds at every $r>0$ with a common free Maxwell field and spatial basis. Any full-rank period cell supplies the same spatial volume, Gaussian Wilson covariance, and complete neutral Gauss square. The reciprocal momenta pair with every period in $2\pi\mathbb Z$. With $G=1$ this overlap is strictly positive for every real charge. Combining the unit row mass with the pointwise bound gives the manuscript's squared Hilbert–Schmidt estimate $\|K_{r,A}\|_{\rm HS}^2\le C r^{-3/2}$ on $0<r\le1$, uniformly in the field. This also verifies the kernel estimate in the proof of the positive charged transfer proposition. Before averaging over the field, the periodized kernel satisfies $r^2|K_{\kappa r}(x,y)|\leq C\sqrt r$ for $0<r\leq1$. Hence $r^2\psi_0(r)K_{\kappa r}(x,y)$ belongs to the joint spatial, photon and radial $L^2$ space with radial measure $\mathrm dr$. [Reciprocal-lattice construction](../UV/NeutralTipReciprocalCell.lean) · [Gaussian and CAR readout on the same torus](../UV/NeutralTipWilsonHop.lean) · [Ground-prepared norm estimate](../UV/NeutralTipGroundHop.lean) · [Squared kernel norm and positivity](../UV/NeutralTipHopMass.lean)

On any full-rank spatial torus Lean compares the scalar chord series to two cubic series while preserving each Fourier phase by the dual linear map. The exact longitudinal subtraction leaves the physical transverse covariance and costs at most $C(1+|\log r|)$ at small depth. For the quartic ground marginal and the Gaussian heat step, moments zero through nine of $W/2$ are finite and the tenth is infinite. The full post-hop Coulomb increment preserves this threshold when the marked path law has the prescribed hop marginal and its radial marginal is the inverse-square tilt of a finite reference measure. Positivity and a truncated-moment argument give divergence of the remainder divided by $e^{20}$ after subtracting the coefficients through $e^{18}$. [Lattice moment estimates](../UV/NeutralTipLatticeMoments.lean) · [Marked Coulomb and Wilson threshold](../UV/NeutralTipLatticePath.lean)

At angular charge $j=0$, the smooth compact tests close to the graph of the Volterra operator $Uf(r)=r^2\int_r^1t^{-2}f(t)\,\mathrm dt$. Here $f=-r^2\psi'$ is the energy coordinate and $Uf=r^2\psi$ is the conjugated radial state. The operator $UU^*$ has kernel $G(r,s)=\min(r,s)^2(1/\max(r,s)-\max(r,s)^2)/3$ and solves the closed weak form equation. Its complexification yields the free positive-time heat operators, their semigroup identity and the stationary matrix elements on the actual normalized ground state after removing the ground-energy factor. [Friedrichs form closure](../UV/NeutralTipRadialForm.lean) · [Fixed-time ground-state evolution](../UV/NeutralTipComplexTransfer.lean)

Absolute value decreases the closed real radial form. For every cap of the physical Coulomb potential and a nonnegative energy shift, the radial resolvent exists, is unique and carries nonnegative forcing to a nonnegative wave. Positive shifted-resolvent exponentials converge to the exact free heat operators, which therefore preserve nonnegative real functions at each positive time. [Capped Coulomb resolvent](../UV/NeutralTipRadialResolvent.lean) · [Fixed-time positivity](../UV/NeutralTipPositiveHeat.lean)

The same Volterra operator bounds the position wave by a constant times $\sqrt r$ on the unit ball of form coordinates. For each full-rank torus and each lifted separation, the full Gauss potential has a positive bounded energy-coordinate form and a unique weak inverse. The error from capping at $N$ has operator norm at most $C_V/N$, uniformly in the separation. The capped heat operators converge in operator norm. If a bounded-potential Feynman–Kac identity holds for every cap on the same positive continuous radial paths, Lean derives the identity for the full Coulomb potential. [Full Coulomb form and cap removal](../UV/NeutralTipCellCoulombForm.lean)

At every positive time the neutral Friedrichs heat operator has a jointly continuous kernel on the open radial interval. Lean constructs it from the two half-time Green rows and proves its action on all radial $L^2$ inputs, pointwise nonnegativity, composition, and reproduction of the regular ground wave. Dividing by the initial wave and multiplying by the final wave and the ground-energy factor gives measurable Markov transitions with unit row mass. Their measure composition is exact, and they preserve the same normalized quartic radius law used in the marked charge estimate. [Heat kernel](../UV/NeutralTipHeatKernel.lean) · [Stationary transitions](../UV/NeutralTipGroundKernel.lean)

On a slab of duration $T>0$, Lean constructs a probability measure on continuous positive radial histories. The fourth moment of the displacement of a stationary pair at lag $h$ is at most $C_T h^2$. The quartic ground density gives $\Pr(R\leq\delta)\leq B\delta^5$. These estimates yield summable bounds over every edge and vertex of the dyadic grids. Their polygonal interpolants converge uniformly almost surely, and the limiting radius stays above a path-dependent positive minimum. The law reproduces the complete stationary Friedrichs chain on every dyadic mesh, including its endpoints, and has the prepared radial marginal at every deterministic time. [Fourth moment](../UV/NeutralTipHeatIncrement.lean) · [Dyadic probability estimates](../UV/NeutralTipDyadicBounds.lean) · [Continuous path law](../UV/NeutralTipContinuousPath.lean)

For positive mass $m$ and heat parameter $\kappa$ on any full-rank spatial torus, use this continuous path law. Sample the hopping time with the normalized slab weight and draw the lifted Gaussian displacement at the radius at that time. Write $X=W/2+G$, where $G$ is the full Coulomb energy integrated from the hop to the final time. For every real charge $e$, the normalized response $L(u)=\mathbb E[\exp(-u X)]$ satisfies $0<L(e^2)\leq1$. Stationarity and Jensen's inequality give a finite fourth moment for the integrated majorant $C\int_0^T(1+1/r_t)\,\mathrm dt$. The right derivatives of the response in $u=e^2$ through order four therefore equal the signed moments of $X$.

The tenth absolute moment of $X$ is infinite. The normalized tenth forward difference $\Delta_h^{10}L(0)/h^{10}$ tends to $+\infty$ as $h\downarrow0$, using only the eleven values $L(0),L(h),\ldots,L(10h)$. Consequently no polynomial of degree at most ten in $u$ can agree with $L$ at zero with error $o(u^{10})$. In signed electric charge, this rules out every two-sided Taylor expansion through degree twenty with finite coefficients. All moments of $X$ through order nine are finite **if and only if** $\mathbb E[G^9]<\infty$. Under this last condition Lean obtains the nine right derivatives and divergence to positive infinity of the electric remainder divided by $e^{20}$ after subtraction through $e^{18}$. [Continuous one-hop moments and electric derivatives](../UV/NeutralTipContinuousCharge.lean) · [Finite-difference proof](../UV/NeutralTipTenthDifference.lean)

Lean now proves all polynomial Coulomb moments on this law. A dyadic heat estimate and the continuous limit control even the full exponential tilt by $2/r^2$. The Coulomb moments admit polynomial growth bounds in slab duration. This proves the order-twenty threshold for the actual neutral path integral. For cubic spacing the unnormalized slab coefficient of $u^{10}\log(1/u)$ is $D(1-e^{-2mT})/(2m\,9!)$. [Grid bound](../UV/NeutralTipGridClock.lean) · [Continuous limit](../UV/ContinueSeamClockLimit.lean) · [Slab logarithm](../UV/ContinueSeamNeutralLog.lean) · [Duration bound](../UV/NeutralTipDurationBudget.lean)

The [radial product formula](../UV/NeutralFinishFK.lean) and [post-hop interval](../UV/NeutralFinishSlab.lean) identify the full Gauss transfer. The [Gaussian lift](../UV/NeutralFinishLift.lean) represents the projected Wilson column as a square-integrable vector. In the free block decomposition the [interaction](../UV/NeutralPairBlocks.lean) consists of the measured creation column, its adjoint and arbitrary remaining symmetric blocks. The [spectral calculation](../UV/NeutralPairResolution.lean) transports the zero-hop resolvent to the heat operator. The first derivative is independent of the unused blocks. This result uses the specified free sector representation and does not construct a general interacting moving-depth theory. [Continuous-law hopping derivative](../UV/NeutralTipContinuousCharge.lean) · [Full-lattice transfer criterion](../UV/NeutralTipLatticeSlab.lean) · [Manuscript proposition](../paper/current/UV.tex#L18985)

For the explicit regular neutral radial mode, Lean evaluates its positive limiting density at the tip and checks the change of variables from the heat law at lapse $\kappa r$ to the lifted displacement $\sqrt{r}Y$. In the resulting instantaneous integral, the signed electric response is $C^{19}$, and its nineteenth derivative has no derivative at zero. The first nonpolynomial term has coefficient $D/9!$ multiplying $e^{20}\log(1/e^2)$. Under the prescribed hop and path marginals, integration over the finite slab multiplies this coefficient by $(1-e^{-2mT})/(2m)$. The half-line calculation with the actual evolving Coulomb energy gives the factor $1/(2m)$ from stationary unit-window marginals and an independent exponentially distributed duration. The spectral form calculation establishes the short-time limit under the stated form identification. The [operator proof](../UV/TipFinishLog.lean) identifies the one-pair resolvent and the three limits using the actual radial Hamiltonian and the [sharp gap](../UV/TipWilsonCellGap.lean). [Normalized radial mode](../UV/NeutralTipGroundCharge.lean) · [Ordinary electric derivatives](../UV/NeutralTipChargeRegularity.lean) · [Finite-slab integration](../UV/NeutralTipTimeAverage.lean) · [Stationary integration](../UV/NeutralTipStationaryCharge.lean) · [Spectral derivative](../UV/NeutralTipInstantForm.lean)

In the number-conserving comparison the [joint preparation](../UV/ClosedFinishPreparation.lean) uses a single Maxwell field, a stationary radial path, uniform initial positions and the full Gauss integral. The [slot-exchange series](../UV/SelectionFinishDyson.lean) leaves odd hopping orders. For $0<\lvert g\rvert<M$, $T>0$ and $u=e^2\ge0$, the amplitude is bounded by $e^{-T(M+M_s)}\sinh(\lvert g\rvert T)$. With the neutral chord constant $D$, its [right Taylor expansion](../UV/ClosedFinishResummed.lean) satisfies

$$
F_{g,T}(u)-P_{9,g,T}(u)\sim
\frac{e^{-T(M+M_s)}D\,\lvert g\rvert T\cosh(\lvert g\rvert T)}{9!}\,u^{10}\log(1/u).
$$

This identifies the logarithm after summing the full hopping series for that comparison. The preceding closed two-hop result concerns the separate bare coefficient in a two-parameter expansion.

For a moving charged angular sector, joint Fourier closure on any finite number of cuts keeps the chronological shifts on one radial history and the exact $(2\pi)^L$ factor. The charged radial spectral heat kernel and its ground-state transform obey the pointwise composition identity. Its two-endpoint density belongs to $L^{5/2}$, which gives the slab bound for arbitrary $L^2$ radial endpoint vectors once the path representation and sixth graph moment hold. The [direct estimate with the neutral reference law](#arbitrary-endpoints-in-the-conserved-nonzero-sectors) proves the conserved-sector bound and controls the minimum without assuming those two intermediate steps. [Correlated angular closure](../UV/MovingAngularNovClosure.lean) · [Endpoint estimates](../UV/MovingAngularNovDensity.lean) · [Kernel composition](../UV/MovingAngularNovSemigroup.lean)

For the bulk sine profile, each pair of independently small endpoint depths gives a uniformly integrable contraction once its endpoint times and history are fixed. Lean integrates every unsplit endpoint time and bulk momentum against the infinite charged vacuum product on the same cubic torus and the inverse-square tilted neutral history. The inverse tilt of the neutral Friedrichs path law now supplies the finite reference probability measure. Tilting it back recovers the original path law exactly. This proves the unsplit vacuum bound in the subcritical range. The [normal-momentum theorem](#a-separate-normal-momentum-on-every-bulk-photon) below extends this to split traces, open probes and connected coefficients for the constitutive sources. [Reference law](../UV/NeutralTipPreparedTilt.lean) · [Prepared slab](../UV/NeutralTipBulkSlab.lean) [Bulk graph estimates](../UV/OpticalBulkGraph.lean) · [Unsplit slab](../UV/OpticalBulkNeutralTransfer.lean)

The manuscript's two-oscillator comparison has positive normal frequencies throughout the stable region, including a repeated root. Lean obtains the vacuum ordering cancellation, the positive one-quantum current transition, and the opposite integrated values of the two-probe sewing and the second contact. The graded frequency coefficients cancel pointwise. For the charged boundary, adjoining a fixed Newton parameter leaves the entire source function unchanged. Two explicit positive normalized boundary laws agree on the squared-frequency marginal at every probe value, on the zero-field law, and on the first response, yet give second responses of zero and one eighth along the same unit direction. The comparison identifies information required to determine a native contact. [Oscillator calculation](../paper/current/UV.tex#L41976) · [Partner and probe proofs](../UV/NativePartnerOscillator.lean) · [Native source datum](../paper/current/UV.tex#L42087) · [Boundary measure proofs](../UV/NativeBoundarySourceVariation.lean)

The same missing source dependence can decide whether a quadratic coefficient exists at all. A positive two-state comparison mixes boundary responses at source frequencies $2^n$ with masses $(3/4)4^{-n}$. The moving and constant laws are normalized, agree at zero field, have the same squared-frequency marginal at every field, and give zero first derivative along the same unit spatial probe. Keeping $N$ frequencies active gives an analytic response whose error is at most $4^{-(N+1)}$ at every real source value. Its second derivative at zero is exactly $3N/32$. For the full moving law, $(F(t)-F(0))/t^2$ tends to positive infinity from either side. More generally, for positive summable weights $w_n$ and increments $w_n(1-\cos(\lambda_n t))/8$, a finite quadratic Taylor coefficient exists exactly when $\sum_n w_n\lambda_n^2$ is finite, and then equals one sixteenth of this moment. These frequencies describe how the comparison law varies with the source. Applying a moment estimate to the native GCM current requires its actual connection-dependent boundary law. [Exact moment criterion](../UV/NativeBoundaryFrequencyMoment.lean) · [Normalized boundary laws](../UV/NativeBoundaryHighModes.lean) · [Cutoffs, unit probe and divergent response](../UV/NativeBoundaryQuadratic.lean)

The main work remaining is organized around the mathematical dependencies in the expanded source:

| Source region | Remaining formalization |
| --- | --- |
| [Path-enriched source and induced actions](../paper/expanded/UV.tex#L811) | Operator-valued history and boundary laws, action pushforwards, and identification of the resulting complete charged and photon vertices. |
| [History phases and curvature determinant](../paper/expanded/UV.tex#L3150) | Extensions beyond the represented Wilson chart and the relation of retained-score bounds to the resulting graph coefficients. |
| [Positive charged comparisons and coupled depths](../paper/expanded/UV.tex#L5143) | Normal Friedrichs generators, Green and heat estimates, operator ideal bounds, full Fredholm determinants, arbitrary hopping and source derivatives. |
| [Gauge identities and reconstruction](../paper/expanded/UV.tex#L14257) | Tie the expanded graph constructors to the same completed action. Check the enlarged source and spectral classifications, physical comparison limits and reconstruction under their stated premises. |
| [Physical sector and two-band constructions](../paper/expanded/UV.tex#L17058) | Complete Maxwell sewing, charge and pair thresholds, interacting transfer and continuum limits, with the actual contact terms and common measures. |
| [Unnumbered native-source analysis](../paper/expanded/UV.tex#L28138) | Extract and formalize individual estimates and counterexamples, including pole and cut tests, normalized vacuum constructions, and explicit benchmarks. |
| [Kernel examples and raw O-QED](../paper/expanded/UV.tex#L44443) | Recheck retained results whose definitions or conclusions changed, including the refined asymptotic terms and the elastic benchmark. |

To review either edition, run `python3 scripts/claims.py` from the root. To check the theorems and their axiom dependencies use the [build and audit commands](../README.md#build-and-audit). The inventory validator checks provenance, status, and theorem references. Mathematical correspondence is reviewed in the mapping notes rather than inferred from the presence of a Lean declaration.
