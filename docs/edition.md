# Reading the December 30 verification

[Named results and PDF pages](edition-index.md) · [Labeled equations](edition-equations.md) · [Unnumbered displays](edition-displays.md)

The [TeX source](../paper/UV-25815937.tex) corresponds to the supplied 372-page working revision of *Geo-Phase Suppression and Ultraviolet Finiteness in PE-CGG-HOUQFT*. The author's [December 30 release DOI](https://doi.org/10.5281/zenodo.25815937) is the preferred citation. The supplied PDF still identifies [24407735](https://doi.org/10.5281/zenodo.24407735) as its **source preprint** and `9aa80f8a420e` as its historical proof revision. The check identifies this particular upload independently of the citation.

## What the notation means in Lean

The [sector-plane data](../UV/ContinuationSectorPlane.lean) specify a sector, an affine offset and the chosen unit carrier on a fixed copy. In the manuscript the macro `\bin` renders as $\Diamond$ and `\bb` is an alias. In the following formulas $d$ denotes the fixed carrier data for $\Diamond=(s,b_s)$.

1. **Placement and locking.** `Plane.embedGTL` sends $(X_0,\mathbf x)$ to $((X_0+b_s)\hat G_d,\mathbf x)$. The transverse equation is $Q_d X_{\mathrm{GT},d}=0$. The offset is subtracted when recovering the centered coordinate. The GT slot carries the plane label. The three spatial components have no such subscript. A fixed-copy calculation makes no identification of different copies.
2. **The unit and the pole.** `Plane.poleUnit` is $\hat p_{0,d}=\hat G_d$, with a proof that its norm is one. [At finite height](../UV/ContinuationVectorialPole.lean), $\hat\epsilon_d=\varepsilon\hat p_{0,d}$ with $\varepsilon>0$. The boundary prescription is $D+i\eta\hat\epsilon_d$ with $\eta=\sigma_s\sigma_\epsilon$. The discrete branch and continuous height have distinct Lean types. The sign stays outside the displacement. The unit stays fixed under reversal of the real routing momentum. The two scalar characters have opposite sides. Passage to a boundary limit requires its own justification.
3. **Geo-momentum and clock energy.** For branch-normalized geo-momentum $\bar{\mathbf Y}_d$, the axial component is $Y_\parallel=\hat G_d\cdot\bar{\mathbf Y}_d$ and $Y_\gamma=\sigma_s Y_\parallel$. The [frequency and calibration proofs](../UV/EditionCarrier.lean) use $\nu=Y_\gamma/\hbar$ and $\mathbf c_{\mathrm{GT},d}=\sigma_s c_{\mathrm{GT}}\hat G_d$. With positive calibration constants,

   $$E=\mathbf c_{\mathrm{GT},d}\cdot\bar{\mathbf Y}_d=\hbar c_{\mathrm{GT}}\nu.$$

   A spectral measure in squared carrier frequency uses $(\Delta\nu)^2$. An actual measured energy gap requires the calibration above. The signed axial component need not be positive on the positive physical branch.
4. **Free shell.** In natural units $\omega(\mathbf k)=\sqrt{\lVert\mathbf k\rVert^2+m^2}$. The [shell proofs](../UV/EditionShell.lean) construct $p_{\mathcal G,d}=\sigma_s\omega\hat G_d$ and prove the transverse condition, the signed projection, the invariant shell equation and $\lVert p_{\mathcal G,d}\rVert=\omega$. They work at zero as well. Conversely, alignment, the shell equation and positive orientation give the same norm for a supplied vector. `Plane.natural_unit_shell_roots` identifies four historical scalar functions with this norm, including `FurtherOptical.energy` and `OpenRadiativeCut.E`. A local identifier such as `E` can also denote the ambient space. Hamiltonian, kinetic, vacuum and free energies retain their own meaning.

## How the inventories relate

The [comparison source](current-source.md) preserves both refuted formulations. In the revised source 192 named results have identical bodies, five have specific notation or convention changes, and two have [corrected hypotheses](corrections.md). The determinant proof uses finite arrows. The rough-curvature result needs measurable radial representatives. All 199 have mappings under their recorded hypotheses. Three assumptions and one definition are inputs.

Of the 758 labeled equations, 756 bodies match exactly. Equation (8.2) restores the GT slot label and the [Pauli derivative](../UV/EditionBounds.lean) uses the shell root $\omega_*$ in its denominator. Both qualified transfer formulas now include the checked premises. A changed-context flag identifies every equation whose containing text between headings changed, including changes outside the equation itself.

**Appendix E has a counting discrepancy.** Using the repository extraction rule, 1,106 of 1,165 unnumbered displays match the earlier 1,117 in order. Eleven are revised and 48 are inserted. The appendix's 1,115 / 50 split predates the last notation edits. The separate historical gain of 50 proof mappings concerns a different comparison. Among the [59 reviewed changes](../verification-25815937.json), 49 have proof mappings, nine are inputs and one is partial. The qualified angular bound moves from 138 to 160.

| Example | What the proof supplies |
| --- | --- |
| [2](../UV/EditionBounds.lean) | An integrable combined integrand gives an absolute tail bound tending to zero along an increasing measurable exhaustion with countably generated limit filter. |
| [22–25](../UV/EditionEstimates.lean) | The Schur fraction preserves the row budget. In the countable counterexample the determinant on the first $N$ blocks is positive but at most $e^{-N/4}$. |
| [93](../UV/EditionQuartic.lean) | The Gaussian quartic integral is positive and finite at nonnegative coupling. Its Taylor coefficients from the right give a series of radius zero. |
| [176](../UV/EditionField.lean) and [503](../UV/EditionTrace.lean) | Bounds pass from nuclear decompositions to the infimum trace cost used in the paper. |
| [709](../UV/EditionFront.lean) | Given the weak exterior equation, finite measure and almost-everywhere nonzero spatial mode, the boundary sine sum vanishes. Deriving this weak equation from spacelike commutativity and the Maxwell curls is still open. |
| [1135](../UV/EditionBounds.lean) | Strict separation of the deterministic error intervals establishes a smaller residual for this comparison. An empirical ranking requires actual inputs. |

A proof mapping connects a source occurrence to specific Lean declarations. Lean checks those declarations under their hypotheses. The correspondence to prose involves mathematical review. The inventories overlap. The two external entries invoke physical reconstruction (373) and scattering or crossing (1072). No count establishes those results or universal UV finiteness of every interaction.

## Thresholds and pinned currents

This pass adds two labeled equations and 21 unnumbered displays. Thirteen had partial proofs and ten lacked an individual review. The [review records](../verification-25815937-progress.json) identify the premises of each implication. The previous 39 proof mappings remain in place.

### Two equations with different physical implications

**The angular pole pair, [(11.233), p. 272](../paper/UV-25815937.tex#L38778-L38808).** The sign comes from the bilinear continuation in the joined trace. With $L_i=i\ell_i$ and $\ell_i$ real, the product is $L_i^2=-\ell_i^2$. The [Lean estimate](../UV/EditionJoined.lean) uses the preceding expansion $\ell_i=-b p_i/M+O(|\mathbf p|^3)$ uniformly in the spatial direction. The error in the square, including the cross term, is $O(|\mathbf p|^4)$. With $Z_*=2M/a$, $\langle p_i^2\rangle=S\beta^2/12$ and the two-body factor $\beta/(16\pi^2 S)$, the result is

$$\rho_{\rm ang}(S)=-\frac{b^2}{12\pi^2 a^2}\,\beta^3+O(\beta^5).$$

For $b\ne0$ the leading term is strictly negative. A positive inclusive sum cannot reproduce that sign near threshold. **Display 899 remains partial.** Deriving the uniform expansion and proving $b>0$ for the angular ground function are separate tasks. The proof of the implication does not assume the sign of the density.

**The pinned excursion, [(11.241), p. 279](../paper/UV-25815937.tex#L39737-L39766).** With $Q=\omega e_4$ on the fixed Euclidean sector plane and $X=\omega^2$, the [transverse Wiener integral](../UV/EditionExcPinned.lean) removes the constant mode to impose the pin. Under the independent-component bridge law, [Gaussian averaging](../UV/EditionExcChord.lean) gives display 925,

$$\mathbb E(|J_i|^2\mid T)=2T\left(1-\int_0^1 e^{-TXy(1-y)}\,dy\right).$$

[Integrating over the normalized duration law](../UV/EditionExcResponse.lean) gives $K_s(X)=4X/[s(X+s)]$ for $s=4/\theta>0$, including $X=0$. This determines the contact and its large-frequency limit from the same path law. For the later short-duration comparison, [998](../UV/EditionExcMaxwell.lean) bounds the mean square by $4TC_h$, [999](../UV/EditionExcPotential.lean) obtains the real Wilson deficit under orientation reversal, and [1000](../UV/EditionExcRank.lean) bounds the trace of the integrated rank-one operator even for infinite short-duration intensity with finite first moment. The exponential determinant bound remains open.

### Further calculations and their limits

* **Normal response.** [608](../UV/EditionNormalLoop.lean) reduces the two-insertion contraction to a Hilbert–Schmidt square using a nonnegative extended trace. A nonsummable family has infinite cost. [609](../UV/EditionNormalLimit.lean) proves the exact limit $|k|^4\lVert C(k)^{1/2}T C(k+q)^{1/2}\rVert_{\rm HS}^2\to\lVert T\rVert_{\rm HS}^2>0$ for a nonzero Hilbert–Schmidt insertion. The [resolvent argument](../UV/EditionNormalResolvent.lean) uses a dense domain and allows an unbounded normal Hamiltonian. The resulting $|k|^{-4}$ tail costs a logarithm in four dimensions for this source.
* **Two tests of suppression.** [662](../UV/EditionScalarBound.lean) uses bounded analyticity in the disk and the prescribed inequality on both lips to obtain $|f(0)|<1$. A scalar change alone would violate unit charge under these assumptions. [703](../UV/EditionResidue.lean) proves that the decreasing port overlap must satisfy $\int_{X_0}^\infty z(X)^2\,dX/X<\infty$ if the subtracted dispersion law has a positive band and the weighted ring cost is finite. This gives a necessary condition on a proposed port.
* **Static field.** [666](../UV/EditionStatic.lean) evaluates the spin-normalized local coefficient from the cited flat heat polynomial. For a spatial unit vector $a$ the result is $(a\cdot B)^2/2-\lVert B\rVert^2/6$. The isotropic second moment cancels it pointwise after averaging. This calculation does not derive the full heat expansion or display 665.
* **Threshold losses.** [721 and 781](../UV/EditionCutSpin.lean) use the [finite link contraction](../UV/EditionCutVertex.lean) and the shifted spin trace. For the specified integrated cuts the [light deficit](../UV/EditionCutShell.lean) in 722 has slope $-2L^2/[3(n+2)]$. The [heavy correction](../UV/EditionCutThreshold.lean) in 780 starts at order $\epsilon^{3/2}$. For every positive integer $p$, [724](../UV/EditionCutBeta.lean) gives the relative correction $-2p\,\mathrm B(p,3/2)(cU)^p+o((cU)^p)$, $c=L^2/(n+2)$. The separate identifications with physical discontinuities remain open. [791](../UV/EditionCutAbel.lean) now derives the zero Volterra equation used in [792](../UV/EditionMassAbel.lean) from equality of the square-root cut integrals, including endpoint atoms.
* **Momentum estimates.** [810 and 833](../UV/EditionHardMarks.lean) control the two radial mark derivatives for the 248-ball. [829](../UV/EditionHardBubble.lean) computes the angular bubble coefficient and its radial integral. For [830](../UV/EditionHardPair.lean) the light and heavy rational bubbles yield $-16\pi^2 F_E'(0)=8(1-\log2)/15+C_{\rm pol}/250$ under the rooted formula, strip bounds and chord translation identity. Equation (11.176) remains partial. [835](../UV/EditionHardPhoton.lean) combines the two incident factors into a bounded, integrable photon majorant, conditional on the open component bound (11.189). [853](../UV/EditionHardCurl.lean) controls one or two curl insertions with any fixed nonnegative integer power of the logarithmic weight.

## Ordered transport and angular response

The preceding review added two labeled equations and seventeen unnumbered displays. Eleven had partial proofs. Eight had no individual proof mapping. The [review records](../verification-25815937-progress.json) retain the prior status, the local hypotheses and the names of the Lean declarations. The equation and display tables link directly to the proofs. No input or external dependency has changed category.

### What survives closing a charged line?

For equation [(11.173), p. 237](../paper/UV-25815937.tex#L33991-L33996), let $z>0$ be the squared singular value and $\mu=\operatorname{tr}E$. This measure has mass $d$, the number of charged copies. Normalizing it to mass one without restoring the factor $d$ would give the wrong closed action. [Jacobi’s formula](../UV/EditionOrdered.lean) applies even at a singular matrix. The strict survival convention $E((v,\infty))$ gives the right-hand value at an exit atom. The proof uses the right derivative there. The [trace proof](../UV/EditionOrderedTrace.lean) integrates the scalar determinant equation, takes the terminal limit and pairs the ends by the adjoint. This gives

$$-\log\det V(z)=\frac12\int_0^\infty\frac{\operatorname{tr}\mathsf b(v)}{z+v}\,dv=\frac12\int\log(1+T/z)\,d\mu(T).$$

The generators can fail to commute. Closing the line removes their order from the determinant. On the open line, [display 796](../UV/EditionOrderedPole.lean) keeps $K_B^\dagger$ on the right of $J(H_B)$ and proves analyticity of the remainder at zero from the specified analytic, invertible factor $C$. **The upstream construction remains separate.** The closed calculation uses the continuous normalized transport and its terminal limit. Equation (11.172) still requires convergence of the averaged step products.

### Why does the angular response decay?

Equation [(11.240), p. 278](../paper/UV-25815937.tex#L39601-L39604) concerns $X=\omega^2$ on one fixed sector plane. The [two Wilson insertions](../UV/EditionAngularWilson.lean) produce the marks at opposite signs of the axial geo-momentum component. The [bridge argument](../UV/EditionAngularTrace.lean) turns the one-time equator condition into an almost-everywhere statement along paths. The same module obtains the integrable duration-square bound from the diagonal return estimates. [Dominated convergence](../UV/EditionAngularLimit.lean) gives $XF(X)\to0$ for bounded spin transport and the stated decaying circulation terms. A point curvature coupling growing with frequency lies outside these bounds. Deriving the short-time diagonal estimate from the diffusion remains open.

### Other results in this review

* [725](../UV/EditionMass.lean) gives a divergence test for positively weighted charged species. [788](../UV/EditionMassPauli.lean) derives the constant-field Pauli trace and the logarithmic radial integral. These are tests of particular interactions.
* [734](../UV/EditionParseAxis.lean) proves the strict Fourier sign by inversion and Parseval. [755](../UV/EditionParse.lean) identifies the translated Maxwell covariance for arbitrary translation probabilities. [886](../UV/EditionParsePhoton.lean) gives the integrable photon envelope between two closed polygons with a purely spatial preparation.
* [773](../UV/EditionMassExit.lean) obtains the exit tail from a rank-two projection. [779](../UV/EditionMass.lean) proves positivity of the rest coefficient. [784](../UV/EditionMassTrace.lean) gives the signed trace on bounded smooth tests including the boundary term at zero. [792](../UV/EditionMassAbel.lean) differentiates the preceding Volterra equation with endpoint atoms included. The new proof for 791 gives its input from the specified square-root representation.
* [841](../UV/EditionPolar.lean) cancels the measured endpoint factors in the open inverse while retaining the determinant ratio in the Gaussian source. [905](../UV/EditionWardNumerator.lean) derives the one-probe numerator at zero outgoing Euclidean momentum before any singular division.
* [938](../UV/EditionNodeBound.lean) bounds Newton divided differences, including repeated nodes. [956](../UV/EditionNodeRadial.lean) gives the massive shell measure in recoil coordinates using a [unit boost axis](../UV/EditionNodeBoost.lean). [989](../UV/EditionParseDirac.lean) proves $M_1<9m^4$ for the marked Dirac density at $mL=1$ in dimension 248. The [nonnegative primitive](../UV/EditionParseEnergy.lean) gives an independent proof of the bound.
* [1007](../UV/EditionNodeSmear.lean) keeps the coincident contact in the smeared curvature trace. [1008](../UV/EditionNodeFlux.lean) evaluates the characteristic function for one shared radius under the fixed-radius Gaussian law. The change of variables $t=r^{-4}$ gives $p=248/4=62$.

## Twenty additional formulas

In the preceding review, all five labeled equations lacked individual mappings. Of the fifteen displays, five were partial and ten awaited review. The [review records](../verification-25815937-progress.json) use the December 30 source hash and numbering throughout.

| Equation and PDF page | What Lean checks |
| --- | --- |
| [(3.6), p. 9](../UV/EditionProbe.lean) | On the finite four-spin regulator, the normalized Grassmann coefficients include both $\det D_A/\det D_0$ and the transfer $T_A D_A^{-1} T_A^\dagger$. The [unequal-count coefficients](../UV/EditionBalance.lean) vanish by reciprocal scaling. Removing all probes leaves the determinant ratio even if the readout depends on the field. |
| [(11.95), p. 190](../UV/EditionCoarea.lean) | In regular orthonormal coordinates the oriented flux cancels the absolute derivative of the axial shell constraint. The unit-ball coordinates are $(\sigma_\epsilon R\sqrt{1-\lVert y\rVert^2},Ry)$ along $e_\Gamma$ and its orthogonal complement. The GT localization uses $(G_{0\Diamond}+b_s)\hat G_\Diamond$ with the same copy measure. It introduces no loop-momentum constraint. |
| [(11.142), p. 220](../UV/EditionMomentPair.lean) | For $m>0$ the two-body phase measure and the change to squared invariant mass give the pair estimate with $C=\pi/4$. Lean uses nonnegative extended integrals, so the bound does not presuppose the finiteness it is used to prove. The two scalar shell magnitudes are in the natural units of the fixed plane. |
| [(11.218), p. 262](../UV/EditionGauge.lean) | On a smooth finite gauge test the differentiated conjugation gives $eR_\alpha-ie^2[R_{\chi_A},R_\alpha]/2$ and a [norm remainder](../UV/EditionOrbit.lean) bounded by $C\lvert e\rvert^3$ for $\lvert e\rvert\le1$. This longitudinal calculation leaves the transverse response open. |
| [(11.258), p. 291](../UV/EditionRanks.lean) | For a finite family of real linear maps and positive exponents, integrability on a positive-radius ball holds exactly when every nonempty subfamily has exponent sum strictly below the rank of its stack. The proof separates the common kernel and sums dilated annuli. Applying it to correlated geometric records requires the corresponding law and routing comparisons. |

The [display inventory](edition-displays.md) links each proof and lists its scope. The groups below explain which parts of the surrounding arguments they supply.

* [581](../UV/EditionSwitch.lean) controls the ordered, switched exchange at every positive decay rate with an explicit inverse-square error bound.
* [745–747](../UV/EditionMomentCAR.lean) compute the vacuum-subtracted forward commutator and its [collinear limits](../UV/EditionMoment.lean). The strictly negative diagonal limit at $mL=1$ tests locality. [749](../UV/EditionMomentStrip.lean) continues the spectral overlap to imaginary rapidity under the strip hypotheses.
* [770–771](../UV/EditionRanksVelocity.lean) control the small-area probability at the velocity rim. Integrating over both independent velocities gives a logarithmic factor for $n=3$ and a cubic bound without that factor for $n=4$.
* [785–786](../UV/EditionRanksHarmonic.lean) give uniform remainders for the two logarithmic mass moments and their marked difference. The integrated double-logarithm remains a separate question. [787](../UV/EditionSlater.lean) derives the vacuum and pair blocks before averaging over boundary records.
* [920](../UV/EditionAngular.lean) obtains Wilson-mark decay from the bridge marginals and regular paths. [922](../UV/EditionAngularBessel.lean) evaluates the signed Fourier density of $J_2$. [930](../UV/EditionAngularContact.lean) differentiates the open inverse at the same streaming mass, allowing common probe-dependent endpoint maps. [934](../UV/EditionAngularBoost.lean) bounds the longitudinal coefficient after combining the transverse terms.
* [981](../UV/EditionContraction.lean) derives $V-\operatorname{tr}(DK)=\sum_{ij}N_{ij;ij}+\operatorname{tr}(T^2)$ on finite transverse modes. For the real derivatives, [local existence of the tilted moments](../UV/EditionTilt.lean) of $1,\ell,M$ in the tested directions supplies an integrable bound. The [mixed derivative](../UV/EditionFour.lean) includes both products of the first variations even for coincident source indices. The joint law may correlate the photon and charged records.

## Reproduction

From a checkout of `verify-expanded-uv`, use the [build procedure](../README.md#build-and-audit). The ordinary provenance check regenerates the inventories in memory and rejects drift. The compiled checks resolve the cited proof constants in their respective toolchains. For individual queries run

```sh
python3 scripts/claims.py
python3 scripts/corrected.py --tex paper/UV-25815937.tex --qualifications
python3 scripts/edition.py --list-open
python3 scripts/focused.py --check-compiled --check-jordan
```

`python3 scripts/edition.py --require-complete` deliberately exits unsuccessfully while any occurrence remains partial, unmapped, unreviewed or external. Currently 50 labeled equations and 88 unnumbered displays remain open, including the two external dependencies. The historical checks and original counterexamples are retained.

For the optional PDF check, use the exact uploaded file and PyMuPDF 1.26.6. A TeX installation with the article packages is needed only for rebuilding. Run from the repository root, with the PDF outside the build directory.

```sh
python3 scripts/check_edition_pdf.py --pdf /path/to/UV.pdf
mkdir -p .lake/edition
cp paper/UV-25815937.tex .lake/edition/UV.tex
(cd .lake/edition && latexmk -pdf -interaction=nonstopmode -halt-on-error UV.tex)
python3 scripts/check_edition_pdf.py --pdf /path/to/UV.pdf \
  --rebuilt .lake/edition/UV.pdf --aux .lake/edition/UV.aux
```

| Input | SHA-256 |
| --- | --- |
| Uploaded PDF | `ca056bc7d082a585e4d356aea935579a1dcca32e8b718e55cc24b14d19d11bfa` |
| Matching TeX | `a8afc267989a1ffd0bad444222f336ff5b0c4338b36a464e5bb430fd26981c96` |

The comparison checked the normalized text stream, glyph and font sequence, 208 outline entries and 961 printed references with destinations. In the tested rebuild, reflow affected pages 63–70. Equation (7.31) is on page 67 in the upload and 68 in the rebuild. The [page map](../paper/UV-25815937-pages.json) uses the upload. This comparison does not establish pixel identity or check figure geometry. The original and rebuilt PDFs are unnecessary for ordinary Lean checks.
