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

## Reproduction

From a checkout of `verify-expanded-uv`, use the [build procedure](../README.md#build-and-audit). The ordinary provenance check regenerates the inventories in memory and rejects drift. The compiled checks resolve the cited proof constants in their respective toolchains. For individual queries run

```sh
python3 scripts/claims.py
python3 scripts/corrected.py --tex paper/UV-25815937.tex --qualifications
python3 scripts/edition.py --list-open
python3 scripts/focused.py --check-compiled --check-jordan
```

`python3 scripts/edition.py --require-complete` deliberately exits unsuccessfully while any occurrence remains partial, unmapped, unreviewed or external. Currently there are 59 labeled and 141 unnumbered such occurrences. The historical checks and original counterexamples are retained.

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
