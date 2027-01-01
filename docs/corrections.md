# The two corrected statements

[December 30 inventory](edition-index.md) · [Two replacements in isolation](corrected-named.md) · [Original inventory](claims-expanded.md) · [Contract checks](../CorrectedComparison.lean)

The corrected count is **199 of 199 named mathematical results**. The two new proofs replace two failed statements. They do not increase the denominator. The original expanded upload retains **197 proved and two disproved as written**. The earlier 45-result edition overlaps the expanded edition. Three assumptions and one definition sit outside the 199.

## Charged determinant

[Original](../paper/current/UV.tex#L1686) · [Counterexample](../UV/ManuscriptReviewNovInfiniteArrows.lean) · [Corrected text](../paper/corrected/visit-cycle.tex) · [Full theorem](../UV/VisitDeterminant.lean)

### What changed

There are finitely many charged slots **and finitely many arrows in total**. Parallel arrows count individually. On just one slot the old formulation allowed countably many orthogonal blocks of dimension $2^n$ with arrow $2^{-n-2}P_n$ at block $n\ge0$. The sum of the operator norms is $1/2$. Each trace is $1/4$. The pivot stays invertible while the sum has infinite trace. Its finite-block determinants go to zero. Invertibility does not supply an ordinary Fredholm determinant.

The replacement permits arbitrary complex Hilbert slots $H_i$, including different infinite dimensions. For each arrow $e:j\to i$ take a bounded $T_e:H_j\to H_i$ and a real $0\le w_e\le1$. If $w_e>0$, require $T_e\in\mathfrak S_{1/w_e}$. Every directed simple cycle must have weight at least one, including each self-loop. Set $a=\sum_e\lVert T_e\rVert<1$. A one-way bounded arrow may have weight zero. A return of weights $1/3$ and $2/3$ meets the threshold exactly. Two parallel arrows on one leg of the return each have to pass the test with the opposite leg.

### Why the proof works

1. **Preserve the endpoint weights.** [Assembly](../UV/VisitAssembly.lean) sums the actual maps for each ordered pair. For paths $j\to i$ put $d_{ij}=\inf(\{1\}\cup\{w(p):p\text{ nonempty}\})$. The [path argument](../UV/VisitRouteBudget.lean) uses a simple cycle in any nonempty return to show $d_{ii}=1$. Concatenation gives $d_{ij}\le d_{iv}+d_{vj}$. No common eigenbasis or commutation is needed.
2. **Keep the contraction under elimination.** Each active row of $A$ has norm sum at most $a$. In the update
   $$A'_{ij}=A_{ij}+A_{iv}(I-A_{vv})^{-1}A_{vj}$$
   the new row contribution is at most $\lVert A_{iv}\rVert(a-\lVert A_{vv}\rVert)/(1-\lVert A_{vv}\rVert)$. This fits within the removed column. The [induction](../UV/VisitElimination.lean) proves every pivot is invertible and grants its inverse weight zero. It needs no second smallness condition.
3. **Obtain trace class without losing fractional weights.** The [Schatten definition](../UV/VisitSchatten.lean) uses $s_n(T)=\inf_{\operatorname{rank}F\le n}\lVert T-F\rVert$, starting at $n=0$. At weight $w>0$ the input is $\sum_ns_n(T)^{1/w}<\infty$. Condensation yields rank $O(2^k)$ approximants with errors bounded by $C m_k^w$, where $0<m_k\le1$ and $\sum_k2^km_k<\infty$. Use the larger of two error scales. The identity
   $$DB-[FB+(D-F)G]=(D-F)(B-G)$$
   adds ranks and multiplies errors in the given order. Thus the update preserves weight $d_{ij}$. At $d_{ii}=1$ a [telescoping series](../UV/VisitNuclearSeries.lean) produces a summable rank-one expansion. [The reverse condensation argument](../UV/VisitPivotLimit.lean) also gives $\sum_n s_n(A_{ii})<\infty$ in the original convention.
4. **Recover the ordinary determinants.** The trace-log includes the linear trace. The proof identifies its exponential with [ordinary finite sections](../UV/VisitCycleNuclearPivot.lean) in every complete Hilbert basis. The convergence argument uses uniformly summable nuclear costs and convergence of the traces of the powers. [Finite matrix elimination](../UV/VisitMatrix.lean) gives exactly the same unnormalized determinant for every order. [Taking the limit](../UV/VisitExhaustion.lean) gives one nonzero product $D$ for all bases, orders and independent finite-rank orthogonal projections tending strongly to identity, including nonnested projections. The proof constructs an exhaustion as well.
5. **Open the same integral.** For the compressed system $M$, source column $u$ and row $f$, the ordered [Berezin integral](../UV/VisitBerezin.lean) equals $\det(M+z u f)$. The derivative of its ratio to the unmarked integral gives the two-point coefficient. For the assembled $U$ on the [Hilbert direct sum](../UV/VisitHilbertSum.lean), the unnormalized limit is $D(1+z f((I-U)^{-1}u))$. Taking just the two chosen slots recovers the desired inverse block including their free source factors. A normalized open probe can lose information about a closed determinant factor.

The theorem uses only the stated contraction chart. It makes no assertion about arbitrary countable arrow families, a global trace-class condition on $U$, or positivity of a complex determinant. Even a single off-diagonal bounded map may fail to be compact.

## A rough curvature probe

[Original](../paper/current/UV.tex#L6750) · [Counterexample](../UV/RoughCurvatureTwoVertexObstruction.lean) · [Corrected text](../paper/corrected/rough-curvature.tex) · [Full theorem](../UV/RoughCurvatureCorrected.lean)

### What changed

For each vertex and integer frequency the corrected statement requires $r\mapsto\widehat b_i(r,\ell)$ to be measurable up to a radial null set. An angular $L^2$ bound alone cannot see a nonmeasurable change of frequency with radius. In the counterexample one vertex uses $2\cos\theta$ on a nonmeasurable set and $2\cos(2\theta)$ elsewhere. The other always uses $2\cos\theta$. A closed two-step route detects exactly that set. The joint absolute heat sum fails almost-everywhere measurability. This is an existence problem for the ordinary integral.

### What is proved

Use the normalized angular measure $d\theta/(2\pi)$ and radial measure $r^4\,dr$ on $0<r<1$. The radial measure and Lebesgue measure have the same null sets there. Countably many frequencies permit one common exceptional set. The [measurability proof](../UV/CompletionRoughCurvatureAEMeasurable.lean) needs no smoothness of the profiles. With zero mean and $\lVert b_i(r,\cdot)\rVert_2\le M_i$ almost everywhere, the sum of the absolute route contributions for $n\ge2$ is bounded by

$$\left(\frac23\sqrt{1+\pi^2/12}\right)^n\prod_iM_i.$$

The estimate uses the actual heat family with independent positive durations. It also gives integrability of each signed route and the bound after integrating routes. For a single mark the zero Fourier coefficient kills every angular diagonal on one common conull set. The same theorem applies after absorbing $-12$ into a zero-mean profile. Bare curvature $-12r^{-2}$ has a nonzero mean. For this constant angular multiplier the [Green divergence](../UV/ManuscriptReviewNovCurvature.lean) transfers back to infinite absolute cost in the original radial and duration variables at every order $n\ge2$.

## How to reproduce the comparison

After the [two builds](../README.md#build-and-audit), run

```sh
python3 scripts/claims.py
python3 scripts/test_focused.py
lake env lean -DautoImplicit=false -DwarningAsError=true CorrectedComparison.lean
python3 scripts/focused.py --ranges --check-compiled --check-jordan
python3 scripts/corrected.py --tex path/to/your/patched/UV.tex
```

The last command compares the complete text of all 961 labeled environments against the pinned source with exactly two replacements. The [source checker](../scripts/corrected.py) guards the two SHA-256 hashes. The Lean examples require the original real-weight, cycle, norm and radial hypotheses, and inspect conclusions including the $S_1$ endpoint. The full audit checks the transitive axioms of all project declarations. Human review is still necessary to assess translation of prose and identification of the mathematical models with physics.

The [historical completeness report](../scripts/completeness.py) deliberately keeps the two old failures and reports intermediate proof work separately. The corrected named result count gives no independent verdict on every intermediate display, on the full monograph, or on empirical predictions.
