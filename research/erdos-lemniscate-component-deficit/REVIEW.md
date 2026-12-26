# Review of the component deficit on two ovals

OpenAI Codex and Cinna Davis · 26 December 2026

Numbered statements and equations refer to <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/PROOF.md>. The overview is at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/README.md>. Theorem 3 and the equations labeled (A1)–(A22) refer to <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-lemniscate-component-deficit/ARITHMETIC.md>.

## Which loss did Erdős ask about?

P. Erdős, *Extremal problems on polynomials*, *Approximation Theory II* (1976), §2, printed pp. 347–348, defines a monic product and uses the weak inequality $`|P|\le1`$, <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=1>. The last paragraph of <https://users.renyi.hu/~p_erdos/1976-12.pdf#page=2> asks for at least $`n-\gamma_n`$ components in each degree for a fixed set $`T`$ of transfinite diameter one. It distinguishes a sublinear allowance from a bounded one. The connectedness assumption earlier on p. 348 concerns an area and disk problem below capacity one.

For any choice of witnesses, $`\gamma_n\ge\Delta_n^\le(T)`$. A single compact set with $`\Delta_n^\le(T)`$ unbounded on an infinite subsequence therefore rules out the bounded option. Theorem 1 supplies such a set even when the bound may depend on $`T`$. Its matching construction uses distinct zeros. The obstruction permits repetitions.

Erdős, Herzog and Piranian, *Metric properties of polynomials* (1958), §5 and Problem 6, <https://users.renyi.hu/~p_erdos/1958-05.pdf#page=12> and <https://users.renyi.hu/~p_erdos/1958-05.pdf#page=15>, discuss exact separation. Problem 6 includes the condition that the allowed set lie in no closed unit disk. It does not specify the frequency of the degrees. The formal universal variant at <https://lefttosolve.com/p/Erdos1042.erdos_1042.variants.universal> asks for all $`n`$ **open** components infinitely often for every such closed set of transfinite diameter one. On $`T_0`$ this happens in every even degree despite an unbounded deficit through odd degrees. We make no resolution claim for <https://www.erdosproblems.com/1042> or any other separately indexed problem.

## What follows from the earlier two-circle proof?

@tbarton16 gave the counterexample to the universal exact-separation variant, <https://github.com/lefttosolve2/open-math-agents/pull/16365>. The root displacement and the comparison of the two integer counts already occur in <https://github.com/lefttosolve2/open-math-agents/blob/77099547abe2dafa5038f2beb5bffabb818199b2/proofs/Erdos1042.erdos_1042.variants.universal.lean#L837-L1046> and <https://github.com/lefttosolve2/open-math-agents/blob/77099547abe2dafa5038f2beb5bffabb818199b2/proofs/Erdos1042.erdos_1042.variants.universal.lean#L1787-L1871>. @Cameron-Lyons gave a shorter proof, <https://github.com/lefttosolve2/open-math-agents/pull/126047>. The line references below use that version.

Their conclusion alone permits a deficit of one in every large degree. Their **argument** gives more after a short change. Here we spell out the change on circles. This is a written deduction from the earlier proof. The stronger assertion is outside the cited formal theorem.

### From one zero to all zeros in a component

Take the symmetric instance of their coordinates

```math
f(w)=\frac{t}{1-w},\qquad g(w)=t-f(w),\qquad
|w|=r=e^{-100000}.
```

Choose $`t>0`$ by dilation so that the union of the two circles has capacity one. This is possible since at $`t=1`$ the union is compact and contains a nondegenerate circle. We use equal radii and $`\theta=1/2`$ in the balance lemmas. Their final example uses an irrational ratio of logarithms for a different degree quantifier. See <https://github.com/lefttosolve2/open-math-agents/blob/dd7912868f7ad1d74ba54eaa06e37ea1afe9cd7b/proofs/Erdos1042.erdos_1042.variants.universal.lean#L971-L1008>.

Let $`M`$ count zeros in the most populated open component as in (2), and suppose $`n\ge100`$ and $`M\le n/100`$. Normalize one of the circles to the unit circle by an affine change of variable, retaining the leading constant in the transformed polynomial $`p`$. The two circles have radius $`tr/(1-r^2)`$ and centers $`t/(1-r^2)`$ and $`t-t/(1-r^2)`$. In normalized coordinates every foreign zero has modulus at least $`1/r+r-1>1001`$.

Suppose this circle contains at least $`n/10`$ zeros. On any open component $`U`$ meeting the closed unit disk, move each of its unit zeros $`v`$ to $`(1+\delta)v`$ with $`\delta=1000M/n`$. The one-zero step is at <https://github.com/lefttosolve2/open-math-agents/blob/dd7912868f7ad1d74ba54eaa06e37ea1afe9cd7b/proofs/Erdos1042.erdos_1042.variants.universal.lean#L410-L549>. The modified polynomial has no zero on $`\overline U\cap\{|z|\le1\}`$ and its modulus dominates $`|p|`$ there. A minimum below one would occur in $`U`$ and on the unit circle, by minimum modulus. The logarithmic modulus at that point has inward radial derivative bounded above by

```math
-\frac{n/10-M}{2}+\frac M\delta+\frac n{1000}\lt0.
```

Unmoved unit zeros contribute $`-1/2`$ each, moved zeros at most $`1/\delta`$ each and foreign zeros at most $`1/1000`$ each. An inward step contradicts minimality. At $`|z|\le3/4`$ each moved factor has increased by a ratio at most $`1+4\delta`$. It follows, including points outside the sublevel, that

```math
\log|p(z)|\ge-M\log(1+4\delta)\ge-E,\qquad
E=4000M^2/n\le n/2 .
```

### How the balance estimate uses this bound

Write $`A=\log|P(t)|`$, $`B=\log|P(0)|`$, and let $`k`$ zeros be on the first circle. Write each zero as $`f(w_i)`$ or $`g(w_i)`$. Direct evaluation gives

```math
A=L+k\log r,\qquad B=L+(n-k)\log r,\qquad
L=n\log t-\sum_i\log|1-w_i|.
```

Let $`\Lambda`$ be the quantity called $`\text{balLevel}`$ in the shorter proof, with parameters $`t,r,r,1/2`$. Its nonnegative series and the capacity bound give $`\log t+\tfrac12\log r\le\Lambda\le0`$. See <https://github.com/lefttosolve2/open-math-agents/blob/dd7912868f7ad1d74ba54eaa06e37ea1afe9cd7b/proofs/Erdos1042.erdos_1042.variants.universal.lean#L724-L851>. Since $`|\log|1-w_i||\le1/100`$, a circle with more than $`9n/10`$ zeros would have its corresponding value $`A`$ or $`B`$ at most $`n/100+(2n/5)\log r\lt-E`$. This contradicts the bound on that heavily occupied circle. Indeed $`|w|\le r/2`$ maps within normalized radius $`3/4`$ by $`|w-r^2|/(r|1-w|)\le(1/2+r)/(1-r/2)`$. Thus both circles have at least $`n/10`$ zeros.

The functions $`\log|P(f(w))|+E`$ and $`\log|P(g(w))|+E`$ are now nonnegative harmonic on $`|w|\le r/2`$. Harnack bounds their variations from zero at $`|w|\le r/4`$ by $`8|w|/r`$ times their respective center values. These are precisely the inputs of the balance estimate in the preceding reference. With $`S=(A+E)+(B+E)`$ it gives

```math
\left|n\Lambda-\frac{A+B}{2}\right|\le S/12.
```

Since $`\Lambda\le0`$, $`(S-2E)/2\le S/12`$, so $`S\le 12E/5`$. In particular $`|2k-n|\,|\log r|=|A-B|\le S`$. Compare <https://github.com/lefttosolve2/open-math-agents/blob/dd7912868f7ad1d74ba54eaa06e37ea1afe9cd7b/proofs/Erdos1042.erdos_1042.variants.universal.lean#L912-L969>. Odd degree gives $`M\ge c\sqrt n`$ for an absolute $`c>0`$. The discarded case $`M>n/100`$ also satisfies such a bound. Equation (2) now rules out bounded loss.

Theorem 1 uses a different pair of curves. In their polynomial coordinates the center values sum to zero exactly. Section 2 gives a direct adaptation of the displacement estimate there, as well as a reflection argument that applies again in Section 5. The construction attaining the order of the bound requires a separate argument.

## Other comparisons with the literature

### Even degrees and the sublinear bound

S. Ghosh and K. Ramachandran, Proposition 2.3 and Theorem 2.4, <https://arxiv.org/pdf/2312.13673#page=5>, use the open sublevel for the component count. A closed lemniscate in Proposition 2.3 is the permitted set of zeros. The polynomial in (41), <https://arxiv.org/pdf/2312.13673#page=17>, has its zeros on the boundary. For $`Q=z^2-100`$, every power $`Q^m+1`$ works for open separation because the disk $`|u|\le2`$ has two disjoint inverse images under $`Q`$, each mapped homeomorphically onto the disk. The closed count for this product is two, since all the closed sectors in the $`u`$ plane meet at zero. The separate bound for even closed counts in Section 3 comes by the same pullback applied to Theorem 7 of Erdős, Herzog and Piranian, <https://users.renyi.hu/~p_erdos/1958-05.pdf#page=12>. That polynomial replaces two zeros of $`u^m+1`$ by a double zero at one.

Jaime Nistal and Codex (OpenAI), <https://conjectures.nist.al/results/ghra-capacity-one/>, obtain the limit one for the maximal open count divided by degree on arbitrary compact sets of capacity one. Their Proposition 4.2 and Lemma 5.1, <https://conjectures.nist.al/papers/ghra-capacity-one/paper.pdf#page=4> through <https://conjectures.nist.al/papers/ghra-capacity-one/paper.pdf#page=6>, perturb the equilibrium measure to give positive potential on most of the mass and then isolate roots by sampling. At the end of Lemma 5.1 the log modulus is strictly positive on each separating circle. This also separates the corresponding closed components. Their argument fixes a fractional loss before passing to sufficiently large degrees. Substituting a loss fraction depending on degree would require a quantitative estimate.

Under the definition by suprema of finite distance products, the same sublinear conclusion transfers to a set of transfinite diameter one without assuming compactness. Such a set is bounded, since an unbounded set would have infinite suprema by moving one point away from any finite tuple of distinct fixed points. Taking the closure preserves the suprema by continuity. In each degree, approximate the tuple supplied on the closure by one on the original set. The chosen zeros stay inside their respective circles and the others outside, and uniform convergence on the finitely many circles preserves the strict inequalities.

### Harmonic measures, norms and discretization

V. Totik, *Chebyshev polynomials on a system of curves*, <https://doi.org/10.1007/s11854-012-0037-z>, uses exactly $`\kappa_n`$ in (1.3). Theorem 1.4 puts the normalized excess of the minimum monic supremum norm between $`c\kappa_n`$ and $`C\kappa_n+Cq^n`$ with $`0\lt q\lt1`$, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=3> and <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=4>. His equations (2.19)–(2.24) recover integer counts by harmonic estimates and flux, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=9> and <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=10>. His proof of Theorem 1.3, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=11> through <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=12>, already gives the systems of circles used for (25). The all-degree obstruction follows by combining that example with (13).

Another close comparison is Totik, *Polynomials with zeros on systems of curves*, <https://doi.org/10.14232/actasm-014-323-9>. In the present capacity-one setting Theorem 1.1 gives $`\|P\|_T\ge1+c_T`$ when every zero is on the curves. Theorem 1.2 gives a norm lower bound $`\exp(c k^2/n)`$ for an excess of $`k`$ zeros on an arc relative to equilibrium. See <https://publicatio.bibl.u-szeged.hu/5841/1/minimalonsystems.pdf#page=2> and <https://publicatio.bibl.u-szeged.hu/5841/1/minimalonsystems.pdf#page=3>. There is a related Green formula for testing discrepancies in (29), <https://publicatio.bibl.u-szeged.hu/5841/1/minimalonsystems.pdf#page=12>. An arc excess and the population of a connected component are different quantities. Even when every open component has one zero, the norm can be two on these ovals. Section 5 obtains control on **inner circles** from $`M`$.

Equal-mass subdivision and centroids occur in Totik, (2.10)–(2.11), <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=7>, and Totik and Varga, Proposition 3.1, <https://publicatio.bibl.u-szeged.hu/5034/1/widom.pdf#page=5>. Our angular means keep the roots on the boundary. The needed estimate is one-sided on circles at distance comparable to $`1/n`$ from a node, with a varying density. The identification of exponents with equilibrium masses in the explicit example after (25) is also familiar in the theory of lemniscatic domains. See Schiefermayr and Sète, Theorem 2.1, <https://arxiv.org/pdf/2402.07292#page=4>.

## Checks on the two-oval proof

**Topology and capacity.** Each open component accounts for at least one zero by minimum modulus. Openness of a nonconstant polynomial and finiteness of the component count give the closed set as the union of their closures. An open component with $`M`$ labels therefore costs at least $`M-1`$ components in both counts. For the diameter lower bound both points over each unit $`Q`$ value lie on the allowed curves. For the upper bound the basis $`1,z,Q,zQ,\ldots`$ is triangular in every size, including odd sizes. The exponent $`2/(N(N-1))`$ takes the Hadamard bound to one in the limit.

**Reflection and multiplicity.** An occupancy of at least $`2n/3`$ forces one large component since $`4\cdot21\lt19^2`$. For the remaining split, $`1/6-2/300>1/7`$ verifies (5). The initial interior estimate uses $`\log1008\lt7`$ and $`M\le n/100`$, giving a strict barrier on $`|Q|=2`$. The division in (6) removes every zero of that component with its multiplicity. No smoothness of the component boundary is needed. The denominator of $`B_v`$ vanishes at modulus $`R^2>R`$. The first use of (6) costs $`M\log7`$ and bounds $`R-1`$ by $`14M/n`$. The second costs at most $`6M(R-1)`$. The alternative displacement proof after (7) uses $`1/6-1/200-1/10-1/300>0`$.

**Fourier recovery.** Each root contributes $`|a_i^2-100|=1`$ to the product of the center moduli. Its logarithm therefore vanishes even with repeated roots. The analytic expansion in the second variable of (8) uses radius 16, well within the square-root branch. The real-part coefficient for frequency $`l>0`$ on radius $`1/2`$ has the extra factor $`1/2`$ relative to the analytic coefficient. With $`l2^{-l}\le1/2`$ and $`l4^{-l}\le1/4`$, the weighted supremum is at most $`3\varepsilon`$. Only at the final integer step does odd parity enter.

**The matching construction.** The multiplier of the logarithmic kernel is $`-1/(2|l|)`$ for $`l\ne0`$. It gives (10) with the stated sign and factor two. In (12), the node's own arc is estimated directly even when the test circle intersects that arc. All other arcs stay at distance at least $`7l/(8m)`$ from the test point. Summability depends on cancellation of the first derivative at the angular mean. A first-derivative estimate alone here would give a logarithmic error. The smooth interaction of the two sheets only needs first derivatives because the total arc length is bounded. The positive margin $`1000-1-805-5`$ is independent of degree.

## Checks on the general theorem

**Weak convergence.** Ghosh and Ramachandran describe the equilibrium constraint in §2.1.1, <https://arxiv.org/pdf/2312.13673#page=7>, and use a ball of negative potential in proving Theorem 2.1(a), <https://arxiv.org/pdf/2312.13673#page=12>. The truncation in Nistal and Codex, Lemma 3.1, <https://conjectures.nist.al/papers/ghra-all-compact-variational/paper.pdf#page=3> and <https://conjectures.nist.al/papers/ghra-all-compact-variational/paper.pdf#page=4>, controls the potentials from above on a fixed neighborhood. Taking an open ball gives the lower bound on the limiting fraction of labels by weak convergence. The capacity-one equality case then forces the equilibrium measure.

**Uniformity near the boundary.** The local logarithms in Section 5 must be subtracted before differentiating the weak limit. The remaining divided difference is nonzero even on the diagonal. Its derivative convergence gives error $`o(1)(r-1)`$ in (19), which still permits reflection at a maximizing radius tending to one. An $`o(1)`$ error alone would be insufficient. The assumption on disjoint closed domains excludes nested ovals where the outer Green function could give zero mass to an inner boundary.

**Signed tests.** With the sign $`\Delta\log|z|=2\pi\delta_0`$, the exterior radial derivative comes first in (15). The signed measure has zero mass, which accounts for the subtraction of $`V(\infty)`$ in (16). The indicator of one curve produces exactly $`k_j-np_j`$, including the factor $`n`$. In (21) only finitely many fixed analytic densities are changed. Their exponential Fourier decay allows one common interior radius, and the modified equilibrium density remains strictly positive. The pointwise lower estimate (20) alone would not bound the signed tests. The zero equilibrium integral controls the positive parts as well.

**An independent way to pass from (20) to (13).** Continue the exterior Green function $`G`$ and the exterior harmonic extension $`V_j`$ of $`\mathbf1_{\Gamma_j}`$ into the collars by reflection. For small fixed $`b>0`$ and then sufficiently small $`t>0`$, the levels $`G\pm tV_j=-b`$ have one regular curve just inside each oval by the uniform positive radial derivative. They lie in common coordinate subdisks $`|u|\le\rho\lt1`$. The Green functions of these inner systems are $`G\pm tV_j+b`$ in their exteriors by the zero boundary values and logarithmic pole. Their capacities are $`\exp(-b\mp tp_j)`$, since $`V_j(\infty)=p_j`$. Their equilibrium probabilities $`\lambda_\pm`$ therefore have potentials $`\pm t(\mathbf1_{\Gamma_j}-p_j)`$ on $`T`$. Summing over the zeros gives

```math
\pm t(k_j-np_j)=\int\log|P|\,d\lambda_\pm\ge-C_{T,\rho}M^2/n.
```

This proves both sides of the estimate. For related inner level curves see Totik, <https://publicatio.bibl.u-szeged.hu/4415/1/Chebyshevoncurves.pdf#page=6>.

**The general construction.** The density of $`\nu_H`$ in (22) costs $`O_T(A/\delta^2)`$ on both sides. On the exterior this uses the difference from the reflected interior extension, whose zero trace permits odd reflection. Bounding the perturbation by half the minimum equilibrium density times $`n`$ fixes the spacing constants independently of $`A,D`$. Rounding masses perturbs the potential by a bounded amount on the collars. Thus the discretization error in (24) is independent of the desired margin $`A`$. One can choose $`A`$ first, then $`D`$, then take $`n`$ large. The argument makes no matching assertion in degrees with $`\kappa_n\to0`$.

**Arithmetic.** The norm argument after (25) uses a polynomial of degree at most $`d`$ evaluated at an algebraic number of degree $`d+1`$. Its nonvanishing and the bound on its other conjugates give a lower bound of order $`1/n`$ for the linear form. The pigeonhole step then yields the simultaneous bound of order $`n^{-1/d}`$. The strict inequality $`1/(2d)\lt\epsilon`$ absorbs both the fixed factor and the additive one in (25).

## The estimate in every degree

Theorem 3 keeps the lower bound from (2) and (13). Its upper bound needs a different choice of scales from the proof of (14). In (A4), $`E=\max\{\kappa_n,1/n\}`$ and $`\delta^2=D^2 AE/n`$. Choose $`D`$ for the density, then $`A`$ for the error estimates. The product $`N=n\delta`$ can remain fixed as $`n`$ grows.

**Mass and margin.** Rounding by a bounded error in the potential could exhaust a margin of order $`1/n`$. Instead (A3) converts (A6) into exact integer masses. The derivative into the exterior is positive on every other curve for the extension of an indicator. This sign gives the positive vector used to normalize the amplitudes. In (A8) the Poisson kernel of width comparable to the angular distance $`R_0`$ gives the extra term $`\sqrt\delta/R_0^{3/2}`$. Harnack's inequality applied on a fixed outer rim to the extension of the absolute boundary values keeps the reflected difference bounded by $`C_T AE`$.

**Coordinates and quadrature.** The rational formula for the multiplier after (A11) continues beyond the original Fourier strip. The inverse in (A12) is defined on disks centered on the real axis and agrees on their overlaps. The means in (A13) are taken in the equilibrium angle. The circular product in (A17) removes the leading logarithmic singularity. On nearby cells the common endpoint singularity cancels before differentiation, and the shift to the mean costs (A19). On distant cells the two variances differ by $`O_T(h^2\eta_\ell)`$ in (A20). Comparing the second derivatives as well gives (A21).

**Uniformity.** In (A22), the constant error costs $`O_T(1/A)`$ relative to $`AE`$. Relative to $`Nu^{-3/2}/D^2`$, the other two errors cost $`O_T((1+\log(D\sqrt A))/A)`$ uniformly for $`u\ge1`$. On horizontal edges $`u^{3/2}e^{-c_T N\sqrt u}`$ decreases for $`c_T N\ge3`$, and the circular term on vertical edges is nonnegative. These estimates give strict separation for the closed sublevel even when $`\kappa_n=0`$. The bounded-loss conclusion in that case leaves the precise integer deficit undetermined.

## Scope of the checks

Separate OpenAI Codex readings examined the underlying arguments, constants, source comparisons and both conventions for the sublevel. The comparisons concern the cited sources and do not establish priority. These are checks of written mathematics. They provide neither a formal proof of the component estimates nor an external referee report.
