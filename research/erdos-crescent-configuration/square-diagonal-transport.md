# Capped square diagonals synchronize by near-perfect transport

**Erdős #217, issue #1188. Partial obstruction.** The corrected square-band rank relaxation is feasible. A separate geometric argument shows that if each diagonal pair admits degree-one caps on both endpoints, then the two projected diagonal profiles translate exactly within their respective pairs, and their signed offsets satisfy a distributional rank-prefix bound. This excludes nontrivial finite diagonal projections in that case.

## Hypotheses and near-top ranks

Let four clouds of size \(m+o(m)\) converge, at the scale of their centers' diameter, to the four distinct corners of a square. Let \(n=4m\). At that scale the cloud radii tend to zero. Allow \(o(m)\) outliers and \(o(m^2)\) edge deletions. Internal lengths, side lengths, and diagonal lengths form disjoint bands; a diagonal length can occur only in its two opposite pairs \(02,13\).

Suppose that at each diagonal pair, after deletions, one of its two clouds has degree at most one at each exact length into its partner. This holds, for example, if the other endpoint has an atomless projection along the diagonal axis at a tight normalization: the perpendicular-bisector and product-measure argument in [collinear axial atoms](collinear-axial-atoms.md) applies to each pair separately. No restriction is imposed on degrees in the side band.

Every diagonal rank has at most \(2m+o(m)\) retained edges. Since the total deletion is \(o(m^2)\), diagonal ranks \(j>(2+\eta)m\) carry only \(o(m^2)\) mass for every fixed \(\eta>0\); there are only \(O(\eta m)\) remaining high ranks. The diagonal mass is \(2m^2+o(m^2)\), so it fills the low prefix asymptotically.

In each pair and at each diagonal length, near-maximal retained rank forces its bipartite graph to be a near-perfect matching, in the following precise sense. The *one*-endpoint cap alone guarantees that if the retained pair mass is \(m-o(m)\), all but \(o(m)\) vertices of the capped side have a neighbor, but it does not guarantee distinct neighbors on the other side. Thus the transport conclusion below assumes a **two-sided** degree-one cap, enforced by deleting another \(o(m^2)\) edges, or atomlessness of both endpoint axial projections. With both endpoints capped, a near-maximal retained rank is a matching missing only \(o(m)\) vertices on both ends. The one-sided conclusion that diagonals fill low ranks does not need this additional assumption.

## Translated laws and synchronized offsets

Choose any common tight position scale \(r\) negligible relative to the center diameter. Orient each diagonal from one cloud to its partner. Write \(\sigma_i,\tau_i\) for the limiting projection probability laws in diagonal pair \(i\), and \(D_i\) for its actual center distance.

Since the diagonals fill the low prefix, there exist exact diagonal lengths \(\ell_m\) of original rank \(j/m\to2\) from below and loss \(o(m)\). For each fixed neighborhood of \(2\) in the normalized low rank interval, there are linearly many ranks, and the number absent from the diagonal palette or losing a fixed positive fraction of \(m\) is \(o(m)\). Then choose the neighborhood and error threshold tending slowly to zero. Each of the two pairs at \(\ell_m\) contributes \(m-o(m)\) edges. These give near-perfect matchings by the two-sided cap.

After subsequences the values \((\ell_m-D_i)/r\) are bounded and converge to \(t_i\). For boundedness, a near-perfect matching has an edge bounded in both normalized endpoint coordinates by tightness; the first-order distance expansion then bounds the centered value uniformly. Normalize the endpoint empirical measure of each matching by \(m\) and pass to a limit. The marginals are exactly \(\sigma_i,\tau_i\), and the measure is supported on pairs \((a,b)\) with \(b-a=t_i\), by the first-order expansion. Thus \(\tau_i\) is the translate of \(\sigma_i\) by \(t_i\), and the physical aligned anchors \(s_i=D_i+rt_i\) differ by \(o(r)\), since each is within \(o(r)\) of \(\ell_m\).

## Distributional rank-prefix bound

Reindex the projected supports by subtracting the partner translation within each pair. Let \(\nu_i\) be the law of \(Y-X\) for independent \(X,Y\) of common law \(\sigma_i\). Define \(C_i(d)\) as the overlap mass of \(\sigma_i\) with its translate by \(d\); equivalently it is one minus their total variation distance. At any sequence of retained diagonal lengths with normalized residual offsets tending to \(d\), the limsup of the retained edge count in pair \(i\), divided by \(m\), is at most \(C_i(d)\). To prove this, take a subsequential weak limit of the matching-edge subprobabilities. Their marginals are dominated by the two projected endpoint laws, by the degree-one caps. Their support lies on the shifted diagonal \(b-a=d\), which gives the overlap bound. The overlap function is upper semicontinuous in \(d\): write maximizing common submeasures for a convergent sequence of shifts, use tightness, and pass the two measure dominations to the limit.

For every compact set \(S\subset\mathbb R\) we therefore have
~~~math
\nu_1(S)+\nu_2(S)
 \le \tfrac12\left(\sup_{d\in S}(C_1(d)+C_2(d))\right)^2 .
~~~
Indeed for each small bounded neighborhood of \(S\), the preceding subsequence argument caps every retained edge count there by the supremum of the summed overlaps on the closure, up to \(o(m)\) uniformly over lengths. The original ranks with loss greater than \(\eta m\) carry only \(o(m^2)\) mass for each fixed \(\eta>0\); all others fit in the prefix of that capacity plus \(\eta\). Each normalized full product distance law converges to \(\nu_i\) by tightness and the first-order expansion. Apply the prefix bound to open neighborhoods of \(S\), then shrink them and let \(\eta\to0\), using upper semicontinuity and compactness. This step uses the original ranks, not retained multiplicities.

If both diagonal projections have finite support, taking \(S\) to be the two positive and negative extreme signed differences of maximal span gives exactly the [extreme-offset contradiction](extreme-offset-collapse.md), unless both projections are singletons. The continuous bound alone does not rule out every diffuse law: for two uniform laws on \([0,1]\), the two-sided tail \(|d|\ge1-\varepsilon\) has combined mass \(2\varepsilon^2\) and summed maximum overlap \(2\varepsilon\), attaining equality on these tails. This is only a test of the scalar tail bound, not a square realization.

Side-band compatibility at short scales, removal of the diagonal caps, and the full [Erdős #217](https://www.erdosproblems.com/217) remain open.
