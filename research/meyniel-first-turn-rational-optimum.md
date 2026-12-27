# Meyniel’s conjecture

## Research checkpoint: rational certificates for optimal first-turn placements

Let \(R_k(J)\) be the minimum radius for a cover by \(k\) balls of a finite connected simple metric graph with positive **integer** edge lengths. This is the least jump for first-turn endpoint capture. For any \(k\ge1\):

1. The optimum in lowest terms has denominator \(q\le4k\). The bound is attained on unit-edge graphs: the previous stability examples have \(R_k=p+1/(4k)\) for \(p\ge2\).
2. If the optimum is \(u/q\), some optimal roster lies on a uniform mesh of spacing \(1/\operatorname{lcm}(2,q)\) in the length units. Here the length units can first be made integral by a common rescaling for rational edge lengths.
3. An exact finite search follows: test the rational candidates \(u/q\) up to the metric diameter with \(1\le q\le4k\), using that candidate's mesh for cop starts and testing **entire edge coverage**, not merely domination of mesh vertices. This is not a polynomial-time claim for unbounded \(k\).

The assertion also covers optima below one; in particular it is not restricted to the integer-jump stability regime.

### 1. Freeze a covering certificate

A minimizing placement exists by compactness. Fix an edge carrier for each center, including a choice of incident edge for centers at old vertices. Use coordinate \(x_i\in[0,\ell_i]\) along the carrier. Single-vertex graphs are immediate. Fix an oriented target edge \([0,\ell]\). For any center there are the following candidate intervals, restricted to that target edge:

- \([x_i-R,x_i+R]\) if it is on this edge, in the target orientation (the coordinate may instead be \(\ell_i-x_i\));
- \([0,R-D-s_i]\) from entry at the left endpoint;
- \([\ell-R+D+s_i,\ell]\) from entry at the right endpoint.

For the second and third alternatives use either carrier endpoint with offset \(s_i=x_i\) or \(\ell_i-x_i\), and its integer shortest seed distance \(D\) to the target endpoint. These walks are all legal when their distance bound holds. Conversely every shortest route between positions on edge interiors either stays on their common edge or can be split at carrier and target endpoints. Empty intervals contribute nothing.

On each target edge a cover gives a finite chain of nonempty intervals, beginning with one containing 0, ending with one containing \(\ell\), and with each consecutive pair overlapping. Such a chain exists because otherwise the overlap components of the clipped intervals would disconnect the covered segment. Freeze one chain per edge. Impose nonemptiness, the two endpoint containments, and both endpoint inequalities for each overlap. These comparisons can be imposed on the **raw** intervals: if a raw chain satisfies them, its union contains the whole segment, so the portions on the target itself cover it. Conversely the chosen clipped certificate also satisfies raw comparisons.

### 2. Encoding and denominator

Each moving lower interval endpoint is an integer plus a signed \(x_i\) minus \(R\), and each moving upper endpoint is an integer plus a signed \(x_i\) plus \(R\). The remaining endpoints are fixed integers. Thus a comparison between two moving endpoints is of the form \(\pm x_i\pm x_j\le b+2R\) for integer \(b\); with one moving endpoint it is \(\pm x_i\le b+R\). Repeated coordinates may give \(2x_i\), \(-2x_i\), or zero on the left, with the same \(2R\) on the right. Include also \(0\le x_i\le\ell_i\) and \(R\ge0\).

Use two signed variables \(z_{i,+},z_{i,-}\) per cop. A signed binary inequality on distinct coordinates becomes a conjugate pair of difference constraints, for example
\[
x_i+x_j\le w \quad\leftrightarrow\quad
z_{i,+}-z_{j,-}\le w,\qquad z_{j,+}-z_{i,-}\le w.
\]
A unary constraint is doubled: \(x_i\le b+R\) becomes \(z_{i,+}-z_{i,-}\le 2b+2R\). For \(2x_i\le b+2R\) use that signed difference directly without doubling. Constant scalar comparisons can be represented by loops on any signed variable. For any feasible \(x\), take \(z_{i,\pm}=\pm x_i\). In reverse, set \(x_i=(z_{i,+}-z_{i,-})/2\); averaging conjugate constraints verifies each original inequality. Every arc weight is thus an integer plus either \(0\) or \(2R\).

Difference constraints are feasible precisely when all directed simple cycles have nonnegative total weight: necessity is summing inequalities; sufficiency follows by adding a zero-weight source and taking shortest-path potentials. The source adds no cycles. Every simple cycle on the \(2k\) signed vertices has weight \(B+AR\) with integers \(B\), \(0\le A\le4k\); loops satisfy the same bound. Cycles with \(A=0\) cannot obstruct the frozen certificate at its optimum because the certificate is feasible there. Its least nonnegative feasible radius is consequently 0 or the maximum of finitely many ratios \(-B/A\) with \(1\le A\le4k\). The certificate was chosen at a global minimizing roster and any smaller radius feasible for it would give a genuine smaller cover. Its minimum therefore equals \(R_k(J)\). If there are no positive-coefficient cycles the same reasoning gives zero.

At a feasible radius \(R=u/q\), all arc weights are multiples of \(\gcd(2,q)/q\), as are shortest-path potentials. The reconstructed \(x_i\) lie on the mesh of spacing \(\gcd(2,q)/(2q)=1/\operatorname{lcm}(2,q)\). This proves the certificate claim even for nonoptimal feasible candidate radii. All interval inequalities are weak; exact edge coverage has no limiting or strict-inequality gap.

### Scope, audit, and attribution

The fixed-roster continuous network center problem has classical antecedents: [Megiddo and Tamir, New results on the complexity of p-centre problems](https://theory.stanford.edu/~megiddo/pdf/pcenter.pdf), and the dual unit-edge covering formulation of [Hartmann, Lendl and Woeginger](https://link.springer.com/article/10.1007/s10107-021-01646-x). The signed-difference representation is standard; see [Miné](https://arxiv.org/abs/cs/0703084) and the [previous staged-grid use](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8072497845). This argument applies it to the **exact optimal radius** via certificate cycle ratios, and the [first-turn stability example](https://github.com/1337isnot1337/solved-conjectures/blob/b19b4dc4e9ada4a1fc92e5824350c38bbb69d0d3/research/meyniel-first-turn-radius-stability.md) shows the denominator bound cannot decrease. The targeted prior-art review does not establish priority for the formula.

An edge with an on-edge cop is not assumed automatically covered; the direct interval is included explicitly. Endpoints shared by carrier edges are represented by an offset of zero on some incident edge. This is one-turn optimization, not a Meyniel bound. [Erde v2](https://arxiv.org/abs/2611.36721v2) remains a weak-bound result. Self-audited; independent review and main-publication checks not completed.
