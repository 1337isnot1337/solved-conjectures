# Meyniel’s conjecture

**Source update, 29 December 2026.** For the unrestricted cop number see [Erde’s weak bound](https://arxiv.org/abs/2611.36721v2), [Geneson’s multiscale Lean result](https://github.com/jgeneson/weak-meyniel/blob/1e9a3da2cfde870e4ab0849f6a6aa5fd6b6eb9b3/Meyniel/TwoThirds.lean#L14-L26) with exponent $`2/3+o(1)`$, and [Siebertz and Wesolek, Theorem 1](https://zenodo.org/records/25604552/files/Siebertz-Wesolek-Meyniel.pdf#page=1), which gives $`\sqrt n\ln n+O((\ln n)^2)`$. The logarithmic factor still matters for Meyniel’s conjecture. The denominator bound in this note concerns the first move on a metric graph.

## Research checkpoint: bipartite radius denominators and odd-cycle witnesses

Let \(R=R_k(J)\) be the optimal continuous first-turn jump for a \(k\)-cop cover of a connected simple unit-edge metric graph. The [general rational-certificate result](https://github.com/1337isnot1337/solved-conjectures/blob/a70e83874ab84835b3917a32638c0ee7a367aadd/research/meyniel-first-turn-rational-optimum.md) bounds the denominator by \(4k\). The following strengthenings hold:

- If \(J\) is bipartite, the reduced denominator \(q\) is at most \(2k\), and some optimal placement uses spacing \(1/q\). Both conclusions hold throughout the range of radii, not only near an integer. The denominator bound is attained by a path of length \(2pk+1\), whose optimum is \((2pk+1)/(2k)\).
- If the denominator is greater than \(2k\), there is an odd cycle in \(J\) of length at most \(4k\max(1,R)\). More precisely, a critical constraint cycle gives an odd closed walk of length \(2tR+2b\), where \(t+b\le2k\) and \(t\) counts its radius-dependent arcs while \(b\) counts its box arcs. Thus large odd girth also forces the smaller denominator locally, though not necessarily the \(1/q\) placement assertion.

These are first-turn covering results, not unlimited pursuit or a solution to Meyniel.

### Offset constraints with labeled endpoints

Freeze interval chains at an optimal roster as in the preceding note. For each center use two formal variables \(y_{i,U},y_{i,V}\) labeled by the endpoints of its carrier edge; genuine offsets satisfy \(y_{i,U}+y_{i,V}=1\). Denote by \(\bar i\) the conjugate of any such formal variable, and by \(s_i\) its genuine offset. The constraints below come in conjugate pairs. As usual, any feasible values of the formal variables can be made genuine by replacing each \(y_i\) by \((y_i-y_{\bar i}+1)/2\). This preserves constraints by averaging conjugate inequalities, and enforcing both box inequalities \(y_i-y_{\bar i}\le1\) ensures genuine offsets are in \([0,1]\).

On a unit target edge, any moving lower interval endpoint has the form \(\lambda_i+D_i+s_i-R\) and any moving upper endpoint has the form \(\lambda_j-D_j-s_j+R\). Here the target anchor \(\lambda\) is 0 or 1, and \(D\) is the integer seed distance from the selected center endpoint to the anchor. The lower endpoint is either the target-suffix reach from anchor 1 or the direct interval anchored at 0; the upper is either the target-prefix reach from anchor 0 or the direct interval anchored at 1. For a direct interval \(D=0\) and the relevant carrier endpoint is the anchor itself.

Comparing these moving endpoints gives the conjugate difference constraints
\[
y_i-y_{\bar j}\le 2R-L,\qquad
y_j-y_{\bar i}\le 2R-L,\qquad
L=D_i+D_j+1+\lambda_i-\lambda_j.
\]
Each arc projects to a walk of length \(L\) between its endpoint labels in \(J\). For the first arc, when \(\lambda_i=\lambda_j\) or \((\lambda_i,\lambda_j)=(1,0)\), concatenate the routes to the anchors, their \(|\lambda_i-\lambda_j|\) crossing, and the carrier edge to \(\bar j\). For \((0,1)\) both intervals are direct on the target, and the labels are the same endpoint; \(L=0\). The conjugate arc works by the same walk construction with carrier \(i\) supplying the last edge (or by equality of labels in the direct-direct case). This works even if both constraints are on variables of the same cop, including loops.

A moving endpoint compared with a fixed target endpoint gives \(s_i+D\le R\) for an actual walk of integer length \(D\) from the selected carrier endpoint to the fixed endpoint. The only comparisons giving a negative adjusted \(D\) would be redundant (direct lower \(\le1\), direct upper \(\ge0\)); discard them. The resulting arc \(y_i-y_{\bar i}\le2R-(2D+1)\) projects to a walk of length \(2D+1\): go across the carrier, then out and back along the witness. Fixed-only comparisons are vacuous in the chosen feasible certificate. Finally a box arc has weight \(+1\) and projects to the unit carrier edge. These classifications include the nonemptiness and endpoint-containment comparisons, not just overlaps.

### Critical cycles and parity

By the preceding feasibility argument, if \(R>0\) some simple critical cycle of the formal difference graph attains its least allowed radius at equality. Every radius-dependent arc has weight \(2R-L\), with a concrete labeled walk of length \(L\); box arcs have weight \(+1\). If this cycle uses \(t\) radius-dependent arcs and \(b\) box arcs, the equality is
\[
2tR=\sum L-b,\qquad t\ge1,\quad t+b\le 2k.
\]
The projected walks concatenate to a closed walk of length \(\sum L+b=2tR+2b\). If its length is even, the numerator \(\sum L-b\) is even and the reduced denominator is at most \(t\le2k\). Otherwise the walk contains an odd cycle of length at most its own length. The estimate \(2tR+2b\le4k\max(1,R)\) proves the odd-girth bound. Radius zero has denominator one.

In a bipartite graph the projected closed walk is necessarily even, giving the sharp denominator bound. To recover positions, let \(\chi\in\{0,1\}\) be the color of each labeled endpoint. An arc whose weight is \(2R-L\) has \(L\) of the same parity as the difference of its endpoint colors, and the same relation holds for the constant \(+1\) on box arcs. Replace each \(y_i\) by \(w_i+\chi(i)\) in the inequalities. Every transformed weight is an even integer plus either \(0\) or \(2R\). At \(R=u/q\), choose shortest-path potentials \(w_i\) that are multiples of \(2/q\) and restore the \(y_i\). In the averaging formula for genuine offsets, the correction \((\chi(i)-\chi(\bar i)+1)/2\) is an integer, since carrier ends have opposite colors. Hence every offset is a multiple of \(1/q\). The path example also shows that an optimal roster need not consist only of old vertices.

### Sources and scope

This continues the [exact rational first-turn certificate](https://github.com/1337isnot1337/solved-conjectures/blob/a70e83874ab84835b3917a32638c0ee7a367aadd/research/meyniel-first-turn-rational-optimum.md) and differs from the [integer-radius bipartite gap](https://github.com/1337isnot1337/solved-conjectures/blob/b19b4dc4e9ada4a1fc92e5824350c38bbb69d0d3/research/meyniel-first-turn-radius-stability.md). The underlying continuous center problem and signed-variable machinery are classical; see [Megiddo and Tamir](https://theory.stanford.edu/~megiddo/pdf/pcenter.pdf), [Hartmann, Lendl and Woeginger](https://link.springer.com/article/10.1007/s10107-021-01646-x), and [Miné](https://arxiv.org/abs/cs/0703084). Targeted searching did not establish priority. [Erde v2](https://arxiv.org/abs/2611.36721v2) remains a weak-bound result. This note is self-audited; no independent review or main-publication validation.
