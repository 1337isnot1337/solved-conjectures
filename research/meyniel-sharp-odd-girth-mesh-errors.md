# Meyniel’s conjecture

## Research checkpoint: sharp odd girth for first-turn mesh errors

Take \(k\ge2\), integer radius \(P\ge1\), and unit-edge finite connected simple seeds. A **false positive at factor \(a\)** means that \(k\) balls of radius \(aP\) cover the \(a\)-mesh vertices, but \(k\) balls of radius \(P\) cannot cover the full metric seed. For \(a\ge k\) the sharp odd-girth tradeoff is:

\[
\begin{array}{c|c}
\text{mesh factor}&\text{largest possible odd girth of a false positive}\\
\hline
a=k & 2Pk+1\\
k<a<2k & 2P(2k-a)-1\text{, if this is at least }3\\
a\ge2k & \text{no false positives}.
\end{array}
\]
If the middle expression is below 3 there are no simple-graph false positives. In particular, factor \(k\) works for every seed of odd girth greater than \(2Pk+1\). This improves the [previous bound \(2k(2P+1)\)](https://github.com/1337isnot1337/solved-conjectures/blob/5e7ca9d506961b89a70dc32f82f5218ffb7ee48d/research/meyniel-high-girth-deadline-mesh.md).

### 1. Propagation from the zero reaches

Start from a covering mesh roster. Leave seed-vertex cops fixed. Edges hosting cops remain covered if their cops move along those same edges. Ignore also edges already fully reached from one end: a full reach from an interior cop has a witness at integer seed distance at most \(P-2\), so any placement on its carrier preserves it; a full reach from a seed cop is fixed.

On every remaining edge choose witnesses for both reaches; the reaches sum to at least \(1-1/a\). A positive partial reach is \(1-s_i\) from an interior cop at offset \(s_i\) from its witness carrier endpoint, with seed route length \(P-1\). A zero reach is supported by a seed cop at distance exactly \(P\) from the target endpoint, since that endpoint is mesh-covered. Both reaches cannot be zero, as \(a\ge2\).

For each interior cop use two labels \(i,\bar i\) for its two carrier ends, so \(s_i+s_{\bar i}=1\). A mixed target edge (one zero reach) gives a **source** \(s_i\le1/a\) at the positive witness \(i\). Assign a root identifying the seed cop supplying zero reach. It has an actual walk of length \(2P\) to \(i\): \(P\) to the zero end, one target edge, then \(P-1\) to the interior witness. Each two-partial edge gives \(s_i+s_j\le1+1/a\), equivalently the two directed implications
\[
\bar j\to i,\qquad \bar i\to j,
\]
each allowing its offset to increase by at most \(1/a\). In the forward direction the actual walk for an implication begins by traversing the entire carrier from its source label to its conjugate, then follows the witness route through the target edge to the other witness. It has length \(2P\).

Propagate the demand to round to offset zero from every source through these implications. If no pair \(i,\bar i\) is reached, round reached labels to 0, their conjugates to 1, and others to \(1/2\). This produces a genuine cop placement. The mixed reaches are now full from their positive witness; in a two-partial pair, any 1 offset forces the other to zero, so the new offsets sum to at most one. All edges are covered. Thus a false positive requires a propagation conflict.

### 2. First conflict and cancellation

Process the reachability search with one parent per discovered label, roots being seed cops. Stop on first discovering a label whose conjugate was already discovered (including during source initialization). Let the two tree paths to this conflicting pair have lengths \(\ell_1,\ell_2\) in formal arcs, including the source arcs from roots. The original mesh offsets at the terminal labels sum to one and are at most \(\ell_1/a,\ell_2/a\), respectively, so
\[
a\le\ell_1+\ell_2 .
\]
Every discovered interior cop has at most one label represented, except the conflicting cop. If \(I\) is the number of interior cops in the initial roster, the two paths together therefore contain at most \(I+1\) distinct interior labels.

If the roots are distinct seed cops, the paths are disjoint in labels and \(\ell_1+\ell_2\le I+1\le k-1\), a contradiction. Thus both paths have the same root and a common prefix of length \(h\), possibly zero. Their union contains \(\ell_1+\ell_2-h\le I+1\le k\) interior labels, so \(h\ge a-k\). Delete the common prefix and close the two projected tails by the unit carrier of the conflicting cop. The resulting odd closed walk has length
\[
2P(\ell_1+\ell_2-2h)+1\le 2P(2k-a)+1.
\]
If \(a>k\), the common ancestor is interior since \(h\ge1\). If both tails are nonempty, both start with the same carrier traversal; delete that pair of copies. If one tail is empty, the other starts with the carrier traversal of that ancestor and returns to its conjugate, so its first traversal cancels the closing carrier cyclically. Either way there is an odd closed walk shorter by two. Every odd closed walk contains an odd simple cycle no longer than itself, proving the listed upper bounds.

### 3. Free-start extremal examples

At \(a=k\), take the cycle of length \(2Pk+1\). The metric cover fails by total arc length; in the mesh, \(k\) successive blocks of size \(2Pa+1\) cover exactly the entire vertex set. Its odd girth is \(2Pk+1\).

For \(k<a<2k\), set \(j=2k-a\), \(s=k-j\), and assume \(C=2Pj-1\ge3\). At a hub attach \(k+1\) pendant paths of length \(P\), and a separate stem of length \(L=2Ps+1\) whose far junction carries a cycle of length \(C\). The odd girth is exactly \(C\). Any continuous cover by \(k\) cops forces a cop to the hub, since two of the \(k+1\) leaves must share a cop and the hub is their only common radius-\(P\) point.

If \(j\) or more cops are on the closed cycle, at most \(s-1\) other cops besides the hub remain. Project starts onto the stem; the gap between consecutive projections must be at most \(2P\) to cover the stem. At most \(s\) gaps from hub to junction contradict \(L=2Ps+1\). If exactly \(j-1\) cops are on the cycle, the prefix of exterior centers has at most \(s\) gaps, so reaches at most stem coordinate \(2Ps\). Their combined cycle coverage is a single arc of length at most \(2(P-1)\) around the junction. The \(j-1\) cycle cops add at most \(2P(j-1)\) total length, still less than \(C\). Finally with at most \(j-2\) cycle cops, the outside cops contribute at most \(2P\) total cycle length because all enter through the same junction. The combined length is again too small. These bounds allow shared, anywhere placements.

For the mesh win, keep the hub cop and start \(s\) stem cops at coordinates \(i(2P+1/a)\), \(1\le i\le s\). There is no uncovered mesh vertex between their radius intervals. They reach distance \(P-1+s/a\) into the cycle from the junction, covering \(2a(P-1)+2s+1\) cycle vertices in one block. The vertices still uncovered form a consecutive block of size
\[
a(2Pj-1)-[2a(P-1)+2s+1]=(j-1)(2aP+1),
\]
since \(a=2s+j\). Allocate the \(j-1\) remaining cops at the centers of consecutive blocks of length \(2aP+1\); if \(j=1\) the residual block is empty. This proves sharpness.

### Scope and prior art

This is a first-turn result. With \(P=Tp\), the [high-girth deadline equivalence](https://github.com/1337isnot1337/solved-conjectures/blob/5e7ca9d506961b89a70dc32f82f5218ffb7ee48d/research/meyniel-high-girth-deadline-mesh.md) transfers the upper bound to the \(T\)-turn game when ordinary girth exceeds \((4T-2)p\). The cycle at \(a=k\) meets that additional condition when \(k\ge2\), so that cutoff is sharp for the deadline as well. Sharpness at larger factors under the additional deadline girth condition is not asserted.

The underlying unit-edge facility covering model is classical; see [Hartmann, Lendl and Woeginger](https://link.springer.com/article/10.1007/s10107-021-01646-x). This certificate uses the first propagation conflict and cancellation, not a new facility covering definition. Targeted searches did not establish priority. [Erde v2](https://arxiv.org/abs/2611.36721v2) gives the weak conjecture, not the general square-root bound. Self-audited, no independent review or main publication.
