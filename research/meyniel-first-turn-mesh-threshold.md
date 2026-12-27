# Meyniel’s conjecture

## Research checkpoint: linear sampling for first-turn capture

Let \(J\) be a finite connected simple graph with unit-length edges. Fix integer jump \(p\ge1\), and play visible endpoint pursuit either on the full metric graph or on the mesh with \(a\) equal pieces per edge and jump \(ap\) in discrete units. A first-turn win by \(k\) cops means their starting \(p\)-balls cover the whole playing space.

**Result.** For every \(a\ge2k+2\), the discrete and continuous first-turn answers agree. A winning mesh placement can be converted to a continuous winner by rounding each cop to an old vertex or an edge midpoint. In the uniform worst case, no threshold below \(k+1\) suffices, even on cycles. This improves the preceding general deadline bound at \(T=1\), from \(4(k+1)\) to \(2k+2\), and gives the sharp order in \(k\). The optimal constant between the two bounds is not settled here.

### Upper bound

Suppose \(k\) mesh positions cover all mesh vertices. Form a set \(S\subset[0,1]\) consisting of 0, 1, and the two complementary endpoint offsets of each interior cop. It is symmetric under reflection, lies on the grid, and has at most \(2k+1\) consecutive gaps. Since \(a>2k+1\), some gap has width at least \(2/a\). Put cuts at the midpoint of that gap and its reflected gap. Define \(H\) on \(S\) by rounding to 0 below the cuts, to 1 above the cuts, and to \(1/2\) between them. If the cuts coincide, there are no middle points. The cuts are not in \(S\); \(H\) is monotone, fixes 0 and 1, and satisfies \(H(1-s)=1-H(s)\). Most importantly,
\[
s,t\in S,\quad s\le t+1/a\quad\Longrightarrow\quad H(s)\le H(t).
\]
A strict reversal would require \(s>t\) and a crossed cut, hence a full gap of width at least \(2/a\) between the two samples.

Keep each seed-vertex cop fixed and send every interior cop's coordinate \(s\) to \(H(s)\). Any seed vertex covered before rounding stays covered: a route from an interior cop uses a seed endpoint at offset \(s\in(0,1)\) and then an integer distance \(D\); if \(D+s\le p\), then \(D\le p-1\) and \(D+H(s)\le p\). If a target edge contained a cop (including at its endpoints), it remains wholly covered by that cop after rounding, since the length of the edge is one.

For every other target edge, the union of covered parts on the mesh came from initial segments from its two endpoints. Let their lengths in the metric graph be \(L,R\), each clipped to \([0,1]\) and using length zero when no cop reaches that endpoint. Indeed, an external cop can enter the edge only from an endpoint. The maximum at either end is \(0\), \(1\), or \(1-s\) for some cop's local endpoint offset \(s\): candidate reaches are clipped values of \(p-D-s\), with \(D\) integral. Thus \(L,R\) are in \(S\). Since their endpoints lie on the mesh and every mesh point was covered, the uncovered open gap between segments has width at most \(1/a\), i.e. \(1-R\le L+1/a\). After rounding, straight walks from the same witness endpoint show each end's reach is at least \(H(L)\) or \(H(R)\), respectively (a full segment remains full, and zero imposes nothing). The displayed implication gives \(H(1-R)\le H(L)\). By symmetry \(H(L)+H(R)\ge1\), so the entire edge is now covered. Seed vertices were separately checked to avoid assuming that a zero-length nominal segment covers an endpoint.

Conversely, round continuous covering offsets monotonically and symmetrically into an **even** mesh (preserve endpoints and the midpoint; ties reflected). The same endpoint-segment argument now uses \(1-R\le L\) with no slack and gives a mesh win. For an **odd** mesh with \(a\ge2k+2\), choose an even \(b\ge a\), round to the even mesh, then apply [deadline-preserving matched-refinement monotonicity](https://github.com/1337isnot1337/solved-conjectures/blob/78f92e42b070dbd5d1b402b00b29009b2ef2fd6c/research/meyniel-matched-refinement-monotonicity.md). Thus the equivalence holds at both parities.

### Lower bound

On \(J=C_{2pk+1}\), every continuous \(p\)-ball is an arc of length \(2p\). Their total length is at most \(2pk\), so \(k\) cops cannot win continuously in one turn. The mesh cycle has \(a(2pk+1)\) vertices, and a jump-\(ap\) ball contains \(2ap+1\) consecutive vertices. It can be covered by \(k\) such intervals exactly when \(a(2pk+1)\le k(2ap+1)\), namely \(a\le k\): partition the cycle into at most \(k\) consecutive blocks of length at most \(2ap+1\) and put a cop at a middle vertex of each. The two outcomes therefore differ on every factor up to \(k\).

### Scope and attribution

First-turn play is exactly the classical continuous facility-covering problem. The two-edge-end witness description and midpoint discretization are related to [Hartmann, Lendl and Woeginger, Continuous facility location on graphs](https://link.springer.com/article/10.1007/s10107-021-01646-x); no priority is claimed. The statement audited here is a bound for converting a *mesh* cover with gaps into an exact metric cover, with a cycle lower bound on the sampling scale. Compare the [preceding single-grid finite-deadline test](https://github.com/1337isnot1337/solved-conjectures/blob/9cf564b9e5c1214248b78013120f302b1b068180/research/meyniel-continuous-endpoint-deadline-grid.md). [Erde’s weak result](https://arxiv.org/abs/2611.36721v2) is not the general square-root conclusion.

The unlimited-play question is not settled by this argument. This is a self-audited research checkpoint only; no independent review, priority claim, or main publication.
