# Meyniel’s conjecture

## Research checkpoint: exact odd-girth law for continuous first-turn radius gaps

Fix \(k\ge2\), integer radius \(P\ge1\), and a lower bound \(g_0\ge3\) on odd girth of finite connected simple unit-edge seeds; bipartite graphs have odd girth infinity. Write \(R_k(J)\) for the optimal metric covering radius, equivalently the first-turn jump needed with free starts. Among such graphs having \(R_k(J)>P\), the **smallest positive excess** is as follows:

- If \(g_0\le 2Pk-1\), take the least \(j\in\{1,\ldots,k\}\) with \(2Pj-1\ge g_0\). The optimum excess is \(1/[2(2k-j+1)]\).
- If \(g_0>2Pk-1\), the optimum excess is \(1/(2k)\).

This recovers the sharp unrestricted and bipartite gaps and supplies the intermediate odd-girth classes. It does not give a general unlimited-play bound or a resolution of Meyniel.

### 1. Mesh transfer and all but one boundary

If a metric radius \(P+\epsilon\) cover exists with \(\epsilon<1/(2a)\), round each center to a nearest point of the factor-\(a\) mesh on its own carrier. Each distance increases by at most \(1/(2a)\). For every mesh vertex some rounded center is now at distance strictly less than \(P+1/a\); lattice distances are multiples of \(1/a\), so it is covered at radius \(P\). If no metric cover at \(P\) exists, this is a mesh false positive.

In the first case, put \(a=2k-j+1>k\). The [sharp odd-girth mesh theorem](https://github.com/1337isnot1337/solved-conjectures/blob/5ce9ecdedbc5fa8a4a98b0a15e62cc894258de17/research/meyniel-sharp-odd-girth-mesh-errors.md) rules out a false positive: if \(a<2k\) its odd girth would be at most \(2P(j-1)-1<g_0\), and if \(a=2k\) no false positive exists. Therefore \(\epsilon\ge1/(2a)\). If \(g_0>2Pk+1\), use \(a=k\) and the same theorem. The only case left is actual odd girth **exactly** \(2Pk+1\).

### 2. Equality in the factor-\(k\) obstruction

Suppose \(g=2Pk+1\) and a metric radius \(R=P+\epsilon\) cover existed with \(\epsilon<1/(2k)\), but none at \(P\). Round to the factor-\(k\) mesh as above. In the earlier first-conflict proof the odd walk has length at most \(2Pk+1\); its common-prefix length must be zero and the two formal forcing paths have total length \(k\), or the produced odd walk would be shorter than \(g\). There are exactly \(k-1\) interior mesh cops and one seed mesh cop: the two paths use \(k\) distinct interior labels, including the two labels of the conflicting cop. The walk is an actual simple \(g\)-cycle (a repeated vertex would yield a shorter odd closed subwalk). It contains the root seed center and **all** interior carriers: each nonterminal interior label begins an implication that first crosses its carrier, and the terminal conjugate labels supply the carrier that closes the walk. Thus the original cover had \(k-1\) centers on this cycle and one center at distance \(s\le1/(2k)\) from its root vertex \(v\) along some incident edge.

A shortest odd cycle is isometric. For two seed vertices of the cycle, a path shorter than both arcs would concatenate with one of the two arcs to form a shorter odd closed walk. The same metric comparison extends to edge-interior points by using the endpoints where a purported shortcut leaves and reenters. Therefore each center on the cycle covers arc length at most \(2R\).

We show the last center, \(x\), also covers at most \(2R\) of this cycle. If \(x\) lies on it this is immediate. Otherwise let \(w\) be the other endpoint of its carrier \(vw\). Any cycle point it covers has cycle distance from \(v\) at most \(R+s<P+1/2\). View those points on the two short directed sides of \(v\); the ranges do not overlap away from \(v\), since \(g\ge4P+1\). A point at directed distance \(t>R-s\) on one side can only be reached via \(w\). It satisfies
\[
P-1<t<P+1,\qquad d(w,z)\le R-1+s<P .
\]
Let \(u\) be the vertex at directed distance \(P\) on this side. If \(t\ge P\), the approach from \(w\) must enter the target edge through \(u\), not the vertex at \(P+1\), whose distance from \(w\) is at least \(P\) by isometry and \(vw\). Thus \(d(w,u)\le P-1\). If \(t<P\) and the approach enters at \(u\), the same bound holds. If it enters from the preceding vertex at \(P-1\), the distance from \(w\) to that vertex must be at most \(P-2\): otherwise the total route to \(z\) is at least \(t>R-s>R-1+s\). Adding the last cycle edge again gives \(d(w,u)\le P-1\). The argument at \(t=P\) also follows directly from integrality.

If both sides extended beyond \(R-s\), the two vertices at directed distance \(P\) would be joinable via \(w\) by a walk of length exactly \(2(P-1)\) (use shortest walks; each distance is at least \(P-1\) by isometry via \(v\)). Joining this with the complementary cycle arc of length \(g-2P\) gives an odd closed walk of length \(g-2\), impossible. Hence one side is bounded by \(R-s\), the other by \(R+s\), proving the \(2R\) length bound. The original \(k\) centers can therefore cover at most \(2kR<2Pk+1=g\) of the cycle, a contradiction. This settles the boundary.

### 3. Attaining the gaps

For \(g_0\le2Pk-1\) use the preceding mesh theorem's forced-hub family with \(s_0=k-j\): attach \(k+1\) arms of length \(P\) and a separate stem of length \(2Ps_0+1\) at a hub, ending the stem on an odd cycle of length \(2Pj-1\). The previous continuous obstruction at radius \(P\) works also for \(s_0=0\): a hub cop is forced, at most \(j-1\) cops can stand on the cycle, and a radius-\(P\) external cover cannot fill the missing arc. The odd girth is exactly \(2Pj-1\).

At \(\epsilon=1/[2(2k-j+1)]\), put the first cop \(\epsilon\) into the stem, covering all arms, and the next \(s_0\) cops at successive spacings \(2(P+\epsilon)\). The last ball reaches \(P-1+2(s_0+1)\epsilon\) from the junction. The remaining cycle arc has length exactly \(2(j-1)(P+\epsilon)\) by the choice of \(\epsilon\), so \(j-1\) additional cop balls cover it (none if \(j=1\)). When \(g_0>2Pk-1\), a path of length \(2Pk+1\) attains excess \(1/(2k)\); it is bipartite and permitted even at infinite odd girth.

### Audit and attribution

The borderline argument uses the equality structure of the **mesh** propagation certificate at factor \(k\), not an assumption that every shortest odd cycle controls arbitrary off-cycle balls. Carrier-preserving rounding confines exactly one possible off-cycle center to the incident edge at the witness root. All claims concern endpoint capture on turn one. See [Hartmann, Lendl and Woeginger](https://link.springer.com/article/10.1007/s10107-021-01646-x) for the classical continuous facility-covering problem and the [earlier radius stability note](https://github.com/1337isnot1337/solved-conjectures/blob/b19b4dc4e9ada4a1fc92e5824350c38bbb69d0d3/research/meyniel-first-turn-radius-stability.md) for the unrestricted extremes. Priority not established by targeted searches. [Erde v2](https://arxiv.org/abs/2611.36721v2) is a weak-bound result. Self-audited only, with no independent review or main-publication validation.
