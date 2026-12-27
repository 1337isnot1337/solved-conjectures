# Meyniel’s conjecture

## Research checkpoint: full matched-refinement monotonicity

For a finite connected simple graph \(J\), let \(S_aJ\) replace every edge by an \(a\)-edge path. Fix a positive integer jump parameter \(p\), and write \(X_a=(S_aJ)^{ap}\). Use visible equal-speed endpoint play with stays. This is a theorem about a graph family, **not** a solution of Meyniel’s conjecture. Self-audited; independent review and priority are not established.

**Theorem.** For all positive integers \(a\le b\), \(c(X_a)\le c(X_b)\). More strongly, a \(k\)-cop strategy on \(X_b\) that wins by turn \(T\) induces one on \(X_a\) winning by the same turn, with projected starting vertices. Together with the earlier one-extra-cop bound, either every \(X_a\) has cop number \(c(J^p)\), or there is a single threshold after which all have cop number \(c(J^p)+1\). There cannot be different eventual values for the two parities.

The only case not handled in the [preceding checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/b059aa36790abcb353eb6177012252a11c2a38a2/research/meyniel-matched-refinement-parity.md) is **even \(a\), odd \(b>a\)** with no static midpoint-splitting section. Here is a strategy transfer that does not require such a section.

### 1. A projection that lifts moves from every preimage

Normalize seed edges to unit length. Denote the coordinate grid by \(A_a=\{0,1/a,\ldots,1\}\). Choose a nondecreasing surjection \(h:A_b\to A_a\) satisfying \(h(1-s)=1-h(s)\), mapping 0 and 1 to themselves and interior samples to interior samples. It exists: map the first \(a/2-1\) positive samples on the lower half in order to the first \(a/2-1\) positive coarse samples; map the remaining lower-half samples to \(1/2\), and reflect. There is at least one such remaining sample since \(b\ge a+1\). Apply \(h\) on each edge and fix all seed vertices.

For distinct edges, a move between interior samples exists exactly if some endpoint pair has offsets \(s,t\) and seed distance \(D\) with \(D+s+t\le p\). This follows by decomposing a shortest route at its first and last seed vertices; conversely a pair gives a walk of that length. Since the offsets are in \((0,1)\) and \(p,D\) are integers, the test is unconditional for \(D\le p-2\), impossible for \(D\ge p\), and is \(t\le1-s\) for \(D=p-1\). The weak test is preserved by the monotonicity and symmetry of \(h\). On one edge all samples are adjacent. For a seed vertex and an interior sample, a candidate route succeeds exactly when the seed distance to the chosen endpoint is at most \(p-1\), independent of the particular interior sample. Two seed vertices have the same adjacency at both grids. Thus \(h:X_b\to X_a\) preserves moves.

For the lifting assertion, fix any current fine vertex \(x\) and any legal coarse move from \(h(x)\) to \(y\). In the nontrivial distinct-edge case, choose a witness pair for the coarse adjacency and let \(s\) be the current **fine** offset of \(x\) from its witness endpoint. If \(D=p-1\), the target coarse offset satisfies \(t_c\le 1-h(s)=h(1-s)\). If strict, **every** preimage of \(t_c\) is below \(1-s\), by monotonicity. At equality simply use fine offset \(1-s\), which is a valid grid sample with image \(t_c\). If \(D\le p-2\), any preimage works. The same-edge and seed-vertex cases lift by the preceding observations and surjectivity. This includes stays. In particular no single target preimage need work for all incoming moves.

### 2. Transfer the game

Play a virtual fine game, projecting the chosen virtual cop starts and each subsequent virtual cop move. After each real robber move lift it from the current virtual robber position as above, choosing any preimage at initial placement. A virtual capture projects to a real capture; coincidence earlier in the coarse game only helps the cops. Virtual play is legal on both players’ turns and yields the same deadline bound. No static copy of the coarse robber’s entire move graph is required. For equal parities, use the preceding retraction comparison, which also preserves deadlines; for odd \(a\), even \(b\), use the preceding online cop projection against a fixed embedded robber, which likewise projects capture without extra turns. For ordinary cop numbers take the winning roster; finite winning games have a finite worst-case deadline, or the transfer works directly without specifying one.

### Audit and limits

Exhaustive regression over 771 connected labeled seeds on two to five vertices, jumps 1–4, and six even-to-odd factor pairs: 19,735,264 projection checks and 8,056,850 lift checks on the selected sample set, with no failures. The proof above additionally handles every fine preimage.

- Choosing the reflected fine offset at equality works for every current cop/robber projection fiber, not just the closest samples to the center. Weak inequalities and stays are essential.
- For example, \(p=1\) and a seed having more edges than vertices forbid the previous one-side-per-midpoint section: at each vertex at most one incident edge may favor its other endpoint. The online lift still works, so that obstruction is not a parity obstruction to cop number.
- This comparison holds along the family with \(p\) fixed and jump \(ap\). It is not a comparison of exponents in powers of one fixed graph or of arbitrary speed ratios. It gives no upper bound for the first factor needing an extra cop, if any.

### Prior art and publication status

[Jackson, Olsen, Sweatt, Trang and Yuan](https://sites.cos.unt.edu/~ntrang/CopsandRobbers_92922.pdf) prove eventual stability for ordinary unit-speed unpowered subdivisions. Their result is related but holds the jump fixed while the subdivisions grow. [Previous matched-refinement sandwich](https://github.com/1337isnot1337/solved-conjectures/blob/908f808901fa39d1a9b43833a929d5e83154f296/research/meyniel-power-preserving-metric-refinement.md) provides the two possible values here. Targeted source searches are not proof of priority. [Frankl](https://www.renyi.hu/~pfrankl/1987-2.pdf) is the attribution anchor; [Erde v2](https://arxiv.org/abs/2611.36721v2) reports the weak \(O(n^{3/4}\log n)\) bound, not a solution of the square-root conjecture. Independent review and required main-publication validation were not performed.
