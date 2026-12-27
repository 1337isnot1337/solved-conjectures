# A sharp central-post bound for full-defect corridor systems

Meyniel research, 27 December 2026 UTC. Start with a path \(P\). Add an arbitrary nonempty family of private positive-length corridors, each joining two distinct vertices of \(P\) and otherwise disjoint from the path and from all other corridors. Suppose \(P\) has additive defect at most \(\delta\ge1\) in the resulting graph, and that every corridor saves exactly \(\delta\) edges against its endpoint interval on \(P\). The corridors may have different lengths; let \(m\) be their maximum length.

Let the core consist of the corridors and the path between their extreme endpoint coordinates. Its radius is at most \(Q=m+\lfloor\delta/2\rfloor\), with a specific central spine post. The whole graph, also allowing arbitrary pendant trees attached at single vertices, is cop-win in every power \(p\ge Q\). This is sharp uniformly in \(m,\delta\): the one-corridor example has cop number two at power \(Q-1\) whenever \(Q\ge2\). For the odd-defect setting \(m=2r+1,\ \delta=2k+1\), the bound is \(Q=2r+k+1\le3r+k\), even with arbitrarily many distinct critical left coordinates. This addresses a corridor model, not general graphs with an \(r\)-dominating path or the full Meyniel conjecture.

## Common overlap

Write \([a_i,b_i]\) for corridor \(i\)'s endpoint interval and \(\ell_i\) for its length. Thus \(b_i-a_i=\ell_i+\delta\). Take two intervals with \(a_i\le a_j\). If \(b_i\le b_j\), joining the corridors from left to right via the path between \(b_i\) and \(a_j\) gives a walk from \(a_i\) to \(b_j\) of length
\[
 b_j-a_i-2\delta+2\max(0,b_i-a_j).
\]
The global path defect forbids a saving above \(\delta\), so the overlap has size at least \(\lceil\delta/2\rceil\). If \(b_i>b_j\), the second interval is nested in the first and its whole length \(\ell_j+\delta\) exceeds this overlap requirement. In particular, writing \(A=\min_i a_i,\ B=\max_i a_i,\ E=\max_i b_i\), every interval contains \([B,B+\lceil\delta/2\rceil]\), including the one starting at \(A\). This generalizes the [equal-length critical interval bound](https://github.com/1337isnot1337/solved-conjectures/blob/9eec001d7cecc2d6a64abd653f570ddc916626f2/research/meyniel-critical-shortcut-cluster-extremal.md) to variable corridor lengths. It gives
\[
 B-A\le m+\delta-\lceil\delta/2\rceil=Q.
\]

## Covering the core

Place a single cop at the path coordinate \(B\). Every path vertex from \(A\) to \(B\) is within \(Q\) by path travel. For a path coordinate \(y\in[B,E]\), pick a corridor ending at \(E\), starting at \(a_i\). Direct path travel costs \(y-B\). The route via \(a_i\), the corridor, and backward from \(E\) costs \((B-a_i)+\ell_i+(E-y)\). Their sum is \(E-a_i+\ell_i=2\ell_i+\delta\), so one integer cost is at most \(\ell_i+\lfloor\delta/2\rfloor\le Q\). A vertex on corridor \(i\) at offset \(z\) from \(a_i\) can also be approached via either endpoint of that corridor. The two route lengths are \(B-a_i+z\) and \(b_i-B+\ell_i-z\), again summing to \(2\ell_i+\delta\). This covers every corridor. The routes remain inside the core. As a consequence one post catches any robber in the core on the first turn of the power game.

The same post argument allows surplus corridors inside the core whose endpoint intervals contain \(B\) and whose length plus interval span is at most \(2Q+1\). Such corridors cannot invalidate existing distance bounds. This add-on does not cover arbitrary surplus chords or arbitrary attachments at multiple vertices.

## Pendant tails, trees, and sharpness

To recover the full graph, the unused path tails are pendant paths attached at the extreme core coordinates. More generally remove vertices of pendant trees one leaf at a time. When deleting a leaf \(v\) of the current base graph with neighbor \(u\), its closed \(p\)-neighborhood in the power is contained in \(u\)'s closed \(p\)-neighborhood: for a third vertex every route out of \(v\) starts with \(vu\). Deleting \(v\) does not alter distances between remaining vertices, so each deletion is a valid fold of the current graph power. By the classical cop-win dismantling characterization, if the final induced core power is cop-win then the original graph power was cop-win too. This addresses eventual capture; an arbitrarily long pendant tail need not be caught on the first turn.

For sharpness take a path of length \(m+\delta\) and a private return corridor of length \(m\), so their union is the cycle of length \(2m+\delta\). The path has defect exactly \(\delta\), since its endpoints save \(\delta\) and no excursion can save more. The power with exponent \(Q-1\), when positive, has no dominated vertices: its closed neighborhoods have the same cardinality and are distinct cyclic intervals of size \(2Q-1<2m+\delta\). Therefore it is not cop-win. It needs only two cops: the original cycle is a union of two paths, or directly hold one post while the other advances one vertex per turn along the survivor's side of the cycle. For a precise direct argument put both at one position. The two threatened balls are intervals of graph radius \(p=Q-1\) around the two posts; while the moving post is at most \(2p+1\) ahead of the stationary one, their union is a consecutive guarded arc. A safe robber cannot cross it in one length-\(p\) jump (even the initial ball has \(2p+1\) vertices), and when the moving post is at most two edges ahead the union already covers an original cycle of length at most \(2p+3\). If one edge already suffices, stop there. Capture is at the next cop turn once the union covers the cycle. For \(Q=1\) there is no positive power below the bound, so the threshold is immediate.

## Sources and status

This proof uses the classical dismantling criterion for cop-win graphs; see [Nowakowski–Winkler](https://doi.org/10.1016/0012-365X(83)90007-8). The cluster argument extends the earlier campaign proof. For the original ordinary pursuit and the universal conjecture compare [Frankl](https://www.renyi.hu/~pfrankl/1987-2.pdf) and [Erde v2](https://arxiv.org/html/2611.36721v2), which concerns the weak conjecture. The source check did not establish priority. Self-audited directly in Dot; no independent mathematical review, formal verification or hosted publication PR.
