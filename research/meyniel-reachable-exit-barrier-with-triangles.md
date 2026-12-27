# The reachable-exit cube-root limit also holds with triangles

Meyniel research checkpoint, 2026-12-27. This is a bound on a counting certificate for ordinary endpoint pursuit, not a cop-number upper bound. Self-audited only; no independent review, formal verification, or priority claim.

## Statement

Let \(H\) be connected on \(N\) vertices with \(p\ge2\), and let its power \(G=H^p\) have **no universal vertex**. Let \(R\) be a terminal set of size \(n\) with induced graph \(F=G[R]\) of minimum degree \(d\ge1\). Write \(N_G[v]\) for a closed neighborhood, \(N_F(x)\) for an open terminal neighborhood. Suppose for an integer \(B\ge1\):
\[
 \tag{R}
 |N_F(x)\cap N_G[v]|\le B
 \quad\text{if }x\in R\text{ and }N_G[v]\not\subseteq N_G[x].
\]
Thus a cop position is tested only if it can be reached in one move from a site not threatening \(x\). The absence of universal vertices is necessary for the separate safe-initialization step against even one cop. Set \(r=\lfloor p/2\rfloor\) and \(\lambda_p=r-\lceil p/3\rceil+1\). Even if \(F\) has triangles,
\[
 n\ge 1+\frac{d(d-B-1)}B,\qquad
 N\ge \frac{\lambda_p\,n\,\max(0,d-2B)}{3B(B+1)}.
\]
In particular \(\lceil d/B\rceil\le 3+(72N/p)^{1/3}\). This removes the triangle-free assumption in the [previous reachability bound](https://github.com/1337isnot1337/solved-conjectures/blob/7d699f330d3feda5c1095b57b7ae3df74fe24022/research/meyniel-reachable-terminal-exit-count-barrier.md).

## Two consequences of reachability

1. **Every terminal clique has size at most \(B+1\).** Otherwise take a clique \(C\) of size at least \(B+2\). Let \(Q\) consist of all vertices \(v\) of \(G\) whose closed neighborhoods contain \(C\); it includes \(C\). At \(v\in Q\), all \(|C|-1>B\) exits in \(C\setminus\{x\}\) are threatened for every \(x\in C\). By (R), \(N_G[v]\subseteq N_G[x]\) for all \(x\in C\). Hence every neighbor of \(v\) also belongs to \(Q\), by symmetry of adjacency. Connectedness forces \(Q=V(G)\), making all of \(C\) universal, a contradiction.
2. **Large adjacent overlaps force true twins.** Say two terminals are true twins if their closed neighborhoods in the **ambient power** are equal. For adjacent \(x,y\) the values \(|N_F(x)\cap N_G[y]|\) and \(|N_F(y)\cap N_G[x]|\) are equal, since each counts their common neighbors plus the other endpoint. If this value exceeds \(B\), (R) forces the two neighborhood containments, hence true twins. For nonadjacent terminals the reachable cop post \(y\) can simply stay put, so they have at most \(B\) common terminal neighbors.

A true-twin class is a terminal clique and has at most \(B+1\) members. Fix a terminal of degree \(d\). Two-step walks from it to distinct other terminals number at least \(d(d-1)\). Apart from at most \(B\) twin destinations, each destination accounts for at most \(B\) walks; each twin destination accounts for at most \(d\). Hence \(d(d-1)\le B(n-1)+Bd\), giving the first inequality.

## Charge routes only between different twin classes

Call a terminal edge short if its base length is at most \(r\). The short neighbors of any terminal, together with it, form a clique via paths of length at most \(2r\le p\), so there are at most \(nB/2\) short edges. There are also at most \(nB/2\) edges within twin classes, leaving at least \(n(d-2B)/2\) edges that are neither short nor within a twin class. Choose a shortest host route for each such edge, of length \(m>r\).

A **central charge** goes to each site of the route within distance \(r\) of both endpoints. For a fixed site, all possible endpoints of these charges form a clique of size at most \(B+1\), so its capacity is at most \(\binom{B+1}{2}\).

For each integer \(k\) with \(\lceil p/3\rceil\le k\le\lfloor(m-1)/2\rfloor\), also make one **paired charge** to one of the two sites \(v,w\) of the route at distance \(k\) from its respective nearer terminal \(x,y\). Count a site as heavy for a specified nearer terminal if more than \(B\) different edges make requests with that terminal there. Such a site satisfies \(N_G[v]\subseteq N_G[x]\) by (R): all request far endpoints are distinct exits of \(x\), within \(p\) of \(v\). The distance to the nearer terminal at a specified site equals \(k\), so the heavy count is across distinct edges, not duplicate requests for different \(k\).

If **both** sites were heavy, let \(z\) run over the more than \(B\) far terminals of the requests at \(w\) with nearer endpoint \(y\). Each satisfies \(d_H(w,z)\le p-k\). Consequently
\[
 d_H(v,z)\le (m-2k)+(p-k)\le 2p-3k\le p.
\]
Since \(v\) is dominated by \(x\), all these terminals lie in \(N_G[x]\cap N_F(y)\). But the adjacent vertices \(x,y\) would then be true twins by consequence 2, and such edges were excluded. Thus one of \(v,w\) is light; charge it. A site has at most \(B+1\) possible nearer endpoints (a radius-\(r\) terminal clique) and at most \(B\) charges per light endpoint. Total capacity including central charges is therefore at most \(3B(B+1)/2\) per site. Unlike in the triangle-free case the interior sites can themselves be terminals, so we use all \(N\) sites.

The number of charges per counted edge is
\[
 \max(0,2r-m+1)+
 \max(0,\lfloor(m-1)/2\rfloor-\lceil p/3\rceil+1),
\]
which is at least \(\lambda_p\): it is nonincreasing for integer \(r<m\le p\) and equals \(\lambda_p\) at \(m=p\). Counting total charges proves the second inequality. For \(t=d/B>2\), \(n\ge Bt(t-2)\) since \(B\ge1\); hence
\[
 N\ge \frac{\lambda_p}{6}t(t-2)^2
   \ge \frac p{72}(t-2)^3.
\]
The ceiling bound also holds for \(t\le2\).

## Scope, tightness, and audit

The bound matches the earlier [rapid-drop family](https://github.com/1337isnot1337/solved-conjectures/blob/8a5b5c0345fb4e670fb0056cf7c3a9a1728481f1/research/meyniel-every-jump-cop-number-cliff.md) in order for \(B=1\). There are also triangle-rich terminal examples of the same order: replace each seed terminal of that host by a fixed number \(a\ge2\) of independent copies with identical base neighbors. Projecting a clone to its original vertex preserves distances between distinct original sites and distinct copies are at distance two. Thus the copies are ambient true twins in the power, the induced terminal minimum degree becomes \(a(q+2)-1\), and \(N=\Theta(pq^3)\) for fixed \(a\). Any cop at a copy of the robber's terminal is unreachable from a safe prior position. At other posts, the earlier one-exit bound for original terminals gives at most \(a\) threatened exits in other classes plus at most \(a-1\) within the current class. Hence (R) holds with \(B=2a-1\). The host still has no universal vertex, as its projection onto the original host also preserves powered neighborhoods across distinct sites. The all-post condition in the earlier note would instead count the other copy of the robber site and incur the full terminal degree.

BFS and direct charging cross-checked 21,940 eligible terminal instances on connected hosts through six vertices plus sampled larger graphs, including 84,990 charges. Twelve projective clone hosts were also checked, over \(q=2,3\), \(p=2,3,4\), and \(a=2,3\), including cases with \(d>2B\).

[Aigner and Fromme](https://doi.org/10.1016/0166-218X(84)90073-8) give the classical neighbor count; [Nowakowski and Winkler](https://www.sciencedirect.com/science/article/pii/0012365X83901607) give the closed-neighborhood domination framework. [Erde v2](https://arxiv.org/abs/2611.36721) gives the weak Meyniel bound, not the universal square-root bound. The new conclusion is a barrier for the reachability-aware exit-count invariant, not a statement that every terminal-only evasion strategy is limited to cube-root order. This targeted review does not establish exhaustive priority.
