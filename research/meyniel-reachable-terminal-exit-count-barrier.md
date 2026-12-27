# A cube-root limit even after excluding unreachable cop positions

Meyniel research checkpoint, 2026-12-27. Ordinary visible endpoint pursuit on \(H^p\). This is a bound on a specific lower-bound method when the induced terminal graph is triangle-free, **not** an upper bound on cop number. Self-audited, without independent review, formal verification, or priority claim.

## Reachable exit-count hypothesis

Let \(R\) be a set of \(n\) terminal vertices in an \(N\)-vertex host \(H\), and set \(F=H^p[R]\), with minimum degree \(d\ge1\). Assume \(F\) is triangle-free, \(p\ge2\), and that for an integer \(B\ge1\):
\[
  |N_F(x)\cap B_H(v,p)|\le B
  \quad\text{whenever }x\in R
  \text{ and } B_H(v,p)\not\subseteq B_H(x,p).
  \tag{R}
\]
Here balls are closed and \(N_F(x)\) is open. This checks exactly those cop posts \(v\) reachable by a single move from some position not threatening \(x\): the prior position is in \(B_H(v,p)\setminus B_H(x,p)\). By contrast the [earlier uniform bound](https://github.com/1337isnot1337/solved-conjectures/blob/cbbf47fc2b3d59213302ddca47a91b7294065129/research/meyniel-cube-root-barrier-terminal-exit-count.md) checked all posts except \(x\). With a separate safe initialization, (R) again certifies evasion from fewer than \(d/B\) cops by the union bound after every cop turn.

Put \(r=\lfloor p/2\rfloor\) and \(\lambda_p=r-\lceil p/3\rceil+1\). Then
\[
 n\ge 1+d+\frac{d(d-1)}B,\qquad
 N-n\ge\frac{\lambda_p\, n(d-1)}{2(2B+1)}.
\]
In particular \(\lceil d/B\rceil\le 2+(72N/p)^{1/3}\). For \(d\ge2\) the displayed bounds give \(N=\Omega(p d^3/B^2)\). The earlier projective-plane construction matches the order in \(N,p\) for \(B=1\).

## Proof

**Terminal volume.** For nonadjacent terminals \(x,y\), the cop post \(y\) is deemed reachable since it can stay put without having threatened \(x\). By (R) they have at most \(B\) common terminal neighbors. Adjacent terminals have none because \(F\) is triangle-free. Two-step terminal walks from \(x\) to terminals other than \(x\) thus give at least \(d(d-1)\) walks with at most \(B\) per destination, all outside the closed terminal neighborhood of \(x\). This gives the first bound.

**Central charges.** Call an edge short if its base distance is at most \(r\). Each terminal has at most one short neighbor: two such neighbors would be powered-adjacent via that terminal and give a triangle. So at least \(n(d-1)/2\) terminal edges have base lengths \(m>r\). Fix a shortest base path for each of them. Give an edge a charge at every vertex of the path within \(r\) of both endpoints. There are \(\max(0,2r-m+1)\) such vertices, all interior. At any vertex \(v\) the terminals at distance at most \(r\) form a clique, so there are at most two of them. Thus \(v\) receives at most one central charge (each terminal edge uses just one path).

**Paired charges.** For each fixed path of length \(m>r\), and every integer \(k\) from \(\lceil p/3\rceil\) through \(\lfloor(m-1)/2\rfloor\), put one request at each of its two vertices at distance \(k\) from the nearer endpoint. We must assign one charge to either of these two requesting sites. A request at \(v\) with nearer terminal \(x\) is *light* if at most \(B\) different edges place requests at \(v\) with nearer endpoint \(x\); otherwise it is heavy. These are counts of distinct far endpoints: the global requests for a fixed \(v,x\) all have \(k=d_H(v,x)\), since the paths are shortest. For a heavy site \(v\), (R) implies \(B_H(v,p)\subseteq B_H(x,p)\).

For a pair corresponding to the edge \(xy\), call the sites \(v,w\) on the \(x,y\) sides respectively. If both were heavy, use another edge \(yz\) whose request at \(w\) also has nearer endpoint \(y\), with \(z\ne x\). This gives \(d_H(w,z)\le p-k\); moreover \(d_H(v,w)\le m-2k\le p-2k\). Hence \(d_H(v,z)\le2p-3k\le p\). The edges \(xy,yz\) and triangle-freeness imply \(z\notin B_H(x,p)\), contradicting that the heavy post \(v\) is dominated in the power by \(x\). So at least one site is light; charge it. Each site has at most two possible nearer endpoints because these are in its radius-\(r\) terminal clique, and at most \(B\) charges for each. Including the central charge, its capacity is at most \(2B+1\).

Each considered edge obtains at least \(\lambda_p\) charges. Indeed the number is
\[
 \max(0,2r-m+1)+
 \max(0,\lfloor(m-1)/2\rfloor-\lceil p/3\rceil+1).
\]
On integers \(r<m\le p\), the first summand decreases by one whenever it changes, and the second can gain at most one per step. The first never has a flat step in this range (it can hit zero at \(m=p\) when \(p\) is odd). The sum is therefore minimized at \(m=p\), where it is \(\lambda_p\) for either parity. No shortest route representing a terminal edge can contain another terminal in its interior, as that would form a powered triangle. Thus all the charges are on the \(N-n\) nonterminals, proving the second bound.

For \(t=d/B\ge1\), \(n\ge Bt(t-1)\) and \(d-1\ge B(t-1)\). Using \(2(2B+1)\le6B\) and \(\lambda_p\ge(p-1)/6\ge p/12\) yields \(N\ge (p/72)(t-1)^3\). The case \(t<1\) is trivial for the asserted roster cap.

## The relaxation is strict

At jump two, use terminals \(x,y,z\); connect \(x\) to \(y,z\) by two two-edge arms with interior vertices \(u,w\). Add \(v\) adjacent to \(u,w\) and a pendant three-edge path at \(x\). Then \(F\) is the two-edge star with center \(x\). Cop post \(v\) threatens both exits of \(x\), but its entire two-ball is in \(B_H(x,2)\), so it cannot be reached from a safe prior position against \(x\). Every other post distinct from \(x\) threatens at most one of \(y,z\); the other terminals each have only one exit. Hence (R) holds with \(B=1\) although the earlier all-post bound does not.

## Audit and limitations

BFS and a direct charge implementation checked 46,882 triangle-free induced terminal instances on all labeled hosts through five vertices and jumps 2 through 6, including 11,398 assigned charges. Those checks are supplementary to the proof.

[Aigner and Fromme](https://doi.org/10.1016/0166-218X(84)90073-8) are the source of the neighbor-count method; the closed-neighborhood containment is the usual dominance relation in [Nowakowski and Winkler](https://www.sciencedirect.com/science/article/pii/0012365X83901607). The earlier [consecutive-power family](https://github.com/1337isnot1337/solved-conjectures/blob/8a5b5c0345fb4e670fb0056cf7c3a9a1728481f1/research/meyniel-every-jump-cop-number-cliff.md) supplies sharpness in order for \(B=1\). [Erde v2](https://arxiv.org/abs/2611.36721) concerns weak Meyniel. This argument neither handles terminal triangles under the reachability relaxation nor rules out a stronger dynamic evasion strategy. The targeted source review is not an exhaustive priority check.
