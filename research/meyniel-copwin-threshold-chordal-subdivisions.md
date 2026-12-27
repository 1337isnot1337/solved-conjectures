# The exact cop-win threshold for powers of subdivided chordal graphs

Meyniel research checkpoint, 2026-12-27. Ordinary equal-speed endpoint pursuit. This is a one-cop classification for a class, not a general Meyniel result. Self-audited only; no independent review, formal verification, or priority claim.

## General high-girth obstruction

Let \(H\) have minimum degree at least two and girth at least \(2p+2\). Then \(H^p\) has no dominated vertex (no corner). Indeed, for distinct \(x,y\) with \(1\le d_H(x,y)\le p\), take a shortest path from \(y\) to \(x\) and extend it without backtracking to length \(p+1\), using minimum degree two. This is a simple path because a repeat would create a cycle of length at most \(p+1\). Its endpoint \(z\) is at distance at most \(p+1-d_H(x,y)\le p\) from \(x\), but has distance \(p+1\) from \(y\): a shorter path of length at most \(p\) would create a cycle of length at most \(2p+1\) in the union. Thus \(y\) cannot dominate \(x\). If \(d_H(x,y)>p\) it cannot dominate \(x\) either.

In any connected graph, repeatedly deleting base leaves corresponds to valid corner folds in every power, since a leaf's neighbor dominates it and deletion preserves distances among survivors. Consequently a connected graph with girth at least \(2p+2\) has cop-win \(p\)-power exactly if it is a tree. This directly subsumes the specialized no-corner argument for matching jump and subdivision lengths in the [earlier checkpoint](https://github.com/1337isnot1337/solved-conjectures/blob/2b0be999ee9722f3c1b4aad8a4977b5ccf52b0c2/research/meyniel-uniform-subdivision-power-transfer.md).

## Chordal seeds

Let \(F\) be connected and chordal, and replace every seed edge by a private path of length \(L\ge2\) to get \(S_L(F)\). If \(F\) is a tree, all powers are cop-win. Otherwise \(F\) has a triangle (a shortest cycle is chordless), so the host girth is \(3L\). The first cop-win power is exactly
\[
 p_*=\left\lfloor 3L/2\right\rfloor.
\]
For \(p<p_*\) the high-girth obstruction just proved applies. For \(p\ge p_*\), induct along a perfect elimination ordering of the seed. Let \(x\) be a simplicial seed vertex, so its neighbors \(S\) form a clique. In the subdivided graph, remove \(x\) and the interiors of the corridors incident with it, keeping the rest \(R=S_L(F-x)\).

Every path between two sites of \(R\) that uses the removed piece has an excursion between portals in \(S\). Between distinct portals the excursion uses two full corridors, length \(2L\); the portals already have a length-\(L\) corridor in \(R\). An excursion returning to the same portal can just be discarded. Thus \(R\) is isometric, including at intermediate subdivision sites.

To dominate a removed vertex \(v\) in the ambient power, choose portal \(u\) as the incident corridor's other endpoint, or any portal if \(v=x\). For every portal \(w\), \(d_R(u,w)\le d_H(v,w)\): for \(w=u\) this is clear, and otherwise the left side is \(L\) and any route from \(v\) to \(w\) must at least traverse one full corridor after reaching \(x\) or \(u\). If \(v=x\), the portal distances are all \(L\). Any route from \(v\) into \(R\) enters first at a portal, so prefix replacement shows \(d_R(u,z)\le d_H(v,z)\) for \(z\in R\). For removed \(z\), the distance from \(u\) is at most \(L+\lfloor L/2\rfloor=p_*\): \(u\) is a terminal of the subdivided clique on \(\{x\}\cup S\) and can reach the nearer endpoint of any corridor there in at most \(L\). Hence every removed vertex is dominated by a retained portal. Delete all of them as folds, leaving exactly \(R^p\), and repeat. The last seed vertex wins.

The same obstruction and a radius observation also give the exact first cop-win power \(\lfloor gL/2\rfloor\) for a seed of finite odd girth \(g=2h+1\) with radius \(h\), or a bipartite seed of finite even girth \(g=2h\) with radius \(h\). In the odd case a central seed terminal reaches every corridor site in at most \(hL+\lfloor L/2\rfloor\). In the bipartite case the terminal distances on the endpoints of an edge differ by one in the seed; their maximum is at most \(h\), so their whole corridor is within \(hL\) of the central terminal.

## Cop-win seeds are not enough

Let \(F\) be the pentagon \(0,1,2,3,4,0\), plus terminal \(a\) adjacent to all five rim vertices and \(b\) adjacent to \(1,2,3,4\) but not to \(0\) or \(a\). The seed is cop-win: fold \(0\) onto \(a\), then peel the ends of the surviving rim path while both \(a\) and \(b\) see every remaining rim vertex. A single remaining rim vertex dominates the residual three-vertex path. The seed is not chordal (the rim is still an induced cycle).

At \(L=2,p=3\), name an edge midpoint by its seed edge label, so \(01\) is a new vertex. In the power fold \(0\to a,\ 12\to2,\ 34\to3,\ 0a\to a\). The following are the missing vertices of the closed neighborhoods in the residual induced graph:

| Vertex | Missing sites |
| --- | --- |
| 1 | 3, 4 |
| 2 | 4, 04 |
| 3 | 1, 01 |
| 4 | 1, 2 |
| a | b |
| b | a |
| 01 | 3, 23, 2a, 3a, 4a, 2b, 3b, 4b |
| 23 | 01, 04, 1a, 4a, 1b, 4b |
| 04 | 2, 23, 1a, 2a, 3a, 1b, 2b, 3b |
| 1a | 23, 04, 2b, 3b, 4b |
| 2a | 01, 04, 1b, 3b, 4b |
| 3a | 01, 04, 1b, 2b, 4b |
| 4a | 01, 23, 1b, 2b, 3b |
| 1b | 23, 04, 2a, 3a, 4a |
| 2b | 01, 04, 1a, 3a, 4a |
| 3b | 01, 04, 1a, 2a, 4a |
| 4b | 01, 23, 1a, 2a, 3a |

The missing sets are inclusion-incomparable, so there are no corners in the residual. It follows that the power is not cop-win. At \(p=4\) terminal \(a\) dominates, so the first cop-win power for \(L=2\) is 4 rather than 3.

This failure at the chordal threshold persists for **every even \(L=2k\)**. The following online rounding lemma explains why. For an arbitrary graph \(J\), stretch each edge to length \(k\); the stretched power at jump \(ks\) preserves \(J^s\) as an induced graph on the old vertices and has cop number at least \(c(J^s)\). Use the nearest old endpoint as representative of each site. Along a jump of length at most \(ks\), old-to-old distance in the stretch between the representatives is at most \(ks+k\), because the two rounding errors are at most \(k/2\). If either error is strictly smaller, integer scaling forces distance at most \(ks\). If both are exact half and the jump crosses between corridors, choose the arrival endpoint through which a shortest route enters the final corridor. Then arriving at that endpoint saves the final half-\(k\) segment, so the projected distance is again at most \(ks\). If both sites are on the same corridor either representatives are equal or adjacent in \(J\). This works online for any chosen old tie. Project a winning stretched cop strategy against a terminal-only virtual robber playing \(J^s\); capture projects to capture. Apply this with \(J=S_2(F)\), \(s=3\). The power \((S_{2k}(F))^{3k}\) is not cop-win. This proves a strict threshold separation for all even lengths, not the exact threshold for this nonchordal seed at other lengths.

## Audit and prior art

BFS and corner folds verified the threshold on all 436 connected labeled cyclic chordal seeds through five vertices, at each \(L=2,\ldots,6\) (2,180 cases), and verified the explicit counterexample's fold sequence and incomparable residual. The proof is independent of these finite checks.

[Dirac, On rigid circuit graphs](https://doi.org/10.1007/BF02992776) supplies the classical perfect elimination framework; [Nowakowski and Winkler](https://www.sciencedirect.com/science/article/pii/0012365X83901607) the cop-win/dismantling criterion. [Jackson et al.](https://sites.math.unt.edu/~ntrang/CopsandRobbers_92922.pdf) treat unit-speed tunnel graphs, not the variable-jump thresholds here. [Erde v2](https://arxiv.org/abs/2611.36721) concerns weak Meyniel. This targeted literature review did not establish exhaustive priority.
