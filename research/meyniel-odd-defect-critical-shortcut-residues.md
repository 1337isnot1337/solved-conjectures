# Odd path defect: the only shortcuts that can defeat the lower-threshold sweep

Meyniel research, 27 December 2026 UTC. Let \(P=v_0\ldots v_D\) be an \(r\)-dominating path in \(G\) with additive defect at most \(2k+1\), with \(r\ge1,\ k\ge0\). Choose for each vertex \(v\) one anchor coordinate \(a(v)\) on \(P\) within distance \(r\). At the unresolved power \(p=3r+k\), put \(d=r+k+1\) and \(w=p-r\). Call an edge critical for this assignment if its two anchors have difference \(2d\). Write \(c\) for its smaller anchor. If the residues of the lower anchors of all critical edges are identical modulo \(d\) (including the case of no critical edges), then \(G^p\) is cop-win. In particular a single critical coordinate pair never prevents one cop at the lower of the two candidate thresholds. The conclusion holds more generally if the forbidden intervals \([c+1,c+d-1]\) of the critical edges omit some common residue modulo \(d\). For a prescribed finite path it suffices to omit a residue only among intervals at legal sweep starts \(t\le D-w-1\).

This gives a necessary condition for a counterexample at odd defect: for every admissible anchor assignment, at least two critical coordinate pairs have distinct smaller-anchor residues among the ones obstructing the sweep. The condition is not claimed sufficient for evasion. The unrestricted odd threshold remains open between \(3r+k\) and \(3r+k+1\); the even thresholds are [sharp for all \(k\)](https://github.com/1337isnot1337/solved-conjectures/blob/c1850d751264f7e2f7ef42fb305426e5fa542506/research/meyniel-additive-path-defect-unbounded-even.md).

## Proof: equality conditions in the slab argument

For any edge \(vv'\), the anchor difference is at most \(2r+1+(2k+1)=2d\) by defect and the two attachment costs. If equality holds, both attachment distances must equal \(r\), and the anchor pair has graph distance exactly \(2r+1\), attaining the full defect. A vertex whose anchor is at path distance at most \(w\) from a post can be caught on the next cop turn.

Fix an allowed residue \(t_0\in\{0,\ldots,d-1\}\) and begin at \(t_0\) (or at the right endpoint if \(D<t_0\), in which case it covers the path). Every anchor on its left is covered since \(t_0\le w\). Maintain that the current safe robber \(x\) has \(a(x)\ge t+w+1\) when the post is at \(t\). Otherwise capture if possible. Move to \(u=t+d\), which exists since \(d\le w+1\) and the robber is on the right. Now a potential safe left escape \(y\) must have \(a(y)\le u-w-1\); in fact this is strictly left of \(t\) because \(w+1-d=r\ge1\). Also \(a(x)>u\).

Take a shortest \(y\)-to-\(x\) route, of length \(\ell\le p\). If it has a vertex with anchor in \([t,u]\), the old-post-to-\(x\) and new-post-to-\(y\) distance sum is bounded by \(\ell+d+2r\le2p+1\), impossible for two safe endpoints. Otherwise an edge \(zz'\) on the route crosses from an anchor \(c<t\) to one \(c'>u\). By using this edge from opposite directions in the two access routes, their distance sum is at most
\[
 \ell+1+(c'-c-d)+d_G(z,v_c)+d_G(z',v_{c'}).
\]
If \(c'-c\le2d-1\) this is at most \(2p+1\). Thus the edge must be critical, and the strict inequalities \(c<t<t+d<c+2d\) give exactly \(c+1\le t\le c+d-1\). The selected residue forbids this. The safe right-side invariant therefore continues, and must terminate in capture after finitely many advances.

Moreover if such a left escape occurs at a non-certified post in a fixed-anchor sweep, *every* shortest witness route skips the slab across a critical edge, has length exactly \(p\), and both endpoint safety distances equal \(p+1\); otherwise the bound falls below \(2p+2\) or the distances exceed it. With \(m=t-c\in\{1,\ldots,d-1\}\), if \(\alpha,\beta\) are the cycle-free route segment lengths from \(z'\) to \(x\) and from \(y\) to \(z\) respectively, equality in the two bounds gives
\[
 \alpha=w-m,\qquad \beta=r+m-1.
\]
This identifies precisely where this proof can fail, without asserting that failure implies a robber win.

## Variant: a finite certificate for nonuniform steps

One need not choose a fixed residue. For any integer \(1\le b\le d\), a transition from \(t\) to \(u=t+b\) suffices if no base edge with anchors \(c<t<u<c'\) has gap \(c'-c>p+b-2r\). Indeed the hit-bound is still at most \(2p+1\) since \(b\le d\); the skip-bound with that gap is at most \(2p+1\) as well. The criterion can be checked in a forward directed graph on the path indices: connect certified transitions, initialize at \(0\le t\le\min(w,D)\), and accept if some reachable \(t\ge D-w\). From such a final post a safe right endpoint does not exist. For any nonterminal stage, existence of the safe right side ensures the next indicated post exists. This is a polynomial-size sufficient certificate, not a test for cop-win in general.

## Scope and source check

The proof refines the game's [earlier hit-or-skip metric argument](https://github.com/1337isnot1337/solved-conjectures/blob/99572b69ba499d7d753cb12257e87aecb1ccbc6a/research/meyniel-path-backbone-exact-one-cop-threshold.md) by keeping the equality cases and then choosing a start phase. For background compare [Frankl](https://www.renyi.hu/~pfrankl/1987-2.pdf), [Chalopin–Chepoi–Papasoglu–Pecatte](https://arxiv.org/abs/1308.3987) with distinct pursuit conventions, and [Erde v2](https://arxiv.org/html/2611.36721v2) for weak, not full, Meyniel. No priority claim; this is a self-audited family result, without independent review, formal verification, or a publication PR.
