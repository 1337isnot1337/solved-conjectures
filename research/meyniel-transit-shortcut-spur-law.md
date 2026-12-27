# Meyniel's conjecture: an exact shortcut-and-spur law for a path guard

2026-12-27 research checkpoint. Self-audited, not independently reviewed. This is an exact law for a specified confined guard certificate and not a new lower bound on unrestricted cops. No priority claim.

Fix \(p\ge2\). The host consists of two paths from \(a\) to \(b\): the intended guard path \(R\) has length \(L>2p\), the outside corridor length is \(M>2p\), and the interiors are disjoint. Add a pendant spur of length \(\ell_a\ge0\) at \(a\) and one of length \(\ell_b\ge0\) at \(b\). A zero-length spur adds no vertices. The players use endpoint moves of base distance at most \(p\). We seek a guard position \(f(x)\in R\) for every robber position \(x\notin R\) with two guarantees:

* Every robber reply witnessed by an outside-only path of length at most \(p\) can be tracked by a legal move from \(f(x)\) to the new assigned position.
* If a simple path of length at most \(p\) from \(x\) to the next robber vertex visits \(R\), the guard at \(f(x)\) can capture that endpoint on the next turn.

These are certificate requirements, not a definition of the global cop game. In particular the first requirement deliberately asks for tracking even if a particular outside-only reply could be captured instead.

Put \(\alpha=\max(1,p-\ell_a)\), \(\beta=\max(1,p-\ell_b)\), and use least nonnegative residues modulo \(p\). Then the certificate exists **if and only if**
\[
L\le M+\min_{\alpha+\beta\le q\le 2p}\bigl((q-M)\bmod p\bigr).
\]
In the affirmative case the choices can also be made to extend, by fixing \(R\), to an ordinary retraction \(H^p\to R^p\). This gives positive examples with no base retraction and a sharp family explaining when the spur obstruction of the [previous checkpoint](https://github.com/1337isnot1337/solved-conjectures/issues/2026#issuecomment-8122394851) occurs.

## Required guard intervals

Use the integer coordinate on \(R\) measured from \(a\). For a corridor vertex at distance \(u\in[1,p]\) from \(a\), a powered route hitting \(R\) can end within \(p-u\) along \(R\), or at depth up to \(m=\min(\ell_a,p-u)\) on the spur. It cannot return to the same corridor via \(a\) on a simple path, or use both endpoints of \(R\), since the guard path has length greater than \(2p\). The farthest accessible spur point (or \(a\) itself if \(m=0\)) is reachable from a guard position \(h\) precisely if \(h\le p-m\): the spur has its only entrance at \(a\), and travel from \(R\) to \(a\) via the corridor costs at least \(M>p\). Conversely \(0\le h\le p-m\) puts the guard within \(p\) of all threatened endpoints, including those inside \(R\), since both the position and the accessible coordinates of \(R\) are in \([0,p]\). Thus the exact list is \([0,\max(u,p-\ell_a)]\). Symmetrically a vertex at distance \(v\in[1,p]\) from \(b\) has list \([L-\max(v,p-\ell_b),L]\). Other corridor vertices have list \([0,L]\). For robber positions on the spurs, the guard can simply stay at the corresponding endpoint \(a\) or \(b\): any simple route through \(R\) first touches that endpoint, so all such exits can be reached in the remaining budget. No outside-only route can change between the corridor and a spur or between spurs.

## Interval selection and simplification

The outside-only move graph \(X\) on the interior corridor indices has edges for index difference at most \(p\), so \(d_X(i,j)=\lceil |i-j|/p\rceil\). Between guard positions, being within host distance \(p\) is the same as having coordinate difference at most \(p\), since the alternative route around the cycle has length at least \(M>p\).

For arbitrary coordinate intervals \(J_i=[l_i,u_i]\) and connected \(X\), there is a selection with coordinate difference at most \(p\) along its edges exactly when
\[
l_i-u_j\le p\,d_X(i,j)\qquad\text{for all ordered pairs }i,j.
\]
Necessity follows along shortest \(X\) paths. For sufficiency use the integer-valued lower envelope \(f(j)=\max_i(l_i-p\,d_X(i,j))\), which is \(p\)-Lipschitz in \(X\), is at least \(l_j\), and is at most \(u_j\) by the displayed constraints. This is the standard McShane-type extension argument.

Only left-to-right list separation can give a nontrivial inequality in this construction. Thus the cutoff for \(L\) is the minimum, over \(1\le u,v\le p\), of
\[
\max(u,\alpha)+\max(v,\beta)+p\left\lceil\frac{M-u-v}{p}\right\rceil .
\]
For a fixed sum \(q=u+v\), the minimum of the first two terms is \(\max(q,\alpha+\beta)\): when \(q\) is below \(\alpha+\beta\) one can select \(u\le\alpha,v\le\beta\), and when above one can select \(u\ge\alpha,v\ge\beta\). Sums below \(\alpha+\beta\) do not improve the minimum, since the first term after optimization stays constant and the ceiling term cannot increase as \(q\) rises. For the remaining sums, the expression is \(q+p\lceil(M-q)/p\rceil=M+((q-M)\bmod p)\). This proves the formula.

To check powered retraction for the same choices, on \(R\) use the identity, and on each spur use its anchor. Any powered edge between \(R\) and an outside vertex already satisfies the map condition by the readiness list. Within a spur and within the corridor it holds by construction. A powered edge connecting a spur and the corridor must pass through that spur's own anchor, so the corridor endpoint is within \(p\) of that anchor and its assigned guard position lies within the first or last \(p\) of \(R\). No powered edge joins distinct spurs, or induces a new adjacency on \(R\), since both \(a\)-to-\(b\) paths have length greater than \(2p\).

## Concrete sharp tradeoff and audit

For \(M=2p+1,\ \ell_b=0,\ 0\le\ell_a\le p-1\), the condition simplifies to \(L\le3p-\ell_a\). With neither spur present, every shortening allowed by the powered endpoint metric admits a transit-ready projection, even when \(L>M\) rules out a base retraction. Each extra spur edge on the \(a\) side removes exactly one unit from that allowed length up to \(\ell_a=p-1\), when the threshold is \(L\le M\). In particular \(L=2p+2,\ell_a=p-1\) gives the earlier obstruction.

As a direct finite check, for \(2\le p\le7\), \(2p+1\le L,M\le3p+2\), and \(0\le\ell_a,\ell_b\le p\), I enumerated all simple paths of length at most \(p\) from each corridor vertex that touch \(R\), and computed permitted positions by BFS from each guard vertex. I repeatedly removed any position without support across an outside move. If supports survive at every vertex, the smallest remaining positions are a valid assignment: the minimum at either end has a support at least the minimum at the other, giving both required difference inequalities. All 11,528 cases agreed with the threshold above.

[McShane, Extension of range of functions](https://doi.org/10.1090/S0002-9904-1934-05978-0) is the Lipschitz-selection antecedent. [Bonato et al.](https://arxiv.org/pdf/1308.2839) discuss retract/path guards and their use in pursuit. Searches for shortcut/spur thresholds for confined guards did not establish priority. [Erde v2](https://arxiv.org/html/2611.36721v2) addresses weak Meyniel, not the universal square-root conjecture.
