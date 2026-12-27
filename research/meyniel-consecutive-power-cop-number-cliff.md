# An ordinary cop-number drop on consecutive powers of a high-girth graph

Meyniel research checkpoint, 2026-12-27. Actual ordinary visible cops and robber, capture at endpoints, equal jump limit in a finite graph. Self-audited; no independent mathematical review, formal verification, or priority claim. This is a construction and a class bound, not a resolution of the universal square-root conjecture.

## Statement

For every \(\ell\ge1\), there are bipartite base graphs \(G\) of girth \(4\ell+4\), radius \(2\ell+2\), and arbitrarily large order, for which
\[
 c(G^{2\ell}) \text{ is unbounded},\qquad
 c(G^{2\ell+1})=2,\qquad c(G^{2\ell+2})=1.
\]
Using projective-plane incidence graphs of order \(q\) as seeds, the first number lies between \(q+1\) and \(2q+3\), so is \(\Theta_\ell(|V(G)|^{1/3})\). The two later numbers are exact. The comparison is on successive powers of the **same** base graph and does not impose a robber restriction in either upper bound.

## Construction and geometry

Take a connected seed graph \(F\) of girth at least five and minimum degree at least two. Call its original vertices terminals. Subdivide every edge into a path of length \(2\ell\), with midpoint \(z_e\), and add a new apex \(a\) joined to each midpoint by a private path of length \(\ell+2\). Call the resulting graph \(H\). The only ways to leave an edge corridor or its stem are via its terminal endpoints or \(a\). In particular \(d_H(a,x)=2\ell+2\) for each terminal \(x\), and all nonterminals have distance at most \(2\ell+1\). Along an incidence half-corridor, depth from \(a\) equals \(\ell+2\) plus distance from the midpoint, since any competing route through a terminal already reaches depth \(2\ell+2\). Different terminals can travel in the subdivided seed with length \(2\ell d_F(x,y)\); passing through \(a\) costs \(4\ell+4\) or more. Thus terminal adjacencies in both powers \(2\ell\) and \(2\ell+1\) are exactly \(F\).

The girth of \(H\) is at least \(4\ell+4\): a cycle avoiding \(a\) has length at least \(10\ell\), and a cycle through \(a\) uses two stems of length \(\ell+2\) and a midpoint-to-midpoint route of length at least \(2\ell\). Now identify \(a\) with one vertex of a new cycle of length \(4\ell+4\), to obtain \(G\). These pieces do not introduce shortcuts within either one. The new cycle attains the girth bound. Bipartiteness follows because edge corridors have even length, all midpoints share a bipartite color, all stems have the same length, and the attached cycle is even. The radius is \(2\ell+2\): this is the eccentricity of \(a\), while any other site has a strictly longer route either to the antipode in the cycle or to a terminal in \(H\), in each case through \(a\). The order is
\[
 |V(G)|=|V(F)|+3\ell|E(F)|+4\ell+4.
\]

## Lower bound at the even power

Write \(\delta=\delta(F)\), \(\Delta=\Delta(F)\). If
\[
 |V(F)|>(\delta-1)(\Delta+1),
\]
then \(c(G^{2\ell})\ge\delta\). Use a terminal-only robber as a lower-bound strategy. A cop at a terminal threatens at most its closed seed neighborhood, a cop on an edge corridor or stem threatens at most its two terminals (one cannot reach a first terminal and then traverse a full \(2\ell\)-edge corridor within the same budget), and a cop at \(a\) or on the extra cycle threatens no terminals. Routes via \(a\) are never short enough to reach a terminal. The displayed inequality therefore gives a terminal \(x\) initially unthreatened by any \(\delta-1\) cops.

At an unthreatened \(x\) no cop can move to \(x\) on the coming turn. After the cops move, each of their new positions threatens at most one seed neighbor of \(x\). For a nonterminal cop, the only two candidates it could threaten are adjacent in \(F\) and hence cannot both be neighbors of \(x\), by triangle-freeness. A terminal cop at \(y\ne x\) threatens its closed seed neighborhood: if \(y\) is adjacent to \(x\), the only threatened neighbor of \(x\) is \(y\) by triangle-freeness; otherwise two common neighbors would give a four-cycle. At most \(\delta-1\) exits are threatened and \(x\) has at least \(\delta\) neighbors, so the robber can jump to a new unthreatened terminal. This gives infinite evasion. It uses the neighborhood-count method of Aigner and Fromme, with the check that cops on the new vertices do not invalidate the count.

## Odd power: exactly two, followed by one

Keep one cop at \(a\). At jump \(p=2\ell+1\), a robber surviving in \(H\) can only be at a terminal \(x\). From \(a\) the second cop can go to a base neighbor \(v\) of \(x\) on any incidence half-corridor (depth \(p\)). All terminal replies are in \(N_F[x]\), and each lies within \(1+2\ell=p\) of \(v\). Any nonterminal reply in \(H\) is covered by the cop at \(a\); any reply crossing to the attached cycle via \(a\) is also covered by the cop at \(a\). If the robber starts on the cycle instead, every vertex but its antipode is covered immediately, and the second cop can reach a neighbor of the antipode in one move to ensure capture next turn. Two suffice.

The base graph retracts onto the attached cycle by sending all of \(H\) to \(a\); the map also retracts the \(p\)-power and hence cannot increase cop number. The power of the attached cycle at \(p\) is a complete graph with its antipodal perfect matching deleted. All closed neighborhoods have the same size and distinct omissions, so there are no corners and it is not cop-win. Thus the odd power needs exactly two. At the very next power \(2\ell+2\), \(a\) dominates all vertices and captures in one turn with one cop.

## Matching-order even-power upper bound on the projective-plane family

Let \(F\) be the incidence graph of the projective plane of prime-power order \(q\ge2\). It is \((q+1)\)-regular of girth six and has \(2(q^2+q+1)\) vertices, so the lower bound gives \(q+1\) cops. For the upper bound keep a guard at \(a\) and place two rosters of \(q+1\) cops each: all point-terminals on a fixed line \(L\), and all line-terminals through a fixed point \(b\).

In \(H\), surviving vertices at jump \(2\ell\) are at distance at most one from some terminal \(x\), because their depth from \(a\) exceeds \(2\ell\). If \(x\) belongs to its initial roster the nearby robber is caught at once. Otherwise, for a point \(x\), each line through \(x\) meets \(L\) in a distinct point; move the point roster into these line-terminals. In the dual case of a line \(x\), each point on \(x\) lies on a distinct line through \(b\); move the line roster into those point-terminals. These are legal jumps of length \(2\ell\) and fill \(N_F(x)\).

Any surviving reply within \(H\) is within one edge of \(x\) or of a seed neighbor of \(x\). For \(\ell\ge2\), terminal representatives of the old and new positions are within \(2\ell+2<4\ell\); a terminal-to-terminal route this short cannot use \(a\), so the representatives are equal or adjacent in \(F\). For \(\ell=1\), surviving positions are terminals and edge midpoints; two distinct midpoints can jump within two only through a shared terminal, and a midpoint cannot reach a nonincident terminal within two. This again gives the assertion, even with a nonunique initial representative. When a reply is near a seed neighbor, the corresponding roster cop captures. When it is \(x\) or a first step along an incident corridor, the cop at that corridor's other terminal can catch in at most \(2\ell\) edges. Any robber move between pieces is caught by the apex guard, whose ball covers the ends of all such jumps. If the robber starts in the attached cycle, the noncovered arc has only three consecutive vertices and induces a clique in the \(2\ell\)-power. Keep the apex guard and bring one free cop to that arc to finish. This gives at most \(2q+3\) cops. Since the seed has \(\Theta(q^2)\) vertices and \(\Theta(q^3)\) edges, this proves the claimed cube-root growth for fixed \(\ell\).

## Audit and attribution

- BFS on the projective planes of orders 2 and 3, for \(\ell=1,2,3\), verified 32,244 cop-position/terminal pairs for the even lower-bound count, all odd-jump terminal replies, and 4,014 surviving even-power dispatch replies. The finite checks are not used as a substitute for the parameter-uniform proof.
- [Aigner and Fromme, A game of cops and robbers](https://doi.org/10.1016/0166-218X(84)90073-8) is the source of the classical minimum-degree lower bound in girth five; [Nowakowski and Winkler](https://www.sciencedirect.com/science/article/pii/0012365X83901607) give the dismantling criterion. Projective-plane incidence graphs are classical cop-number examples; see [Bonato et al., incidence-graph discussion](https://math.ryerson.ca/~abonato/papers/GRASTA_BMPGP_zombies-03-30.pdf#page=6). The same-base drop and the terminal threat/dispatch checks here are the specific claims of this note.
- [Erde v2](https://arxiv.org/abs/2611.36721) proves a weaker universal upper bound than square root. This construction gives neither a square-root upper bound for arbitrary graphs nor a counterexample. The targeted source search does not establish exhaustive priority.
