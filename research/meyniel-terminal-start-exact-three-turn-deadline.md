# Three turns are necessary and sufficient with a small terminal-start roster

Meyniel research checkpoint, 2026-12-27. This is ordinary visible equal-speed endpoint play with a capture deadline and a restriction **only on initial cop placement**. It does not determine the unrestricted eventual cop number. Self-audited, without independent review, formal verification, or priority claim.

## Result

In the stem-and-corridor graph \(H\) of the [terminal-start two-turn note](https://github.com/1337isnot1337/solved-conjectures/blob/656dc7fc68a55d84a90b3f3967736b9eff4d7527/research/meyniel-terminal-start-two-turn-separation.md), built from the projective plane of order \(q\ge2\), for every \(p\ge2\) the minimum number of cop turns guaranteeing capture with \(q+2\) terminal-start cops is **exactly three**. At the three-turn deadline the optimal roster lies between \(q+1\) and \(q+2\); at the two-turn deadline the optimal roster is of order \(q^2\) for \(p\ge3\), and of order \(q^3\) for \(p=2\). Thus one extra turn restores the order of the ordinary cop number even when the apex is not a legal starting site.

## A dispatch lemma for bipartite seeds

Use any connected bipartite seed \(F\) with no isolates. Call the shores points and lines. Replace every edge \(XY\) by a length-\(p\) corridor with a mark at distance \(r=\lfloor p/2\rfloor\) from \(X\), and attach the mark to an apex \(a\) by a private length-\((r+2)\) stem. The three paths form the *piece* of the incidence \(XY\); it meets every other piece only at terminal endpoints or \(a\). All terminals have depth at least \(p+1\) from \(a\); line depth is \(p+2\). Outside \(B_H(a,p)\), every vertex is a terminal or within one edge of a terminal along its corridor. For \(p=2\) the marked midpoint itself has two such representatives. All stem vertices except a possible mark are visible from \(a\).

Suppose a roster starts on point terminals (which may be repeated) with these two properties:
1. Every line has a neighboring point on the roster.
2. For every point \(X\) not appearing on the roster, there is an injection from the lines in \(N_F(X)\) to roster cops, each assigned cop at a point on its assigned line.

Add one cop at a point terminal to reach \(a\) in two powered moves: follow one incident stem to depth 2 when \(p\) is even or depth 1 when \(p\) is odd, then reach \(a\). The first segment from that point has length \(p\), and the second has length at most \(p\). Keep the roster fixed on turn one unless it can capture immediately.

On turn two, if direct capture is possible, do it. Otherwise the extra cop goes to \(a\) on that turn, so every third-turn reply endpoint within \(B_H(a,p)\) can be caught. If the robber was at \(a\) at the start of turn two, the extra cop could already capture instead. It remains to cover all replies outside this ball. There are three cases.

**Robber at a terminal.** A line terminal is directly capturable by property 1, and an occupied point is already caught. At an unoccupied point \(X\), use property 2 to move distinct cops to all line terminals through \(X\). Any possible surviving reply has a representative terminal at distance at most \(p+1<2p\) from \(X\). Such a terminal is \(X\) or a seed neighbor: traversing two complete seed corridors costs \(2p\), and going through \(a\) costs at least \(2p+2\) between terminals. A reply near a line neighbor is caught from that neighbor; \(X\) and any of its first-edge stubs are caught from the line on that corridor.

**Robber inside a piece \(XY\) with unoccupied point \(X\).** Again dispatch to every line through \(X\), including \(Y\). All nonvisible endpoints within that piece are on the corridor, and are covered from \(Y\), since its length is \(p\). For an endpoint in another piece, a witness path of length at most \(p\) cannot visit \(a\), whose distance to the endpoint exceeds \(p\). It must exit the starting piece via \(X\) or \(Y\). If it goes via \(Y\), the cop stationed there catches the reply. If it goes via \(X\), at least one step was spent reaching \(X\); the representative terminal of the new location is then within \(p\) of \(X\) and so is \(X\) or a line through it. Use the same coverage by the roster as in the terminal case.

**Robber inside a piece \(XY\) with occupied point \(X\).** If the robber were within \(p\) of \(X\), direct capture would already finish the game. Otherwise move just the cop at \(X\) to \(Y\). No reply can use \(X\) as an intermediate vertex, since it takes more than the entire jump budget to reach it. Nor can an uncaught reply go via \(a\). Any remaining endpoint outside the piece is reachable via \(Y\), hence capturable there; the nonvisible endpoints inside the piece are all on the length-\(p\) corridor, also covered by \(Y\). This last case is what avoids a second projective roster.

All replies are now capturable on turn three by either the apex or a roster cop. Relocating the extra cop did not restrict what the robber could do on turn one. The proof handles every possible location at the start of turn two, including initially visible nonterminal sites, not just survivors of a pre-existing apex guard.

## Application to projective planes and optimality of the deadline

Take all \(q+1\) points on one fixed line as the roster. Every line meets the fixed line. If \(X\) is outside it, the lines through \(X\) meet the fixed line in distinct points, supplying the required matching. The lemma gives \(q+2\) terminal-start cops by turn three. Turn two cannot suffice with that many: the [two-turn lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/656dc7fc68a55d84a90b3f3967736b9eff4d7527/research/meyniel-terminal-start-two-turn-separation.md) at \(p\ge3\) is \(\lceil M/(2d-1)\rceil\) with \(M=(q+1)(q^2+q+1)\) and \(d=q+1\). In fact \(M>(q+2)(2q+1)\) since the difference is \(q^3-3q-1>0\) for \(q\ge2\). At \(p=2\) the lower bound is the larger \(M\). The ordinary terminal evasion argument shows at least \(q+1\) cops are needed even without a deadline or starting restriction.

## Audit and attribution

BFS for planes of orders 2 and 3 and jumps 2 through 8 checked 4,017 prospective turn-two locations, including 761 visible locations requiring dispatch rather than direct capture, and all 11,208 resulting nonvisible reply checks for those dispatches. All 14 chosen two-move apex relocations also checked. The proof does not depend on those finite checks.

Fixed-start pursuit and eventual cop number should be distinguished; [Hahn and MacGillivray, A note on \(k\)-cop, \(l\)-robber games on graphs](https://www.sciencedirect.com/science/article/pii/S0012365X06003554) is related background on game states, not this construction. The use of projective incidence graphs and their classical threat counting comes from the line of [Aigner and Fromme](https://doi.org/10.1016/0166-218X(84)90073-8). The new claims here are the two-move apex acquisition with a single point-side roster, the general dispatch criterion, and the exact three-turn threshold for the prescribed family and budget. [Erde v2](https://arxiv.org/abs/2611.36721) concerns weak Meyniel, not the full square-root conjecture. Targeted source checks do not establish novelty or exhaustive priority.
