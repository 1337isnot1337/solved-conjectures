# Equal-speed pursuit is stable to within one cop under metric refinement

Meyniel research checkpoint, 2026-12-27. Ordinary visible endpoint play. Self-audited only; no independent mathematical review, formal verification, or priority claim.

## Result

Let \(J\) be any connected simple graph, \(p\ge1\), and \(a\ge1\) an integer. Replace every edge of \(J\) by a private corridor of length \(a\), writing \(S_a(J)\) for the stretch. If movement is scaled by the same factor, then
\[
 c(J^p)\ \le\ c((S_a(J))^{ap})\ \le\ c(J^p)+1.
\]
The upper bound uses only old vertices for initial cop placements. If \(k=c(J^p)\) cops have a seed strategy taking at most \(T\) turns, the refined \(k+1\)-cop strategy uses at most \(2T+\operatorname{diam}(J^p)+1\) turns. For every \(a\ge2\) and \(p\ge1\) the additive one is necessary in general.

This subsumes the [matched-subdivision result](https://github.com/1337isnot1337/solved-conjectures/blob/2b0be999ee9722f3c1b4aad8a4977b5ccf52b0c2/research/meyniel-uniform-subdivision-power-transfer.md) by taking \(p=1\). For arbitrary positive corridor and jump lengths \(L,P\), put \(a=\gcd(L,P)\). It compares the finer game \((S_L(F))^P\) to the primitive-ratio game \((S_{L/a}(F))^{P/a}\), regardless of whether \(P\) divides \(L\). It does not compare distinct ratios.

## Online rounding and the lower bound

Old sites are called terminals. A nearest representative of a refined point is a closest terminal endpoint of its corridor (or itself if it is a terminal). Old-to-old distances in the stretch are exactly \(a\) times their distances in \(J\). For a refined legal move of length at most \(ap\), any old choice of nearest representative can be continued to a new nearest representative at seed distance at most \(p\). Indeed the added rounding errors total at most \(a\), and if they total strictly less than \(a\), integrality of old-to-old distance in units of \(a\) proves the assertion. If both are exactly \(a/2\) and the points are on the same corridor, the two representatives are equal or adjacent. Otherwise a shortest route enters the arrival corridor through an endpoint: choose that endpoint as the new representative, saving the final \(a/2\) instead of adding it. Any departure tie works. This handles even stretches without requiring a fixed retraction.

To transfer a refined winning cop strategy down, play virtually on the stretch with the robber restricted to terminals representing its legal \(J^p\) moves. Round each cop online. Every virtual capture is of a terminal and hence implies a real capture in the seed power. Thus \(c(J^p)\le c((S_a(J))^{ap})\).

## Tail invariant and the upper bound

Set \(k=c(J^p)\); use \(k\) terminal cops to pursue the online projection of the refined robber and reserve another cop. Terminal seed moves are legal refined moves. When a cop meets the projection, either the robber is captured or it lies on an oriented corridor from \(x\) to \(y\) at offset \(0<i\le a/2\) from the cop at \(x\). Call \(x\) its tail and \(y\) its head.

Consider an actual robber reply not within \(ap\) of the cop at \(x\) (otherwise catch it on the next cop turn). A shortest base route for this reply cannot stay on the same corridor or exit through \(x\), since in either case its endpoint is within \(ap\) of \(x\). It must first reach \(y\), which costs \(a-i\). It can then traverse at most \(p-1\) complete refined corridors. If the reply ends at a terminal, or if it uses at most \(p-2\) complete corridors before entering the final one, a route from \(x\) via \(y\) is of length at most \(ap\), again ruled out. Thus it traverses exactly \(p-1\) complete corridors, reaches a terminal \(u\), and stops at offset \(i'\) with \(0<i'\le i\) on a final corridor \(uv\). The old tail \(x\) can reach the new tail \(u\) in \(p\) seed edges (take \(xy\) and the \(p-1\) complete corridors). Likewise the old head \(y\) and new head \(v\) are at distance at most \(p\) in the seed (take the \(p-1\) corridors and \(uv\)). This reasoning covers \(p=1\), where the middle run of complete corridors is empty. The bound \(i'\le i\) preserves the nearest side, and equality at a midpoint merely fixes the tie.

One cop can therefore keep the tail indefinitely while the other \(k\) relocate to their winning positions and run the \(J^p\) strategy against the head. When one of them reaches the head, both endpoints \(x,y\) of the robber's current corridor are occupied. Every reply staying in that corridor or leaving through either end is capturable by one of those cops on the next turn. This proves the upper bound. The time estimate pays \(T\) to acquire the tail, at most \(\operatorname{diam}(J^p)\) to relocate the remaining cops, \(T\) to acquire the head, and one cleanup turn. The invariant also shows that any surviving tail-to-tail move has seed distance exactly \(p\): a shorter route to \(u\), followed by the offset \(i'<a\), would let the old guard catch it.

## Sharpness and a refinement consequence

Take \(J=C_{2p+1}\), whose \(p\)th power is complete. The refinement is a cycle with \(a(2p+1)\) vertices, powered at \(ap\). When \(a\ge2\) the closed neighborhoods are distinct arcs of length \(2ap+1<a(2p+1)\). They all have the same size and none contains a different one. There are no corners, so one cop cannot win; the transfer gives exactly two. For a tree the number stays one under refinement, by leaf dismantling.

For a fixed ratio and fixed seed, cop number is also monotone along **divisibility** of the refinement factor: the lower-bound projection applies from factor \(ab\) to factor \(a\). All factors differ from the primitive cop count by at most one, so if the increase occurs at any factor it persists at every multiple of that factor. This does not claim monotonicity for unrelated integer factors or for changing a jump by one.

## Audit and prior art

Direct BFS through five seed vertices over stretch factors \(2,3,4\) and seed jumps \(1,2,3\) checked 6,939 connected refined instances, 1,973,178 online representative transitions, and 86,436 replies surviving the tail's threat. The last checks include coverage when both terminal endpoints are guarded. The proof is parameter-uniform and does not rely on this enumeration.

[Jackson, Olsen, Sweatt, Trang and Yuan](https://sites.math.unt.edu/~ntrang/CopsandRobbers_92922.pdf) prove the analogous sandwich for **unit-speed** uniform tunnels and already use a backtracking guard. [Mohar, The game of Cops and Robber on geodesic spaces](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/game-of-cops-and-robber-on-geodesic-spaces/E33876051132DB114E090A9340774B49) treats a continuous geodesic game with its own rules, not the discrete fixed-budget endpoint claim asserted here. [Nowakowski and Winkler](https://www.sciencedirect.com/science/article/pii/0012365X83901607) supply the corner criterion. [Erde v2](https://arxiv.org/abs/2611.36721) concerns weak Meyniel. This note proves stability under aligned metric refinement, not a bound for arbitrary graphs or a resolution of Meyniel; targeted source checks do not establish priority.
