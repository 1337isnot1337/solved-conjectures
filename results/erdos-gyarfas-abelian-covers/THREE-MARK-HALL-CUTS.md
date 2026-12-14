# Three marks: Hall cuts and an exceptional sign stratum

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** Written partial theorem toward the three separate contact chains. Direct written audit only. No conjecture resolution, independent review or priority claim.

Let $H=(A,B;E)$ be a finite simple cubic bipartite graph with three disjoint marked edges $a_i b_i$. Let $J$ delete the marks. Assume that $J$ has no edges between its three $a$-ports and three $b$-ports.

## 1. Missing strata give small cyclic cuts

Fix the subset $S$ of the marks we want used, and let $s=|S|$. Assume no two selected $a$-ports share a neighbor in $J$, and no two selected $b$-ports do. If no perfect matching of $H$ uses exactly $S$, then $H$ has an edge cut of size at most $3+s$ with a cycle on each side. The locality condition on common neighbors is automatic for $s\le1$. In particular all eight strata exist if $H$ has no cyclic cut of size at most six and the three marked edges are pairwise at distance at least three (distance between their endpoints in $H$).

**Proof.** Delete the endpoints $A_S,B_S$ of the selected marks from $J$. If a perfect matching remains, adding $S$ gives the required exact stratum. Otherwise Hall supplies $X\subset A\setminus A_S$ with neighbor set $Y$ in the reduced graph and $d=|X|-|Y|\ge1$. Let $U=X\cup Y$, and let $V$ consist of the other surviving vertices. We first show both induced shores have cycles. Every $a\in X$ has at most one $H$-edge outside $U$: an incident unselected mark, or a $J$-edge to $B_S$. The two possibilities cannot coexist by the empty port grid, and the second occurs at most once by the shared-neighbor assumption. So the internal $H[U]$ has at least $2|X|>|X|+|Y|$ edges. For $b\in B\setminus(Y\cup B_S)$ the same count uses at most one unselected mark to $X$ or one $J$-edge to $A_S$; there is no $J$-edge to $X$ by the definition of $Y$. The black/white imbalance is reversed on $V$, since the surviving color classes have equal size. Thus $H[V]$ also has a cycle.

Write $t$ for edges from $X$ to $B\cap V$, so $t\le3-s$, and $r$ for edges from $Y$ to $A\cap V$. For a selected pair $a_i,b_i$ let $x_i$ count $J$-neighbors of $b_i$ in $X$ and $y_i$ count $J$-neighbors of $a_i$ in $Y$. Degree counting on $U$ gives

```math
t-r+\sum_{i\in S}(x_i-y_i)=3d.
```

Place each deleted pair on the shores in whichever way makes the fewest new crossing edges. Its four placement costs are $x_i+y_i$, $4-x_i-y_i$, $3-x_i+y_i$, $3+x_i-y_i$. These count its four unmarked incidences and, in split placements only, its selected edge. They are additive because the port grid is empty. In particular the minimum is at most $3-x_i+y_i$. The resulting cut is therefore at most

```math
t+r+\sum_{i\in S}(3-x_i+y_i)=2t-3d+3s\le 3+s.
```

The original cycles on $U,V$ survive the placements. This proves the claim, including $s=0$. For $s=0$ one also has $t-r=3d$, so failure forces $d=1,t=3,r=0$. The cut in this case comprises precisely the three marks and disconnects $J$. Thus connected $J$ always supplies the empty stratum, even without a cyclic-connectivity assumption.

This is a simultaneous **prescribe and forbid** statement, not a new claim for pure extension. For $s=3$ it recovers the cubic, distance-separated pure-extension case of [Aldred, Jackson and Plummer](https://doi.org/10.1002/jgt.22961); compare [Fujisawa, Koizumi and Suzuki, Theorems 4–6](https://doi.org/10.1016/j.disc.2026.115182). The direct cut proof records what happens when some of the three marked edges must instead be excluded. These sources do not establish priority for the mixed formulation.

## 2. Odd interaction has one exceptional stratum

Suppose all eight strata exist, and there is no conformal cycle of length divisible by four avoiding the marks. By exchanging cycles in the symmetric difference of two matchings in any fixed stratum, the determinant sign is constant in each stratum. Write its sign as $(-1)^{f(S)}$. Suppose $\sum_S f(S)=1$ modulo two. Then there is a **unique** subset $T$ such that $f(S)=\ell(S)+[S=T]$ for an affine Boolean function $\ell$. Indeed, the cubic coefficient of every indicator of a single point is 1, and its three quadratic coefficients select the three coordinates of that point (the coefficient of the monomial missing coordinate $i$ is $1+T_i$). Choose the unique point matching the three quadratic coefficients of $f$; subtraction leaves an affine function. Sign switches at the marks and a global sign now make $T$ the unique negative stratum.

Fix any matching $M$ of stratum $T$ and any matching $N$ of a different stratum. **All marks on which they differ lie on one alternating cycle of $M\triangle N$.** Otherwise exchange the edges on a cycle containing a nonempty proper subset of the differing marks. Both resulting matchings are in nonexceptional strata. But the product of their signed determinant signs equals the original product: on the exchanged even cycle the two permutation signs both gain the same factor, and the combined marked-edge multiset stays fixed. The products would be positive and negative respectively. In particular the $T$ versus complementary-stratum overlay always joins all three marks in one cycle.

There is a second necessary condition on proper three-edge-colorings. If one color class $M$ has stratum $T$, then for either other color class $N$, every marked edge belonging to $M\cup N$ lies on a single cycle of that two-color 2-factor (or there are no such marks). If two cycles contain marks, switch the colors along either or both of those two cycles. The determinant sign of color $M$ as a function of these two switches is affine, because the cycles are disjoint. The four exact signatures are distinct and exactly one is $T$, contradicting that affine functions on the square have an even number of negative entries. This reasoning does not assume arbitrary alternating paths are disjoint; it uses disjoint cycles of one specified overlay or two-factor.

The zero-interaction case was treated in [the affine-completion checkpoint](THREE-MARK-AFFINE-COMPLETION.md). The two conditions above give concrete next tests for odd interaction, but do not yet exclude it. In the physical residual the small-cyclic-cut and shared-neighbor cases are also still to be handled. Neither a four-divisible cycle nor an exchange of two perfect matchings alone gives a power-of-two cycle. The continued conjecture status was compared against [Ducoffe–Dumitru v1](https://arxiv.org/abs/2609.28594) and [Tranquilli](https://arxiv.org/abs/2608.02675); both give partial results on the original problem, not a general proof. The exchange argument uses standard matching overlays, compare [Kuo v2](https://arxiv.org/abs/math/0304090).
## 3. Complete support classification for connected unmarked graphs

This strengthens §1 and removes its empty-grid and port-distance hypotheses entirely. Assume only that $H$ is finite simple cubic bipartite, that the three marks are disjoint, and that $J$ is connected. Orient edges from color $A$ to color $B$. Say that an ordered shore receives an edge if that edge points into it, and sends it if the edge points out.

| Prescribed subset $S$ | Missing exactly when an ordered shore has one of the following cuts |
| --- | --- |
| Empty | Never |
| One mark | One unmarked bridge and the prescribed mark enter; the other two marks leave. |
| Two marks | Both prescribed marks enter, and either one unmarked bridge enters with the unused mark not crossing, or two unmarked edges enter and the unused mark leaves. |
| All three marks | Three unmarked edges and all three prescribed marks enter. |

In each row the listed unmarked edges are the entire unmarked cut. In particular, if $J$ is bridgeless every singleton occurs; if a singleton is missing, a complementary doubleton is missing across the same bridge. The location of the ports among themselves is irrelevant.

**Necessity.** Use the deficient $X,Y,d$ from §1, but now place every selected $b_i$ in the shore $W=X\cup Y\cup B_S$, leaving every selected $a_i$ outside. Every selected mark enters. Every unmarked cut edge enters too: the only $A$-vertices of $W$ are in $X$, and all their $J$-neighbors lie in $Y\cup B_S$. Write $m$ for the unmarked cut size and $u,v$ for the counts of unused marks that leave and enter, respectively. Both shores are nonempty (there is a surviving $A$-vertex in $X$ and at least $d$ surviving $B$-vertices outside), so $m\ge1$. The color imbalance of $W$ is $d-s$, and cubic degree counting gives

```math
3(d-s)=u-v-s-m,\qquad m=u-v+2s-3d.
```

Here $u+v\le3-s$. In particular $m\le s$, and $d\ge2$ would give $m\le s-3\le0$. Thus $d=1$. For $s=0$ there is no positive $m$; for $s=1$ one needs $u=2,v=0,m=1$; for $s=2$ one needs $v=0$ and either $u=0,m=1$ or $u=1,m=2$; for $s=3$ one gets $u=v=0,m=3$. This proves exhaustiveness without any independence assumptions on unmarked port edges.

**Sufficiency.** For a cut in the table, the same cubic degree identity gives imbalance $1-s$. Any matching using exactly $S$ has to use all $s$ entering selected marks and has no outgoing edge across the cut, so its number of entering edges would be at least $s$, whereas balance demands exactly $s-1$. For the complementary doubleton in the singleton row, both prescribed edges would leave the balanced shore and at most one unmarked edge can enter; this is likewise impossible. The table concerns exact membership, not existence or independence of arbitrary paths. It does not exclude low cuts or force an exact dyadic cycle.

For comparison with §1, the stronger unmarked bound comes from retaining the Hall orientation of every edge across the cut rather than independently optimizing where the deleted endpoints go. When both shores of an obstruction contain cycles in $J$, the table gives a cyclic cut of size at most $s$ there. Under the empty-grid and selected-port separation hypotheses in §1 the witness shores do contain cycles in $J$: a surviving vertex on the majority side in each Hall shore loses at most one incident edge to the union of the mark deletion and the selected opposite-color endpoints. It thus has two neighbors in its own surviving shore, and the strict imbalance forces that shore to contain a cycle.

## 4. Eliminating the prescribed-doubleton bridge case in a 3-edge-connected completion

Assume in addition $H$ is 3-edge-connected. If a doubleton signature fails by the first two-mark cut in §3 (the unused mark does not cross and $J$ has only one edge across the cut), then either $J$ has an ordinary 8-cycle or $H$ has a conformal cycle of length divisible by four avoiding all three marks. Thus this row of the Hall obstruction classification cannot survive the no-cycle assumptions of the port-free conformality route.

**Proof.** The cut in $H$ has size three and consists of two disjoint prescribed marks plus the bridge of $J$. By the orientation table all three edges point the same way. Each shore is connected in $J$, since deleting the unique crossing edge separates connected $J$ into the two shores. Each has at least two vertices because the crossing marks are disjoint. The cut endpoints on each shore are distinct: if a vertex had two or three cut incidences, moving it to the other shore would leave a nonempty shore and lower the cut size to at most two, contrary to 3-edge-connectivity. Take the shore not containing the unused mark and cap it with one vertex of the opposite color from its three attachment vertices. The capped graph is finite, simple, cubic and bipartite. Its three cap edges are its only extra edges.

Apply [the two-mark condensation theorem](TWO-MARK-PORT-FREE-CONDENSATION.md) to any two cap edges. Deleting them leaves the shore connected and the cap attached by the remaining edge. The cross-edge exception is impossible because the two marks share the cap vertex. An ordinary 8-cycle or a conformal four-divisible cycle avoiding both edges cannot contain the cap vertex, whose degree after their deletion is one. The ordinary cycle already lies in $J$. For a conformal cycle $C$ let $Q$ match its complement in the cap; at the cap vertex it uses exactly one cap edge. That cut edge in $H$ is contained in a perfect matching of $H$, since cubic bipartite graphs decompose into three perfect matchings by successive applications of Hall. Such a matching uses exactly one edge across this monochromatic three-edge cut: the shore has color imbalance one by cubic degree counting. Retain its edges in the opposite shore and that cut edge, and retain the edges of $Q$ internal to the chosen shore. These form a perfect matching of $H-V(C)$. Since the chosen shore contains no internal marks, $C$ avoids all three marks. This proves the implication.

This only eliminates the missing-doubleton case witnessed by a bridge with two prescribed marks across it, not the other oriented cut types, nonempty odd sign tables, or the exact power-of-two question. Direct audit; no independent review or priority claim.

## Audit and finite cross-check

Direct audit: checked Hall-set balance on both shores, exact orientation in the completion, all four positive boundary possibilities and their converses, the complementary-doubleton implication, and both alternating-cycle product arguments. The [deterministic replay](check_three_mark_hall_cuts.py) compares direct matching enumeration with all ordered cuts on 225 connected marked examples. This cross-check is not the proof. Independent review and Lean verification are absent. Neither port-free conformality for the entire three-chain residual nor the exact dyadic condition is established. No priority claim.
