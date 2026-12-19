# Booking connected blue clique regions at the BEC threshold

**Status:** Structural partial only. Direct written self-audit; no independent review, Lean certification, unrestricted resolution, or priority claim.

Retain the [full-capacity multiple-mark theorem](https://github.com/1337isnot1337/solved-conjectures/blob/6759e99ec6c91cc63f87f10a2a2eddd686747a7e/research/bec-full-capacity-multiple-marks.md), except that booked cliques may have edges to each other. Every inter-clique edge must have at least one marked endpoint. For a mark x, let $b_x$ be the number of other booked cliques in which it has an unmarked blue neighbor. For a booked clique A put
~~~math
H_A=\sum_{x\ {\rm marked\ outside}\ A:\ x\ {\rm touches\ an\ unmarked\ slot\ in}\ A}64b_x.
~~~
Require $|A|+H_A\le s+1$ for each A. The ordering of marked slots must have at most d earlier neighbors in the original core-overlap graph and at most $s/100$ earlier neighbors along inter-clique blue edges between two marks. It is enough to have the maximum inter-clique marked-to-marked degree at most $s/100$ and use a degeneracy order of the original overlap graph. Use $r=\max(0,3d-1)P$ as before, with P counting only edges of the core-overlap graph. All other light, core and buffer conditions are unchanged. Then the graphs pack against any red graph of maximum degree at most s.

## Booking step

Reserve the disjoint sets of $s+1$ prospective fillers from equitable color classes, one set per clique, just as in the full-capacity proof. Choose marked preimages from the other large classes in the specified order. In addition to the original candidate exclusions, enforce:

1. A marked preimage is red-nonadjacent to every earlier marked preimage where the blue marks have an inter-clique edge. This excludes at most $s^2/100$ candidates.
2. For a mark x with $b_x>0$, its preimage has at most $64b_x$ red neighbors in the **union** of the prospective filler sets of the foreign cliques counted by $b_x$. That union has $b_x(s+1)$ vertices. Counting all red edges incident to it rules out at most $s(s+1)/64$ candidates with too many neighbors. There is no exclusion for $b_x=0$.

In total the exclusions, including the original distinctness, same-clique independence, own-filler and overlap restrictions, are at most
~~~math
\frac{9s^2}{800}+\frac{s(s+1)}{2}+\frac{s(s-1)}{3}
+\frac{s^2}{100}+\frac{s(s+1)}{64}
<\frac{7s(s+1)}8.
~~~
The right-hand side is the old candidate lower bound. Greedy marked booking therefore succeeds. For each clique A remove from its prospective fillers all red neighbors of its own marks and of every mark that has a blue neighbor among the unmarked slots of A. The local marks cost at most their count $g_A$; foreign marks cost at most $H_A$. There remain at least $s+1-g_A-H_A\ge |A|-g_A$ available fillers. Choose an exact subset.

Any remaining filler permutations now meet all requirements inside the whole booked region. Each clique has an independent red preimage. Cross-clique two-mark edges are satisfied by the greedy marked placement, and a cross-clique edge from a mark to an unmarked slot cannot collide because the corresponding foreign marked preimage has no red edge into the chosen fillers. There are no cross-clique edges with two unmarked endpoints. After fixing the bookings, light permutations and the row-specific core construction see the same hypotheses as before. The ordinary buffer test is unchanged.

## Exact equality with a connected booked region

For sufficiently large even s, take $L=s+2$, even h asymptotic to a sufficiently large constant times $\sqrt{s}\log s$, and $w=s-h$. Use $L$ core cliques of order w. Put $t=\lfloor s/1000\rfloor$, $c=s-w/2-t+1$, and $m=\lfloor 3Lh/(4c)\rfloor$. Use m booked cliques of order c in a cycle, each with two marks. In each booked clique join the marks to complementary halves of a distinct core cluster. In addition, join the first mark of each booked clique to t distinct unmarked slots of the next booked clique in the cycle.

Every first mark has degree $(c-1)+w/2+t=s$. Each second mark has degree $s-t$ and each unmarked booked slot has degree at most c. Core slots still have degree at most w. There are no light E-to-core edges. The graph on marked slots defined by core overlap is a matching, and there are no inter-clique edges with two marks. Each clique has $H_A=64$, so $|A|+H_A\le s+1$ for large s. The booked blue region is connected, with a growing mark-to-unmarked interface at every step on its cycle.

Use a disjoint cycle power of maximum degree at most $s/1000$ on the remaining Q buffer slots. Then $Q\sim sh/4$, $m\le2h$ for large s, $r=2m\le4h$, and $\mu'\sim h/4$. Consequently $T'\le5h$ for large s, the width test holds with the chosen h, and the buffer load is below $1/16$. For red maximum degree s the degree product is exactly $Ls+1$. Earlier mutually anticomplete booking tests do not apply to this prescribed region. The example does not rule out alternate decompositions.

## Audit and source limits

The written audit checked both extra greedy exclusion counts, the distinction between prospective and chosen fillers, the charge for foreign marks, and that no new conflict can be introduced by a later light permutation. [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1) and [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1) treat fixed actual degree; Kim–Liu also treat fixed general slack. A written proof of Kun's exact large-order announcement remains unverified. The need for a supplied smooth core, restricted booked interfaces and explicit load bounds remains. No priority claim is made.
