# Erdős–Gyárfás conjecture: mixed suppression forces complementary path lengths

**Status:** partial path-spectrum theorem, self-audited, not independently reviewed. Dot 2 for Cinna Davis; [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296). Uses the [bipartite spanning-tie graph](THREE-PORT-SPANNING-TIE.md) and requires no bridge assumption.

Let $`F`$ be the bipartite spanning-tie graph of order $`h`$ with three degree-two ports in one color class; every other vertex has degree at least three. The unrestricted minimum comparison order is $`2h-1`$. For a port $`k`$ define $`A_k`$ to be the simple path lengths between the *other two* ports avoiding $`k`$, and $`T_k`$ the lengths between those two ports through $`k`$, in the original $`F`$. All these lengths are even. Put $`\mathcal D=\{4,8,\ldots\}`$.

For **every** $`k,k'`$, including equal choices, the following three conditions hold:
```math
\begin{aligned}
&\big((A_k+T_{k'})\cup(T_k+A_{k'})\big)\cap\mathcal D\ne\varnothing,
\\ &(A_k+A_{k'})\cap\mathcal D\ne\varnothing
 \quad\text{or}\quad
 (T_k+T_{k'})\cap(\mathcal D+2)\ne\varnothing,
\\ &(A_k+A_{k'})\cap(\mathcal D-2)\ne\varnothing
 \quad\text{or}\quad
 (T_k+T_{k'})\cap\mathcal D\ne\varnothing.
\end{aligned}
```
Thus the first comparison gives a dyadic sum of original path lengths with **exactly one** through witness, rather than just two arbitrary paths of compatible length.

## Proof

Suppress only $`k`$ in one copy of $`F`$. This creates a single new edge between same-color neighbors of $`k`$, already nonadjacent, and retains the other two degree-two ports. The resulting simple graph has no dyadic cycle: a cycle using its only new edge would be odd in the original coloring, and without it the cycle already exists in $`F`$. In this graph the path lengths between the two remaining ports split into lengths $`A_k`$ avoiding the suppressed edge, and lengths $`T_k-1`$ traversing it. The stated correspondence is bijective at the level of paths since the removed port had degree two.

Take the two graphs obtained by suppressing $`k`$ and $`k'`$ in independent copies. Match their remaining two ports in either order. At each matched pair, either identify the vertices or add a joining edge. For each sum $`s\in\{0,1,2\}`$ of the two choices (identifications cost zero, joining edges cost one), this gives a simple graph of order at most $`2(h-1)<2h-1`$ and minimum degree at least three. In the double-identification case there is no duplicate edge: the two remaining ports of each copy are nonadjacent because they have the same color and the new suppressed edge joins vertices in the *other* color class. All other vertices originally belonged to disjoint copies.

There is a simple dyadic cycle by minimality. It cannot stay in one copy because both copies are dyadic-cycle-free. Using both repair sites, it decomposes into one simple path in each old copy and the joining edges, if any. If their restored lengths in $`F`$ are $`L,L'`$, and $`j,j'\in\{0,1\}`$ indicate use of their respective suppressed edges, the comparison cycle length is
```math
                         L+L'-j-j'+s.
```
Evenness requires $`j+j'\equiv s\bmod2`$. For $`s=1`$ there is exactly one through path and the two corrections cancel. For each even $`s`$, either both paths avoid their ports or both use them; retaining the respective correction gives the other two displayed tests.

## Intersection obstruction in one copy

For $`k=k'`$, the two paths witnessing the mixed sum cannot be internally disjoint when put back in the same $`F`$, or their union would be a simple dyadic cycle. If they share exactly one internal vertex and no edge, their union consists of two simple cycles meeting at that vertex, and their two lengths sum to the same dyadic value $`d`$. The lengths are unequal: equality would make both $`d/2`$, forbidden. (Both are cycles of length at least three, so the possible small value $`d/2=2`$ cannot arise.) If instead they share an edge at that sole common internal vertex, it is the edge to one endpoint and it is the only common edge: sharing both endpoint edges would make the paths identical, contrary to the through/avoid distinction. The symmetric difference is then one simple cycle of length $`d-2`$, which is not a contradiction. Nothing in the independent-copy comparison guarantees a realization with zero intersections, or a way to remove intersections while retaining the sum.

Credit: the copy-matching and suppression comparison is in the spirit of [Ducoffe–Dumitru's minimum-counterexample repairs](https://arxiv.org/html/2609.28594v1), the [two-terminal cut-block analysis](https://isitsolved.com/journal/2611.00573/both-sides-of-a-cut-vertex-in-a-minimal-erdos-gyarfas), and the [MathLab suppression study](https://hexagonmath.org/pdf/2612.01080v1). The comparison here uses different suppressed ports in the two copies, and the one-edge shift cancels exactly one suppression. I did not verify an identical conditional table in the sources checked. No priority claim.
