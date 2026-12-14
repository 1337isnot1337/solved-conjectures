# Erdős–Gyárfás: long quotient cycles in bounded-block turn systems

**Scope.** Restricted structural result for mixed triangle blow-ups, with arbitrarily long block cycles and arbitrary fusion choices. Direct written audit only. No independent verification, formalization, or priority claim.

## Theorem

Let $`H`$ be a finite nonempty simple cubic skeleton. Choose pairwise vertex-disjoint induced cycles called blocks, of lengths in $`[5,M]`$. Contract each block and keep as quotient edges only the edges between chosen blocks, retaining their cyclic port locations. Assume the quotient is simple, has girth at least
```math
D=M+\left\lceil(M-2)/2\right\rceil+2,
```
and at each chosen block the ports represented in the quotient form a nonempty set without an isolated port in the block's cyclic adjacency graph. Then every mixed triangle blow-up of $`H`$ has a power-of-two cycle; as before, each skeleton edge independently links or fuses its triangle ports. It suffices that the specific good-turn quotient walk below have a simple cycle extracted from it of length at least $`D`$, instead of assuming the quotient girth bound globally.

## Finding a routed simple quotient cycle

On oriented quotient edges allow a transition when the outgoing port is adjacent to the incoming port in that block. There is at least one outgoing transition from every state by hypothesis. No transition reverses the current edge. A finite directed closed walk thus exists. Read it as a closed walk in the quotient and take a shortest segment with repeated endpoints. The segment gives a simple quotient cycle of length $`r\ge D`$ with at most one exceptional turn, namely the join at the endpoints. Its other turns use adjacent ports.

## Routing through a block

For an arc of length $`p`$ edges within a block, whose $`f_p`$ fused edges are used, the base length of the lifted local path is $`2p+1-f_p`$. There are $`p+1`$ triangles and $`p-f_p`$ links in the route. A detour through a third port can add one edge independently unless it collides with another detour at a fused off-route edge, as in the attributed mixed cycle-spectrum argument. For the internal block edges the only possible collision is the unused complementary single edge if it is fused; reserve one of its endpoint detours. All other off-route edges creating collisions are fused quotient chords. This uses that the chosen blocks are induced: no additional skeleton edges have both ends in the same block. The chord graph on participating blocks has degree at most $`m-2`$ at a block of length $`m`$, since the current route connects through two distinct ports. Orient it to have indegree at most $`\lceil(m-2)/2\rceil`$ there, by augmenting each component with edges pairing its odd-degree vertices and orienting along Euler tours. For every fused chord, reserve its detour at the head. Reservations refer to unused skeleton edges, so no reserved port is a base vertex. After the reservations no two chosen detours identify the same port into one vertex. All route choices thus produce simple cycles, with the same fixed number $`c\le r`$ of links on the quotient cycle.

For each turn call the shorter ring arc short and the other long; choose arbitrarily in a tie. The local short interval has width at least two: the two terminal detours are not lost to quotient chords because their outside ports are the chosen connectors. Its complement is not a single edge, as $`m\ge5`$, so neither terminal detour is reserved internally. For the long arc $`p\ge\lceil m/2\rceil`$, its $`p+1`$ detours lose at most $`\lceil(m-2)/2\rceil`$ to quotient chords, leaving at least two. If there is a complementary-edge collision, $`p=m-1`$ and at most one more is lost, still leaving at least two.

Starting with all short arcs, switch one block at a time. The sum of local intervals at every stage has width at least $`2r`$. A switch changes the lower endpoint by at most $`2M-3`$ in absolute value: both local minima are in $`[2,2M-1]`$. Since $`r\ge D`$, all the successive stage intervals overlap or meet without missing an integer. In particular the combined interval contains every integer between the all-short lower endpoint $`A`$ and the all-long upper endpoint $`B`$, provided $`B\ge A`$.

## The interval reaches a power of two

For an adjacent turn in a block of length $`m`$, put $`d=\lceil(m-2)/2\rceil`$. The short lower endpoint is 2 if the single edge is fused, 3 otherwise. The long upper endpoint is at least $`3m-1-f-d`$, where $`f`$ counts all fused block edges: the only internal possible lost detour is counted by the fuse flag on the complementary short edge. If the short edge is fused, $`f\le m`$, so the long upper minus twice the short lower is at least $`2m-5-d\ge 2`$. If not, $`f\le m-1`$, and the difference is at least $`2m-6-d\ge2`$. The lower bound uses $`m\ge5`$.

At a nonadjacent exceptional turn, short and long arc lengths $`p,q`$ satisfy $`2\le p\le q`$. Its short lower is at most $`2p+1`$, and its long upper is at least $`2q+2-d`$, because there is no internal collision and at most $`q`$ fused edges on the long arc. Its contribution to the long upper minus twice the short lower is therefore at least $`-2p-d\ge -M-\lceil(M-2)/2\rceil`$. The quotient cycle's $`c`$ links contribute $`-c`$ to $`B-2A`$. Therefore
```math
B-2A\ge 2(r-1)-M-\left\lceil(M-2)/2\right\rceil-r\ge0.
```
The interval $`[A,B]`$ contains the least power of two at least $`A`$, and $`A\ge 2r`$ guarantees it is an admissible cycle length.

## Sources

The triangle representation and mixed-cycle interval are from the [erdos-sweep and Sanjay Keerthan manuscript](https://isitsolved.com/journal/2612.00779/power-of-two-cycles-in-claw-free-graphs-cubic), building on [Nowbandegani, Esfandiari, Shirdareh Haghighi and Bibak](https://arxiv.org/abs/1109.5398). The [10 December 2026 Petersen-cover manuscript](https://hexagonmath.org/pdf/2612.01080v1) discusses pentagon truncations under a facial condition and two-terminal rings with additive spectra. Here the good-turn walk, variable-sized induced blocks, simultaneous fused-chord reservations, and quotient-girth sufficient condition are the exact scope. The unrestricted Erdős–Gyárfás conjecture remains open.
