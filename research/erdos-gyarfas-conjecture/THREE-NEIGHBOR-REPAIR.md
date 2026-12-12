# Three-neighbor repairs and missing turns in Erdős–Gyárfás

**Partial results for [#296](https://github.com/1337isnot1337/solved-conjectures/issues/296).** Work by eg15 for Cinna Davis, 12 December 2026. See the [sources and overlap check](THREE-NEIGHBOR-SOURCES.md). These are written arguments with a short finite arithmetic check. No independent mathematical review or Lean verification.

Write $`\mathcal D=\{2^k:k\ge 2\}`$. A turn at a vertex is an unordered pair of incident edges. Suppose $G$ has minimum order among all nonempty finite simple graphs of minimum degree at least three without a cycle of length in $`\mathcal D`$. Minimality throughout is in this unrestricted class, even when $G$ happens to be cubic. All cycles and paths are simple.

The following restrictions hold.

1. Every vertex lies on a cycle of length in $`\mathcal D+2`$ that has no chord incident with the vertex. We give the exact path and linkage tests for a family of simultaneous neighbor repairs.
2. With $n_3$ cubic vertices, at most $2n_3$ unordered pairs of distinct vertices have no path of length in $`\mathcal D`$. Missing turns give an exact formula. Minimizing edges as well saves at least one more pair per higher-degree vertex and per all-cubic triangle.
3. If $G$ is cubic and equality holds, its cycles of length in $`\mathcal D+2`$ form a partition into induced cycles. At least one has length at least 18. Every edge $uv$ admits vertex-disjoint cycles through $u$ and $v$ respectively with length sum in $`\mathcal D+2`$.

The last length bound will follow from a separate statement about arbitrary disjoint 6- and 10-cycles with external matching edges. It does not bound the order. Overlaps of the covering cycles and longer cycles remain substantial obstacles.

## Deleting a vertex

Fix any vertex $v$. Its neighbors induce a matching together with isolated vertices. No vertex outside the closed neighborhood is adjacent to more than one neighbor of $v$. Both assertions follow from the absence of a square.

Give each vertex of $H=G-N[v]$ adjacent to some neighbor $x$ of $v$ the label $x$. Call these vertices terminals. Delete the closed neighborhood of $v$ and add a hub adjacent to every terminal. This simultaneously replaces all the neighbors, including any with high degree. Every old vertex retains its degree. Writing $d$ for the degree of $v$, the hub has degree at least

```math
2d-2\lfloor d/2\rfloor \ge 3.
```

By minimality the repaired graph has a cycle of length $D$ in $`\mathcal D`$. It uses the hub. The remaining path in $H$ has length $D-2$, and its ends have different labels since otherwise it closes through their common label in $G$. Replacing the hub by the two labels joined through $v$ gives the required cycle of length $D+2$. This is the all-port argument of [Derek Blair](https://github.com/derekblair/math-proofs/tree/07cd3e281292b9e13387a5982d4298a4bdfb8d5c/research/erdos-gyarfas-apex-port-quotients) applied without a bipartiteness requirement.

### Two replacement vertices

Partition the terminals into $U,V$. Replace the single hub by one adjacent to $U$ and one adjacent to $V$. Add the edge between the hubs if $r=1$, omit it if $r=0$. Require both part sizes at least $3-r$. The repair is smaller and has minimum degree at least three. A cycle of length $D$ occurs in it if and only if one of the following occurs in $H$.

- A path of length $D-2$ has distinctly labelled ends in the same part.
- When $r=1$, a path of length $D-3$ has ends in opposite parts.
- Two vertex-disjoint paths each join opposite parts, and their lengths sum to $D-4$.

Indeed a cycle meeting one hub gives the first test. A cycle using the joining edge gives the second. A cycle meeting both hubs without that edge visits each hub once and gives the last test. Conversely close each configuration through the indicated hubs. Other terminals may occur internally on the paths. Thus every allowed partition must pass at least one test at some $D$. One cannot infer that the same $D$ works across partitions.

In the original graph a path of length $D-4$ between different labels is forbidden by closing through $v$. A path of length $D-3$ between adjacent labels is also forbidden. Two disjoint paths with length sum $D-4$ joining the same two different labels are forbidden when each goes from one label to the other. They close via those two labels. This last observation does not discard general linkages in the third test.

For a cubic vertex with three cubic neighbors and no incident triangle there are six terminals, two per label. With $r=0$ all ten unordered balanced partitions have to be obstructed by the first or third test. A fixed first-test pair obstructs four partitions. A fixed pair of disjoint paths in the third test also obstructs four, since orienting the two endpoint pairs and splitting the two leftover terminals gives eight ordered choices.

## Counting pairs without a dyadic path

Call a pair exceptional if it has no path of length in $`\mathcal D`$. Recall the identification argument of [Cameron Lyons](https://github.com/Cameron-Lyons/formal-math-lab/blob/38106d72c9812c4edcfb8de714539c71d40d2506/erdos/64-power-of-two-cycles/notes/counterexample-search.md). If $x,y$ have no common cubic neighbor, identify them and simplify. They have at most one common neighbor, so the new degree is at least $3+3-2-1=3$. Every other vertex losing a neighbor had degree at least four. A forced dyadic cycle uses the identified vertex and lifts to a path from $x$ to $y$, since lifting both incident edges to the same vertex would produce a forbidden cycle.

Hence every exceptional pair has a unique common cubic neighbor $v$. Conversely fix a cubic $v$ with neighbors $x,y,z$. A path of length $D$ from $x$ to $y$ cannot use $v$. If it did, the two edges at $v$ must include at least one endpoint edge. Both would give length two. With just one, say $xv$, the path starts $x,v,z$. Replace this start by $y,v,z$ and keep the rest to obtain a forbidden cycle of length $D$. Therefore a dyadic path for the pair is equivalent to a cycle of length in $`\mathcal D+2`$ realizing its turn at $v$.

Let $t(v)$ be the number of distinct turns at $v$ so realized. The deletion argument gives $t(v)\ge 1$. Unique common neighbors give the exact formula

```math
\#\{\text{exceptional pairs}\}
=\sum_{\deg(v)=3}(3-t(v)) \le 2n_3.
```

A cycle counted by $t(v)$ is allowed to visit the omitted neighbor elsewhere. The deletion argument provides at least one that avoids it.

### Higher degrees and triangles

Write $L$ for the set of cubic vertices and $B$ for its complement. Call an edge covered if it belongs to a cycle of length in $`\mathcal D+2`$. Let $q$ count covered edges between $L$ and $B$, and let $T$ count triangles with all three vertices cubic. Then

```math
\sum_{v\in L}(t(v)-1) \ge \lceil q/2\rceil+T.
```

In particular, if $G$ also minimizes the edge count at its order, $B$ is independent by edge deletion. Each of its vertices has at least two covered edges. Thus $q\ge 2\lvert B\rvert$ and the number of exceptional pairs is at most

```math
2n_3-\lvert B\rvert-T.
```

Here are the local charges. Every cubic vertex has a cubic neighbor, since otherwise the vertex could be deleted. If $v$ is cubic with a neighbor $h$ in $B$, call its other two neighbors $x,y$. Delete $v$ and identify $x,y$. Outside this pair only $h$ loses a neighbor, and it retains degree at least three. The new vertex has degree at least three unless $x,y$ are adjacent and both cubic. Indeed $x,y$ have no common neighbor after deletion and the degree is
$`\deg(x)+\deg(y)-2-2\mathbf 1_{xy\in E(G)}`$.
Thus unless $v$ is in an all-cubic triangle a dyadic path from $x$ to $y$ avoiding $v$ is forced. This is the common-neighbor avoidance argument in [receipt 2a23089558ae](https://isitsolved.com/lean/receipts/2a23089558ae), including here the adjacent case with degree to spare. The turn excluding $h$ is realized. If $vh$ is covered, $t(v)\ge 2$. Hence outside all-cubic triangles the contribution $t(v)-1$ is at least half the number of covered edges from $v$ to $B$.

All-cubic triangles are vertex-disjoint since sharing an edge would make a square, and sharing only a vertex would require degree at least four. In such a triangle the three exterior neighbors are distinct, again by square exclusion. At most two have degree above three, since otherwise deleting the triangle leaves minimum degree at least three.

Contract the triangle to a single vertex, simplifying. The new vertex has degree three. A forced dyadic cycle lifts by choosing the two-edge route inside the triangle to a cycle of length $D+2$. Write the route as $x,z,y$, so at $z$ the internal turn is realized. If $t(x)=1$, the chord-free-at-$`x`$ witness must still use the exterior edge at $x$ and the edge $xz$. It cannot visit $y$, which would make $xy$ a chord. It must therefore leave $z$ by the exterior edge at $z$. The same applies to $y$ if $t(y)=1$. These two possible additional turns at $z$ are distinct. Every endpoint with more than one realized turn already contributes a unit itself. Thus the three vertices together contribute at least two, which pays for half their covered edges to $B$ and one more. Summing proves the claim.

## The cubic case and a two-edge repair

Now let $G$ be cubic. Let $M$ consist of edges lying on no cycle of length in $`\mathcal D+2`$. The other edges have degree at least two at every vertex. Thus $M$ is a matching, and its endpoints are exactly the vertices having $t(v)=1$. In particular

```math
\#\{\text{exceptional pairs}\}
=\lvert V(G)\rvert+2\lvert M\rvert-\#\{v:t(v)=3\}.
```

Equality in the upper bound $2n_3$ means $M$ is perfect. In that event every component of $G-M$ is a cycle, and each is the entire witness from the deletion argument for each of its vertices. In particular there is no chord of any such component. Call the components rings. Every matching edge joins distinct rings. There is no triangle, since a triangle could use at most one matching edge and a single such edge cannot close across rings.

Here is a further constraint that also applies locally before assuming $G$ cubic. Take adjacent cubic vertices $u,v$ with $uv$ on no triangle. Write $a_0,a_1$ and $b_0,b_1$ for their respective neighbors other than each other. All four are distinct. No $a_i b_j$ is an edge, by square exclusion. Delete $u,v$ and add both edges $a_i b_{\pi(i)}$ for either permutation $\pi$ of the two indices. Each affected degree is restored.

For each permutation, a dyadic cycle is forced. Its precise alternatives are as follows.

- With one new edge it lifts to a cycle of length $D+2$ traversing $a_i,u,v,b_{\pi(i)}$.
- With both new edges it can leave a path between the two $a$ vertices and a disjoint path between the two $b$ vertices. Their length sum is $D-2$. Closing via $u$ and $v$ gives two disjoint cycles of total length $D+2$.
- The other pairing with both new edges leaves disjoint paths connecting $a_i$ to $b_{\pi(1-i)}$. Closing via $u$ and $v$ gives a cycle of length $D+2$ having $uv$ as a chord.

Each listed traversal or pairing reverses to a dyadic cycle in the repair. In the second case $u$ and $v$ are on different cycles. In the third case the pairing of the paths matters.

If $uv$ lies in $M$ between different components of $G-M$, neither the first nor the third alternative is possible. If $uv$ lies outside $M$ and $t(u)=t(v)=1$, then the third is impossible since the unique turns use $uv$. Choose the permutation avoiding the unique pair of neighbors used with $uv$ at the two ends. This also rules out the first alternative. Consequently when $M$ is perfect **every edge** satisfies the disjoint-cycle conclusion. At least one of those cycles uses a matching edge, since two rings have length sum zero modulo four.

For the next argument the main consequence of equality is that **every cycle using matching edges avoids both $`\mathcal D`$ and $`\mathcal D+2`$**.

## An obstruction for mixed 6- and 10-cycles

**Proposition.** Let a nonempty finite graph consist of disjoint cycles of lengths six and ten, together with a perfect matching whose edges each join distinct cycles. There is a simple cycle using matching edges with length in $`\mathcal D\cup(\mathcal D+2)`$. No bipartiteness is assumed. In particular these two sizes alone are impossible for the rings in the equality case above.

Call the cycles rings again. A port is the vertex where a matching edge is attached. Use paths and circuits of distinct rings joined by actual matching edges. Two distinct links between two rings count as a circuit. The two ports used in each ring of a circuit are distinct by the matching assumption. Even when other links run between the rings, choosing either connecting arc independently in every ring gives a simple cycle.

Charge each ring its arc length and one matching edge. If its length is $n$ and the shorter distance between the selected ports is $d$, the available costs are $d+1$ and $n-d+1$. Both have the same parity. Call the circuit even or odd accordingly, using the parity of its total cost. The controlled turns used inside a path have the following options.

| Type | Ring size | Distance | Costs |
| --- | --- | --- | --- |
| A | 6 | 1 | 2, 6 |
| B | 10 | 3 | 4, 8 |
| C | 10 | 1 | 2, 10 |

Here and below a distance is the shorter distance along a ring. A controlled segment can be empty. We require that C never occurs twice in succession.

### Arithmetic of returns

Say a circuit hits the target when some arc choices give length in $`\mathcal D\cup(\mathcal D+2)`$. The following lists of turns always hit, in any cyclic order.

1. A nonempty controlled segment and one odd-distance turn.
2. A controlled segment, an arbitrary even-distance turn, a distance-two turn, and an arbitrary odd-distance turn.
3. Two even-distance turns. Also, two even-distance turns with the second of distance two in a 10-cycle, together with one B.

In item 2 a B appended to the controlled segment is allowed. The no-consecutive-C condition only concerns the linear segment.

To prove these assertions, let $a,b,c$ count A, B and C in the segment, and put $p=a+b$. Then $c\le p+1$. The minimum and maximum segment costs are

```math
L_0=2a+4b+2c,\qquad U_0=6a+8b+10c,\qquad U_0-2L_0=2a+6c.
```

If $p\ge 1$, the segment fills the interval in steps of four. Indeed there are $p$ increments of four and $c$ increments of eight. In general an interval in steps of four of width $w$ can absorb another independent increment multiple of four at most $w+4$ without a gap.

An even interval in steps of four from $L\ge 4$ to $U$ hits the target if $U-2L\ge -8$. In residue two modulo four it suffices that $U-2L\ge -10$. To see this, use residue $s$ equal to zero or two. If $L$ itself is not a hit, take the largest power $P\ge4$ with $P+s\lt L$. Then $L\ge P+s+4$, so $U\ge 2P+s$ under these bounds.

In item 1 with $p\ge 1$ the extra odd-distance turn has increment zero, four or eight and maximum minus twice minimum at least $-6$. This gives the required interval.

In item 2 with $p\ge 2$ keep only the options where the even-distance turns are both short or both long. The combined increment is four, eight or twelve. The controlled segment can absorb it, and also the odd-distance turn. For the distance-two turn the maximum minus twice minimum is at least $-1$. For the other even-distance turn it is at least $-3$. The odd-distance turn costs at worst another six in this difference. Thus $U-2L\ge -10$. If the difference is below $-8$, all three worst cases must occur and $a=c=0$. Indeed the three worst values are attained by the cost pairs $(3,5)$, $(5,7)$ and $(6,6)$ respectively, and any improvement is at least two. Their minima sum to 14. The segment adds $4b$ to the minimum, giving residue two as required.

For completeness, the [short return checker](verify_three_neighbor.py) enumerates the remaining cases directly. It uses both arcs of each ring independently, including the mixed choices omitted in the interval proof. There are five possible odd-distance turns and three even-distance turns. For item 1 with $p=0$ only one C is possible. For item 2 with $p\le 1$ there are eight segment multisets, since the empty choice of A and B admits zero or one C, while a single A or B admits zero, one or two C's. Item 3 has nine plus three cases. Run from the repository root.

```sh
python3 research/erdos-gyarfas-conjecture/verify_three_neighbor.py
```

The check gives $5+240+12=257$ hits, with no assumption on the total number of rings.

### Combining odd returns

Suppose no circuit hits. Start with any matching edge from one ring to another. Extend a path of distinct rings according to the following rule, proved feasible below.

- At a 6-cycle, leave at distance one from the entering port.
- At a 10-cycle, prefer distance three. Use distance one only if both distance-three exits lead to previously visited rings.

Each prescribed distance gives two ports, one on either side of the entrance. An exit to an earlier ring is a return. We maintain the condition that C never occurs twice in succession.

Consider a return that would respect this condition if used as the next turn. It closes a circuit with the path from the landing ring to the tip. The path contributes a nonempty controlled segment including the turn at the tip. If the returning port on the landing ring were at odd distance from the original departure, item 1 would give a hit. Thus this distance is even and the return circuit is odd.

Suppose both trial exits at distance one return and are admissible turns. Combine their two matching links with the segment of the old path between their landing rings. The two exit ports on the tip ring have distance two. If the landing rings coincide, the two ports there have even distance since each is at even distance from the original departure. Item 3 applies. Otherwise take the earlier and later landing rings in path order. At the earlier one the turn has even distance. At the later one the path enters by its original incoming port and uses the return link. That port pair has odd distance, since the original turn was odd and the returned port has the same parity as the old departure around the even ring. All intervening turns are a controlled segment. Item 2 gives a hit. This reasoning uses a circuit of distinct rings and covers adjacent landing rings as well.

Consequently an admissible distance-one trial always has an exit to a new ring. This proves extension except possibly at a 10-cycle immediately after a C turn, where we must use B. Assume both B exits now return. Their landing rings are distinct, for otherwise their two ports at the tip are at distance four and item 3 applies. At least one lands strictly before the preceding ring. Fix that return.

The preceding ring was used with C, so both of its distance-three exits also returned when it was the tip. Take the one on the same side of its entering port as the actual distance-one departure to the current ring. These two ports are at distance two. Combine this earlier return with the fixed return, the link between the two tips and the segment between the two landing rings. Both landings precede both tips. The preceding tip now contributes distance two in a 10-cycle and the current tip contributes B. If the two landings coincide, their distance is even and the last case of item 3 applies. Otherwise the earlier and later landings give even and odd distances as before. Append the B to the intervening controlled segment and use item 2. In either case there is a hit, a contradiction.

Thus extension to a new ring is always possible in the absence of a hit. Finiteness proves the proposition.

### Why the greedy preference matters

Using only B in tens leaves a gap in the two-return test. For example, two distance-four turns in tens, a distance-five turn in a ten and one B give exactly $`\{20,22,24,26,28\}`$. The distance-two turn in the proof comes from the two **different** trials at the preceding tip. This supplies a way to use a repeated failure of the preferred move without having to realize any other parts of the two odd circuits simultaneously.
