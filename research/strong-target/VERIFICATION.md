# Lean verification of the Strong Target bound

[Conjecture 10 in *Target Pebbling in Trees*](https://arxiv.org/pdf/2504.10460#page=6) concerns arbitrary connected graphs. The [result here](ROUTING.md) proves the full support discount on a restricted class. For each vertex $u$ and any $v,w$ outside its closed neighbourhood there must be a common neighbour of $u,v,w$. Allow $v=w$. Taking $v=w$ already gives a two-edge path for each nonadjacent pair of distinct vertices.

On finite simple graphs satisfying this condition, [`strong_target`](StrongTarget.lean) proves

```math
\pi(G,D)+s\le\pi_t(G)+1
```

for every nonzero demand $D$ of total mass $t$ and support size $s$. For noncomplete graphs [`single_exact`](StrongTarget.lean) gives

```math
\pi_t(G)=\max(n+2t-2,4t+n-\kappa(G)-2).
```

The complete graph of order at least two has threshold $n+2t-2$. On one vertex both thresholds equal $t$. The single-target formula for graphs with a universal vertex is due to [Alcón, Gutierrez and Hurlbert, Theorem 3](https://arxiv.org/pdf/1903.00554#page=2).

## Checking the meaning of the statements

- [PebblingBase](PebblingBase.lean) uses functions from vertices to natural numbers for both configurations and demands. `Solves` permits stopping when the configuration dominates the demand. Its only other constructor replaces a pair by a single pebble across an edge.
- [PebblingSemantics](PebblingSemantics.lean) proves equivalence with a finite sequence of legal moves by specifying the two changed coordinates and all unchanged coordinates. The lemmas `target_iff` and `single_iff` characterise the two least thresholds through this move relation. The proof gives a finite sufficient mass before using the infimum. The theorem `strong_moves` gives an actual play from any configuration satisfying the discounted bound.
- [PebblingUpper](PebblingUpper.lean) defines vertex connectivity by minimum vertex cut. Deleting a cut leaves two nonempty sides $P,Q$ with no common vertex and no crossing edge. Conversely, deleting everything outside any such $P,Q$ disconnects the graph. Thus the cut size is $n-|P\cup Q|$. The file also proves attainment for noncomplete graphs.
- [PebblingStatements](PebblingStatements.lean) checks the signatures, including the common-neighbour hypothesis, sums and support, the coordinate definition of a move, both thresholds and the cut convention. [PebblingFamilies](PebblingFamilies.lean) checks joins, universal vertices and complements of graphs with maximum degree at most $c$ for $n\ge3c$. It verifies the condition on complements of cycles of length at least six and exhibits witnesses excluding universal vertices and complete multipartite structure.

## The matching argument used in Lean

The [written proof](ROUTING.md) routes along paths after handling direct deliveries. Lean handles both kinds of delivery in one matching. The proof uses [Mathlib’s finite Hall theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/Hall/Finite.lean) and proves the conversion from a matching to legal moves.

### Counts after reservation

Reserve $\min(C_i,D_i)$ at each vertex. Write the surplus as $2p_i+o_i$ with $o_i$ zero or one, and let $d_i$ be the remaining deficit. Use $p,q,k$ for the sums of $p_i,o_i,d_i$ respectively and $b$ for the number of positive $d_i$. Then

```math
M=t-k+2p+q,\qquad s\le t-k+b,\qquad q+b\le n.
```

Here $M$ is the starting mass. The last inequality holds because an odd surplus and a deficit cannot occur at the same vertex. The bound $M+s+1\ge n+2t$ implies $p\ge k$ by substitution. If $p\ge2k$, use [`two_pairs` and `bulk`](PebblingBase.lean). Two pairs can supply a unit at any destination, either directly or via a common neighbour, even if the sources coincide.

Otherwise let $h=2k-p$, so $1\le h\le k$. For any separated $P,Q$, the second mass bound gives $M+s+1\ge4t+|P\cup Q|$. Substitution yields

```math
q+b\ge |P\cup Q|+2h-1+3(t-k)+b-s\ge |P\cup Q|+h.
```

This is [`Enough`](PebblingCut.lean). On complete graphs there are no such sides, and the first mass bound suffices.

### Matching capacities

Use the following slots on two sides, each of total capacity $L=p+q+k-h$.

| Slot | Left capacity | Right capacity |
|---|---:|---:|
| Primary at $i$ | $p_i$ | $d_i$ |
| Relay at $i$ | $o_i$ | $o_i$ |
| One extra slot | $k-h$ | $p-h$ |

Two vertex slots may match if their vertices are equal or adjacent. Each extra slot may match only primary slots on the other side. [PebblingHall](PebblingHall.lean) expands capacities into copies and applies Hall. It suffices to show that any two sets of slots with no allowed match across them have combined capacity at most $L$.

Relay slots together contribute at most $q$ because the two copies at the same vertex can match. If the selected left primary capacity is zero, it and the right extra slot contribute at most $p-h$. The right primary slots and the left extra slot together contribute at most $k$ because they cannot both be selected. The other case of zero primary capacity is symmetric.

If both primary capacities are positive, neither extra slot can be selected. Project the two sets to their vertices $P,Q$. They are separated. Of the $q+b$ distinct vertices with odd surplus or a deficit, at least $h$ are outside $P\cup Q$. Each costs at least one unit of unselected capacity from the budget $p+k+q$ counting each relay once. This proves the required bound $p+k+q-h=L$ in [PebblingCut](PebblingCut.lean).

### Playing the moves

[PebblingRoute](PebblingRoute.lean) reads off $u_i$ unused source pairs matched to the right extra slot and $r_i$ outstanding deficits matched from the left extra slot. The vertex-to-vertex counts have outgoing and incoming sums at $i$ equal to $p_i-u_i+o_i$ and $d_i-r_i+o_i$. With starting configuration $A_i=2(p_i-u_i)+o_i$ and demand $B_i=d_i-r_i$, they satisfy

```math
B_i + 2\,\mathrm{out}_i \le A_i+\mathrm{in}_i.
```

[PebblingMoves](PebblingMoves.lean) proves that these inequalities suffice. If the demand is unmet, some vertex must have more outgoing than incoming units. Otherwise equal total counts force equality at every vertex and hence $B_i\le A_i$ everywhere. Such a vertex has at least two pebbles and a positive off-diagonal entry. Play that edge and decrease its entry by one. The inequalities persist and the mass decreases. This induction handles cycles and never plays a diagonal entry.

The remaining $p-h=2(k-h)$ pairs pay for the $k-h$ outstanding deficits. Superposition combines the two plays with the original reserve. Finally [PebblingPotential](PebblingPotential.lean) verifies the two lower bounds in the [written proof](ROUTING.md#proof) by checking that every legal move is nonincreasing in the corresponding potential.

## A six-vertex example

Label the vertices of a six-cycle in cyclic order from 0 to 5 and take its complement. The connectivity is 3. For $t=2$ the single-target threshold is 9, while two distinct targets have a guarantee at 8.

Starting from $(0,5,0,1,1,1)$, the only pair source is adjacent to neither target 0 nor target 2. Play $1\to3$, $3\to0$, $1\to5$, $5\to2$. This leaves $(1,1,1,0,1,0)$, meeting the split demand. From $(0,7,1,0,0,0)$ the 76 reachable configurations, including the starting one, all have at most one pebble at vertex 0. The cut with sides $`P=\{1\}`$ and $`Q=\{0,2\}`$ gives the same obstruction. The [finite checker](check_routing.py) verifies the moves, the obstruction and the connectivity.

## Reproduction

From the repository root, with Python 3.10 or later and the pinned Lean toolchain, run

```sh
python3 -I -B research/strong-target/check_routing.py
cd lean
lake exe cache get Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Order.Lattice.Nat Mathlib.Combinatorics.Hall.Finite Mathlib.Combinatorics.SimpleGraph.CycleGraph
lake env python3 -I -B ../research/strong-target/verify_routing.py
```

If a dependency is missing from the cache, use `lake build` with the same four module names. The [verifier](verify_routing.py) checks the toolchain and Mathlib revision against the repository pins and compiles in a fresh directory with only dependency paths available. The local run used Lean 4.35.0 and [Mathlib at `56a00585`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). All 11 modules compiled with warnings as errors and passed kernel replay with `leanchecker`. The 14 axiom reports used only `propext`, `Classical.choice` and `Quot.sound`, with no axioms for `common_universal`.

The Python enumeration checks finite examples independently by legal moves. The Lean proof has no order or demand bound. The common-neighbour hypothesis remains essential to the argument. Independent mathematical review is pending.
