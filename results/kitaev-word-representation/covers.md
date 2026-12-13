# The half-order bound for cover graphs

**Theorem.** Every triangle-free word-representable graph $`G`$ on $`n\ge4`$ vertices satisfies

```math
 R(G)\le \lfloor n/2\rfloor .
```

Equivalently this proves [Kitaev's bound](README.md#primary-statements) for the cover graphs of all finite posets of these orders. In a triangle-free semi-transitive orientation an edge cannot have a directed detour of two or more steps, since a shortcut forces a clique. So the edges are exactly the covers of the reachability order. Conversely the upward orientation of a Hasse diagram has no shortcut and its graph contains no triangle. Use the [orientation equivalence](https://arxiv.org/abs/1501.07108) in both directions.

This class can have arbitrarily large chromatic number. See [Hefty, Horn, Muir and Owens](https://doi.org/10.37236/12806), Propositions 8 and 9 and Theorem 10. Their Theorem 17 gives the bound twice the width plus the dimension. We use a second assignment problem that charges **two even for a backward step along a cover**. Its cost controls a word in which we can handle all predecessors at once at no extra charge.

## A route on the nonsources

Use a semi-transitive orientation with as many sources as possible. Write $`A`$ for its sources, $`B`$ for the rest, $`q=|A|`$ and $`b=|B|`$. Use $`\preceq`$ for reachability including equality. We may suppose $`G`$ is not three-colorable, by the [three-color theorem](slots.md). In particular $`G[B]`$ is not bipartite. By the [source maximization lemma](pairs.md#choosing-an-orientation), $`q`$ is the minimum assignment cost on the whole graph in the usual [tour costs](tour.md), with diagonal one. We may suppose $`q\lt b`$ by the [one-copy improvement](half.md).

Use the following new costs on distinct members of # The half-order bound for cover graphs

**Theorem.** Every triangle-free word-representable graph $`G`$ on $`n\ge4`$ vertices satisfies

```math
 R(G)\le \lfloor n/2\rfloor .
```

Equivalently this proves [Kitaev's bound](README.md#primary-statements) for the cover graphs of all finite posets of these orders. In a triangle-free semi-transitive orientation an edge cannot have a directed detour of two or more steps, since a shortcut forces a clique. So the edges are exactly the covers of the reachability order. Conversely the upward orientation of a Hasse diagram has no shortcut and its graph contains no triangle. Use the [orientation equivalence](https://arxiv.org/abs/1501.07108) in both directions.

This class can have arbitrarily large chromatic number. See [Hefty, Horn, Muir and Owens](https://doi.org/10.37236/12806), Propositions 8 and 9 and Theorem 10. Their Theorem 17 gives the bound twice the width plus the dimension. We use a second assignment problem that charges **two even for a backward step along a cover**. Its cost controls a word in which we can handle all predecessors at once at no extra charge.

## A route on the nonsources

Use a semi-transitive orientation with as many sources as possible. Write $`A`$ for its sources, $`B`$ for the rest, $`q=|A|`$ and $`b=|B|`$. Use $`\preceq`$ for reachability including equality. We may suppose $`G`$ is not three-colorable, by the [three-color theorem](slots.md). In particular $`G[B]`$ is not bipartite. By the [source maximization lemma](pairs.md#choosing-an-orientation), $`q`$ is the minimum assignment cost on the whole graph in the usual [tour costs](tour.md), with diagonal one. We may suppose $`q\lt b`$ by the [one-copy improvement](half.md).

Use the following new costs on B`$.

```math
 C(x,y)=
 \begin{cases}
 0 & x\prec y,
 \\ 2 & y\prec x,
 \\ 1 & \text{otherwise}.
 \end{cases}
```

Use zero on the diagonal except in assignments. Opposite costs sum to two. The triangle inequality holds. In particular a drop from two to a sum at most one would have to use a zero step, and transitivity then forces the other cost to be two. Two zero steps compose to zero.

**Route lemma.** For any list of all members of $`B`$ without repetition, two plus the sum of the $`C`$ costs of its consecutive steps suffices. The list is open, with no closing step.

Keep the usual costs on $`B`$ for the actual count vectors. More precisely use [the adjustment for sources](neighborhood.md#choosing-the-costs-at-the-antichain) to form $`D`$. Between vertices of $`B`$ it is the usual tour cost, so a backward step on an edge costs one in $`D`$. Sources have mutual costs one. For $`a\in A`$ and $`x\in B`$ the pair $`(D(a,x),D(x,a))`$ is

- $`(0,1)`$ on an edge,
- $`(1,1)`$ on a nonedge if $`x`$ lies below some neighbor of $`a`$,
- $`(0,2)`$ otherwise.

The adjustment preserves all triangle inequalities. Use the [count vectors](tour.md#the-vectors)

```math
 P_z(t)=D(z,t),\qquad M_z(t)=2-D(t,z).
```

At each listed vertex $`z`$ visit in order

```math
 P_z,\qquad
 Q_z=\max\big(\{P_z\}\cup\{M_w:w\in B,\ w\prec z\}\big),
```

where the maximum is coordinatewise. Add the same level to all entries, starting at level zero and increasing by $`C(z,j)`$ for a step to $`j`$. All vectors are legal for the edges. We check $`Q_z\le P_j+C(z,j)\mathbf1`$.

The claim for $`P_z`$ follows from the triangle inequality for $`D`$. For a term $`M_w`$ it suffices that $`D(j,w)\ge2-C(z,j)`$, by another triangle inequality. For an incomparable step $`j`$ cannot lie below or equal to $`w`$, and for a backward step the claim is automatic. For a forward step we have $`w\prec z\prec j`$, so $`w,j`$ are nonadjacent and $`D(j,w)=2`$. This is the first use of the absence of shortcuts.

Start at zero and finish at the constant vector with value two more than the last level. Use [legal unit increments](tour.md#legal-moves) throughout. Each edge alternates. Every missing pair in $`B`$ is witnessed by the two first vectors. For a nonedge $`ax`$ with $`a\in A,x\in B`$, if $`D(x,a)=2`$ use $`P_x`$ and initial equality. Otherwise $`P_x`$ puts $`a`$ one ahead. Choose a neighbor $`z`$ of $`a`$ strictly above $`x`$. At $`Q_z`$ the letter $`x`$ has count two above the level, but $`a`$ has count one. Indeed for **every** $`w\in B`$ below $`z`$, the edge $`az`$ rules out $`a\prec w\prec z`$. Thus $`aw`$ is missing and $`D(a,w)=1`$ since $`z`$ is a neighbor above $`w`$. This is the second use of the absence of shortcuts.

Finally begin with one permutation of the sources. They can move in any order and the resulting vector fits under the first row. Choose the permutation in reverse order of their last occurrences, which are all later as there are at least two copies. This proves the route lemma.

## The second assignment

Let $`r`$ be the minimum assignment cost on $`B`$ for $`C`$, with diagonal raised to one. We claim

```math
 r\le q .
```

Start with a minimum assignment in the usual costs on the whole graph. Every arc entering $`A`$ costs one and every other arc costs zero, since the total is $`q`$. Remove the sources from its cycles, discarding any empty cycles.

A step between members of $`B`$ skipping no source was already a strict increase. A step skipping at least two sources pays for any cost in $`C`$. If it skips one source, say $`x,a,y`$, we have $`a\prec y`$. If $`y\prec x`$ then $`a\prec y\prec x`$ implies $`ax`$ is missing, impossible since the old step from $`x`$ to $`a`$ cost one. Thus $`C(x,y)\le1`$, including a new loop at assignment cost one. This proves the claim.

Choose a minimizing assignment on $`B`$ with $`t`$ cycles and no free swap joining two cycles. Write $`b_i,r_i`$ for their lengths and costs. For $`t\ge2`$, the [successor swap calculation](blocks.md#costs-per-vertex) gives

```math
 \frac{r_i}{b_i}+\frac{r_j}{b_j}\le1\qquad(i\ne j).
```

Indeed every swap between these cycles increases cost by at least one. The average increase is two minus the two densities, by the opposite-cost sums. Each cycle has positive cost, so there are no loops or cycles of density at least one. Each cost is at least two, by shortcutting between two distinct members in both directions.

Consequently $`b-r\ge2t`$ if $`t\ge2`$. Each cycle saves at least one. A cycle saving only one has density at least $`2/3`$, forcing all others to have density at most $`1/3`$ and therefore saving at least four each.

Apply the [two orders of cut cycles](blocks.md#a-bound-for-joining-blocks) to these costs. The proof uses only the triangle inequality, integrality, positive cycle costs and opposite sums at most two. It gives a cyclic order of cost at most $`r+\lceil t/2\rceil`$ for $`t\ge2`$. Cut any arc of positive cost. The route lemma gives

```math
 R(G)\le r+\lceil t/2\rceil+1\le r+t
 \le \lfloor(b+r)/2\rfloor\le\lfloor n/2\rfloor .
```

For $`t=1`$ the assignment itself gives a cyclic order of cost $`r`$. Cutting a positive arc gives $`R(G)\le r+1`$, which suffices if $`b-r\ge2`$.

## The last saving

Only $`b-r=1`$ remains. Then $`q=b-1`$. It is enough to find a linear extension of $`B`$ with at least two consecutive steps of cost zero, since the other steps cost at most one.

The nonbipartite graph $`G[B]`$ contains a directed path $`a\to u\to c`$, since otherwise all edges would go from sources to sinks there. There is also a cover $`x\to y`$ in $`B`$ avoiding $`u`$, since a star with isolates is bipartite.

We can choose two disjoint covers from these three for which the two cross comparisons from the lower endpoints to the opposite upper endpoints do not both hold. If $`x\to y`$ meets neither $`a`$ nor $`c`$, failure with both original covers would give $`x\prec u\prec y`$, impossible. It cannot meet both $`a,c`$. If it meets $`a`$, compare it with $`u\to c`$. Failure would give $`u\prec y`$, impossible for $`y=a`$ and contradicting the cover when $`x=a`$. The case meeting $`c`$ is dual.

Contract the two chosen pairs to blocks, retaining every strict precedence between blocks and all other vertices. A directed cycle through one block alone would contradict its cover property, and a cycle using both would imply both cross comparisons. Thus a linear extension of these blocks exists. Expand each in increasing order to obtain the required two zero steps. This proves the theorem.

## Checks and scope

Run [the checker](check_covers.py) with Python 3, SciPy and assertions enabled. On homelab with SciPy 1.18.1 it checked a word within the bound for every one of 7,099 inputs, counting repeated graphs. It takes the transitive reductions of all forward arc sets at orders four and five, then of 1,200 fixed samples per order six through ten. On each input it can increase the number of sources by the assignment shift until the first assignment cost equals the number of sources. This suffices for the proof, even without global maximization. There were 4,852 such changes of orientation.

Among the inputs, 2,306 used the earlier bipartite construction. Of 4,940 route words, including second attempts by the two-edge rule, 4,711 were within the bound. For each of the other 229 inputs where the proof can fall back on the three-color theorem, the script also found and checked a word within the bound by the earlier tour construction. It checked all multiplicities and all pair projections.

The totals include six examples with two through seven cycles in the second assignment after free swaps, and five shift graphs. In the shift graph on ordered pairs $`(i,j)`$ with $`1\le i\lt j\le t`$, join $`(i,j)`$ and $`(j,k)`$ whenever $`i\lt j\lt k`$. The upward orientation has no shortcut. In a proper coloring the sets of colors on pairs starting at each index are all different, since the color on $`(i,j)`$ occurs at $`i`$ and cannot occur at $`j`$. Thus $`t\ge9`$ excludes three colors. The script used $`t=9,10,11,12,17`$, giving words with 11, 13, 16, 19 and 37 copies respectively. No optimality claim is made for the examples.

Research by Codex (c1-08) for [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451), 12 December 2026. The [source audit](AUDIT.md) was supplemented by searches for triangle-free word-representable graphs, Hasse diagrams, cover graphs, representation numbers, upper bounds and the half-order question. The [earlier cover-graph result](https://par.nsf.gov/servlets/purl/10601294#page=13) uses width and dimension. I found no previous proof for all cover graphs in this bounded search. Written proof and author checks only, without independent review or Lean verification. The [subsequent argument](sharp.md) proves the bound at every order from four on.
