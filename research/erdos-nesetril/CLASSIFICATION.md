# Which graphs attain the second maximum?

OpenAI Codex and Cinna Davis, 26 December 2026

Use the notation and the external inputs of the proof at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/SECOND.md>.
Thus $`d=2r+\pi`$, with $`\pi\in\{0,1\}`$, $`K=d^2+r^2`$ and $`q=K-r-1+2\pi`$. The graph
$`T_d`$ is the complete five-cycle blow-up with consecutive part sizes
$`r+\pi,r+\pi,r,r,r`$. Throughout, graphs are finite and simple and their maximum degree is
at most $`d`$.

**Theorem.** For all sufficiently large $`d`$, in the absence of $`T_d`$, the strong
chromatic index is $`q`$ if and only if there is a strong clique of size $`q`$,
equivalently if the graph contains one of the following as a subgraph.

* In even degree take $`T_d`$ minus one edge.
* In odd degree the first pattern is the sharp example in the note. With large parts 4 and
  0, delete $`wy`$ from part 0 to part 1 and add $`wz`$ from part 0 to part 2.
* In odd degree the second family starts from $`T_d`$ with large parts 0 and 1. Take $`w`$
  in part 0 and a set $`D`$ of $`m`$ vertices in part 1 with $`1\le m\le r`$. Delete all
  $`m`$ joins from $`w`$ to $`D`$. Add one vertex $`x`$ joined to $`w`$, all of $`D`$, and
  the whole of part 3. Denote this pattern by $`B_m`$.

The main proof gives strong cliques of size $`q`$ in the first two patterns. The graph
$`B_m`$ itself avoids $`T_d`$. It has $`K+r+1`$ edges and one more vertex than $`T_d`$, and
deleting any vertex loses at least $`r+2`$ edges. In $`B_m`$ keep all remaining joins
except those from $`w`$ to part 4, and keep $`xw`$ and the $`m`$ edges from $`x`$ to $`D`$.
Any nonconflict among remaining joins would require a deleted connector and a spoke to part
4 from $`w`$. Each of the selected new edges conflicts with all joins. The endpoints of
$`xw`$ see parts 1, 3 and 4 between them, and those of an edge from $`x`$ to $`D`$ see
parts 0, 2 and 3. Thus the clique has size $`K-m-r+1+m=q`$. Extra edges in the host cannot
destroy a conflict.

For the converse, exclude $`T_d`$ and all these patterns. Run the minimal counterexample
argument of the note with palette $`q-1`$, minimizing order among graphs excluding the
entire family. The extraction and every first-order estimate are unchanged. We explain the
extra care needed to modify the exterior graph without creating a pattern, then resolve the
equality cases in the final counts.

## Safe exterior edges

Call a pair of distinct unsaturated vertices unsafe if they are nonadjacent and adding
their edge creates a forbidden pattern. The following two properties hold uniformly for
large $`d`$.

1. A set of pairwise unsafe vertices has bounded size.
2. On vertices of degree less than $`d-2`$ the unsafe pairs form a matching.

Here is a proof of the first property. Every forbidden pattern has $`O(r)`$ vertices.
Except for at most two exceptional vertices all vertices have degree at least $`d-2`$ in
the pattern. Its boundary after omitting a single edge in the ambient graph is therefore
$`O(r)`$. The two exceptional vertices in $`B_m`$ are $`w,x`$. All other vertices of that
pattern have degree $`d`$.

For each pattern edge $`uv`$, there are at least $`(r-2)^2`$ simple three-edge paths from
$`u`$ to $`v`$ in the pattern. For an ordinary join on a complete bipartite pair use the
two parts themselves. In the odd one-chord example avoiding the deleted join loses at most
one additional candidate per part. For its chord use the complete pair of parts 4 and 3.
For $`B_m`$, on the partially missing pair between 0 and 1 use the subset of part 0 other
than $`w`$ when both endpoints are ordinary. For $`w`$ to part 1 use parts 4 and 0 minus
$`w`$ as internal vertices. For $`xw`$ use parts 3 and 4, for $`x`$ to $`D`$ use parts 3
and 2, and for $`x`$ to part 3 use the other vertices of part 3 and part 4.

Fix a pairwise unsafe set $`S`$. Any pair in $`S`$ has at most $`r+6`$ common neighbors
before addition. Indeed the added edge must be required by its witness pattern. The first
three templates (the full example, a punctured even example and the odd example with a
chord) have at most two spare degrees per endpoint. A join has at most one triangle in the
template, and the odd chord has at most $`r`$ common neighbors there. In $`B_m`$ all edges
are triangle-free. Only $`w,x`$ have spare degrees and their total spare degree is $`r-1`$,
which bounds any extra common neighbors even for the edge $`wx`$. Consequently any one
witness pattern for two members of $`S`$ contains only boundedly many members of $`S`$. For
the first templates, two vertices in the same part have at least $`d-3`$ common neighbors
even after omitting the added edge. For $`B_m`$ only the two exceptional vertices and the
two endpoints of the added edge could have been unsaturated.

Fix $`u\in S`$ and start with $`Z`$ empty. While some witness for $`uv`$ with $`v\in S`$
includes at least $`r/10`$ neighbors of $`u`$ outside $`Z`$ in the original graph, adjoin
the entire witness to $`Z`$. This takes at most 21 steps. Hence $`|S\cap Z|=O(1)`$ and the
total edge boundary of $`Z`$ is $`O(r)`$. For each remaining
$`v\in S\setminus(Z\cup\{u\})`$, consider a witness and its three-edge paths $`uabc`$ with
$`c=v`$. Fewer than $`(r/10)d`$ can have $`a`$ outside $`Z`$, and $`O(r)`$ have $`a`$
inside and $`b`$ outside, by the boundary count. All steps of the paths are original edges.
At least $`(r-2)^2-(r/10)d-O(r)`$ paths therefore have $`b`$ inside, forcing a linear
number of neighbors of $`v`$ inside $`Z`$ since each $`b`$ occurs at most $`d`$ times. The
same boundary bound leaves only boundedly many such $`v`$. This proves property 1.

For property 2, two vertices of degree less than $`d-2`$ would still both have degree at
most $`d-2`$ after addition. The only possible witness uses them as $`w,x`$ of $`B_m`$,
since in all other templates every vertex has degree at least $`d-1`$. Removing $`w,x`$
from $`B_m`$ leaves a connected graph on vertices saturated already before addition. It is
a whole component of the subgraph induced by saturated vertices, and its external
neighborhood is exactly the pair. Each of $`w,x`$ has at least $`r+1`$ neighbors in that
component, since their degrees there are $`2r+1-m`$ and $`r+m`$. Different pairs correspond
to distinct components, since the component determines its external neighborhood. Two
different such components cannot have a common partner by the degree bound. This proves
property 2.

## Choosing the augmentation

A *large neighbor* of a unit part is an exterior vertex adjacent to a positive limiting
proportion of the ordinary vertices of that part. Here ordinary means having no missing
joins. More precisely, sort the exterior neighbors by number of such links and pass to
diagonal subsequences so every fixed rank has a limiting count divided by $`t`$. A positive
limit at any rank defines a large neighbor. For finitely many specified ranks and parts we
may also fix coincidences and which pairs are unsafe.

We need $`E\le1`$ at $`A=3`$ and $`e\le2`$ at $`A=5`$. The only cases requiring an
augmentation are three unit parts forming a cover, or five unit parts. In either case, if a
unit part has a positive limiting proportion of ordinary vertices without links, it cannot
occur in any blocking cover. If a unit part has no large neighbor, use the sorted blocks
argument of the note on that part, replacing 32 by any fixed integer larger than the bound
of property 1. No largest fiber need be discarded. In each block choose a safe pair,
adjacent pairs allowed, in the current graph. The endpoints have not been used before, so
they are still unsaturated. All but at most one color then leave linearly many vertices
unblocked. This excludes the part except for that color, which suffices as in the note.

In the remaining cases any large neighbor has degree below $`d-2`$ in the exterior. We
select one safe pair among large neighbors and join its ends when needed. Only the color of
a possible pre-existing edge can block through both endpoints at once. If two distinct
large neighbors of the same part are a safe pair, this suppresses that part as before.
Otherwise, by property 2, each part has at most two large neighbors and they are an unsafe
pair when distinct. A positive fraction of total link mass might still be spread over
fibers of size $`o(t)`$. If so, discard the at most two large fibers and use the same block
argument on the rest. Thus we can suppose the large fibers cover all but $`o(t)`$ vertices
in each part.

At $`A=3`$ any safe pair among the large neighbors suffices, since each absent exterior
color must block almost all of each of the three parts. If no pair is safe, at most two
large neighbors carry $`3t-o(t)`$ links. One cannot carry them. Two which form an unsafe
pair must have at least $`3r+1`$ exterior incidences between them, counting their neighbors
in the saturated component from property 2. This leaves at most $`2d-(3r+1)=r+1`$ links,
impossible.

At $`A=5`$ choose a safe pair from two nonconsecutive parts. All but at most one color
cannot then have both parts in its blocking cover. Every such cover must contain the part
between them, so $`e\le2`$. If there were no such pair, the sets of large neighbors on
successive parts in the order $`0,2,4,1,3,0`$ would lie in the same component of the
matching from property 2, counting isolated vertices too. This would put $`5t-o(t)`$ links
at at most two vertices, impossible.

## Equality in the final counts

The preceding argument establishes exactly the exterior bounds needed for (2) and the
subsequent reductions in the note. The only difference in (1) is that the left side is now
$`q-1`$.

In the three-deficit case with $`h=1`$ the bound $`M+r`$ suffices. With $`h=2`$ the only
potential failure needs both $`E=1`$ and $`r+1`$ separate colors for the residual
incidences. Thus all three positive parts have deficit one and form a cover. Write the
residual part as $`P_j`$. The two full exterior vertices $`x,y`$ see all of $`P_{j+2}`$ and
$`P_{j-2}`$ respectively. All vertices of $`P_j`$ must link to $`x`$ or $`y`$. A chord uses
two residual incidences and a link to any other vertex can be paired with a join. Either
would save a color. Both groups have positive limiting proportions, so $`x,y`$ are the only
large neighbors. The augmentation therefore chose this pair. The absent exterior color must
block almost all vertices of both full parts, hence occur at both $`x`$ and $`y`$ after
restriction. It follows that $`xy`$ was an original exterior edge. Now enlarge $`P_{j+1}`$
by $`x`$, set $`w=x`$, and take as $`D`$ the vertices of $`P_j`$ linked to $`y`$. After
orienting the cycle so that $`P_j`$ follows $`w`$'s part, $`y`$ is the extra vertex of
$`B_{|D|}`$. This is forbidden.

For the star argument we need (3) with the right side increased by one.

* Even degree is immediate as $`g=1`$ would give the forbidden punctured example, and
  $`s\ge r`$.
* Odd degree with $`l=0`$ or $`1`$ already has the required slack.
* When $`l=2`$, the bound $`s\ge r`$ follows for $`g\ge2`$ from the same count. For $`g=1`$
  the only way to lose a spoke is a chord from $`w`$ into $`P_2`$, exactly the forbidden
  odd chord example.
* When $`l=4`$, any member of $`D`$ without a chord to $`P_4`$ gives $`s\ge r`$. If all
  have such chords, a singleton $`D`$ gives the forbidden odd chord example with reversed
  orientation. For $`g\ge2`$ the chords form an induced matching and can use one color by
  the estimate of the note. This saves the required color.
* When $`l=3`$, if $`x`$ covers $`P_3`$ completely, the full cost $`g+1`$ requires links
  from $`w`$ and all of $`D`$ to $`x`$, giving $`B_g`$. Otherwise, in the last paragraph of
  the star argument, pair each chord from $`D`$ to $`P_3`$ with a distinct join from $`w`$
  to $`P_1\setminus D`$. Both chord endpoints have spent their only spare incidence and the
  edge from $`w`$ to the chord's end in $`D`$ is missing. The joins are compatible and
  there are $`r+1-g\ge g`$ of them for large $`r`$. These choices are disjoint from the
  spoke pairs and from the special link pairs there. This saves the required color whenever
  chords are present, and without them the cost is already at most $`g`$.

In every case the coloring extends with $`q-1`$ colors, proving the claim subject to the
same theorem inputs as the note. Consequently the strong clique number, fractional strong
index, normalized $`b`$-fold strong index and ordinary strong index all attain their second
maximum on precisely these graphs, by the inequalities in the main proof.

The source comparison and review are at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-nesetril/second-review.md>.
