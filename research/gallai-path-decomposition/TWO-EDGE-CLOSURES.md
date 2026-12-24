# Two-edge cuts and terminal parity

This is a reduction for [Gallai's path decomposition conjecture](README.md). It does not assert that every 2-edge cut of a hypothetical counterexample is excluded.

Let connected disjoint graphs $`A,B`$ be joined by exactly two edges $`a_1b_1,a_2b_2`$. For now both ports on each side are distinct. On side $`A`$ form a **closure** $`\widehat A`$ by adding $`a_1a_2`$ if absent, or a new two-edge ear between those vertices if the edge was already present. Do the same for $`B`$. Write $`\eta_A=1`$ if the closure uses an ear and some minimum partition of $`\widehat A`$ puts its two ear edges on different paths; otherwise $`\eta_A=0`$. Define $`\eta_B`$ similarly. Then
```math
p(G)\le p(\widehat A)+p(\widehat B)-\eta_A-\eta_B.
```

On a side with a new closing edge, cut its covering path at that edge and put a fresh leaf stub on each of the two exposed ends. This leaves two marked paths; if a fragment had no original edge, its marked path is just the singleton stub. They are disjoint and the count grows by exactly one. On an ear side, split the new degree-two vertex into two distinct leaves. If its edges were on one path, that path likewise becomes two; if already separate, the count does not increase. Each side therefore has a separated partition in the [ring formula](CONNECTOR-RINGS.md), with cost at most its closure count plus one minus its $`\eta`$. Joining along the cut uses two joins and saves two paths. No path crosses twice because both sides are separated, and disjoint vertex sets guarantee simplicity.

If one side has coincident ports and the other has distinct ports, the same argument still works whenever the other side gives **clean separation**. For the coincident side use an arbitrary minimum partition with two new leaves at the common port. It may use transit, but the other side's clean separation guarantees the joins. Thus if the distinct port pair is nonadjacent, we have
```math
p(G)\le p(\widehat A)+p(B^{+2})-1,
```
where $`\widehat A`$ adds the missing edge and $`B^{+2}`$ adds two leaves at the common port.

## Budget consequences

If at least one side has even order, and every even-order side has nonadjacent ports, the sum of the two closure ceilings is at most the original Gallai bound. An odd-order side can add one vertex without changing its ceiling. For a minimum counterexample these closures have smaller order: a connected simple graph with distinct ports on the other side has at least two vertices. With coincident ports on one side, the analogous conclusion follows from the preceding bound when the distinct pair is nonadjacent, the sides are not both odd, and the augmented graphs are smaller in order or, at equal order, smaller in size.

## A terminal lock on two tight odd sides

Assume instead both sides have odd order, have distinct ports, and are **tight**: each has path number equal to its ordinary Gallai ceiling. In a minimum-order, minimum-edge counterexample, the two ports on **each** side have even degree within that side. The following argument does not assume that the internal chords are absent.

Let $`k=|V(G)|/2`$, so $`p(A)+p(B)=k+1`$. Delete either cut edge. The remaining graph, still connected, has fewer edges than $`G`$ and has path number at most $`k`$. The [exact bridge formula](BRANCH-REPLACEMENT.md#exact-bridge-criterion) implies that the one-leaf augmentation at **both** endpoints of the remaining edge must have zero extra cost; costs are nonnegative and $`p(A)+p(B)-1=k`$. A zero leaf cost means an optimal partition of the corresponding side can expose that endpoint. Thus every port is individually exposable in some optimal partition of its side.

No side can expose its two ports on distinct paths of a single optimum. If it could, take an optimum of the other side exposing either port, and join the matching exposed paths across that cut edge. Extend the second path on the first side by the other cut edge; it adds just the endpoint on the other side, so it stays simple. This uses at most $`p(A)+p(B)-1=k`$ paths. In particular mixed terminal parity is impossible: expose the even-degree port, which contributes at least two endpoint paths, and then the odd-degree port is automatically exposed and can be matched to a different path.

Suppose an optimum of $`A`$ has a path $`P`$ from $`a_1`$ to $`a_2`$. Replace $`A`$ and the cut edges by an ear $`b_1-x-b_2`$ with a fresh vertex $`x`$. The new graph is simple and connected and has fewer vertices, since $`|V(A)|\ge3`$. By minimality it has a partition into at most $`(|V(B)|+1)/2=p(B)`$ paths.

If the two ear edges occur on distinct paths, each such path ends at $`x`$. Removing the two edges leaves a partition of $`B`$. Losing even one singleton path would contradict the definition of $`p(B)`$, so the remaining paths form an optimum exposing both ports on distinct paths, which was just excluded. Thus a single path uses the entire ear. Replace the ear by the two cut edges with $`P`$ between them. All new internal vertices lie in $`A`$, preserving simplicity. Add the remaining $`p(A)-1`$ paths of the chosen optimum. This gives at most $`k`$ paths, a contradiction.

Interchanging the sides shows that neither side has a port-to-port path in an optimum. Together with the distinct-path argument, this excludes simultaneous exposure on either side. In particular two odd ports are impossible on a side, since both would be exposed in every optimum. The mixed case was already excluded, so both sides have two even ports. This argument replaces the earlier appeal to path-cycle absorption.

## How a core cut lifts back to the original graph

Use the [reserved-tree core](RESERVED-TREE-PAIRING.md) of a smallest counterexample: delete vertices of degree one or two, but keep all edges between their supports. No two-vertex support crosses a bridge of the core. Its chord was not a bridge after deleting its own degree-two vertex, by the [triangle constraint](DEGREE-TWO-CONTACTS.md#the-support-chord-is-not-a-bridge). Any alternate path there can be shortened to a walk in the core by replacing excursions through other degree-two vertices by their own support chords, and it still avoids the original chord because the supports are disjoint. Thus the chord lies on a cycle of the core.

Consequently every core bridge remains a bridge in the original graph: all low-degree vertices can be put on the side containing their entire support, with no new crossing edges. More generally, a core cut of two edges gives a cut with precisely $`2+t`$ edges, where $`t`$ counts the support chords among its two edges. Put a low-degree vertex from each split support on either side; it contributes exactly one extra crossing edge, and all intact supports contribute zero. In particular the ordinary two-edge reductions apply directly to any core cut that contains no support chord. In the other cases the marked cut has size three or four, which is not covered by this proof.

Low-degree vertices and two-edge cuts have also been used in [Anto–Basavaraju](https://arxiv.org/abs/2211.07159) and [Botler et al.](https://arxiv.org/abs/1706.04334) for particular host classes. Here the closure and tight-side statements hold without a degeneracy or minor assumption; they do not eliminate an arbitrary cut of the low-degree-deleted core.

[Exact-cover fixture checker](verify_two_edge_closures.py).
