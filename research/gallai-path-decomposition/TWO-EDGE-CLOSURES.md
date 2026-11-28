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

In a minimum-order, minimum-edge counterexample, a two-edge cut with distinct ports on each side and **both** side orders odd is excluded if either closure can stay within its inductive bound while splitting its new ear. It is also excluded if either closure enjoys one unit of slack below its ordinary ceiling. In fact the sum of the two closure ceilings is $`\lceil |V(G)|/2\rceil+1`$ for odd sides, regardless of whether either closure adds a vertex. Both closure graphs are smaller because each odd side has at least three vertices. When a side is even and has nonadjacent ports, closure does not consume any parity slack there. In particular a distinct-port two-edge cut in a minimum counterexample must either have two odd sides or have adjacent ports on at least one even side; the sum of the two ceilings is then already the desired bound. In the coincident-port case with the distinct pair nonadjacent, the same conclusion holds if the side orders are not both odd and the individual augmented graphs are smaller in order or, at equal order, smaller in size. The displayed bound and the ceilings give this directly.

## A terminal lock on two tight odd sides

Assume instead both sides have odd order, have distinct ports, and are **tight**: each has path number equal to its ordinary Gallai ceiling. In a minimum-order, minimum-edge counterexample, at least one side's two ports have even degree **within that side**. The following argument does not assume that the internal chords are absent.

Let $`k=|V(G)|/2`$, so $`p(A)+p(B)=k+1`$. Delete either cut edge. The remaining graph, still connected, has fewer edges than $`G`$ and has path number at most $`k`$. The [exact bridge formula](BRANCH-REPLACEMENT.md#exact-bridge-criterion) implies that the one-leaf augmentation at **both** endpoints of the remaining edge must have zero extra cost; costs are nonnegative and $`p(A)+p(B)-1=k`$. A zero leaf cost means an optimal partition of the corresponding side can expose that endpoint. Thus every port is individually exposable in some optimal partition of its side.

No side can expose its two ports on distinct paths of a single optimum. If it could, take an optimum of the other side exposing either port, and join the matching exposed paths across that cut edge. Extend the second path on the first side by the other cut edge; it adds just the endpoint on the other side, so it stays simple. This uses at most $`p(A)+p(B)-1=k`$ paths. In particular mixed terminal parity is impossible: expose the even-degree port, which contributes at least two endpoint paths, and then the odd-degree port is automatically exposed and can be matched to a different path.

If both sides have both ports odd, in every optimum on each side the ports are the two ends of a single path, with exactly one endpoint occurrence at each. Join those two port-to-port paths by the cut edges into a cycle $`C`$. Some other path $`Q`$ of an optimum meets one of the port-to-port paths. Indeed if no other path meets that path, connectedness makes it the entire side, which would have path number one; an odd side with distinct ports has order at least three and its presumed tight count is at least two. A vertex on the opposite side of $`C`$ has degree two in $`C\cup Q`$. The path-cycle absorption result [Arumugam–Hamid–Abraham, Lemma 18](https://doi.org/10.1155/2013/721051) partitions $`C\cup Q`$ into two paths. This replaces three original paths by two and covers the two cut edges, yielding the contradiction. Thus at least one side has even/even ports, and on such a side simultaneous optimal endpoint exposure is impossible.

## How a core cut lifts back to the original graph

Use the [reserved-tree core](RESERVED-TREE-PAIRING.md) of a smallest counterexample: delete vertices of degree one or two, but keep all edges between their supports. No two-vertex support crosses a bridge of the core. Its chord was not a bridge after deleting its own degree-two vertex, by the [triangle constraint](DEGREE-TWO-CONTACTS.md#eliminating-oddodd-by-a-published-path-cycle-lemma). Any alternate path there can be shortened to a walk in the core by replacing excursions through other degree-two vertices by their own support chords, and it still avoids the original chord because the supports are disjoint. Thus the chord lies on a cycle of the core.

Consequently every core bridge remains a bridge in the original graph: all low-degree vertices can be put on the side containing their entire support, with no new crossing edges. More generally a 2-edge cut of the core lifts to a cut with # Two-edge cuts and terminal parity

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

In a minimum-order, minimum-edge counterexample, a two-edge cut with distinct ports on each side and **both** side orders odd is excluded if either closure can stay within its inductive bound while splitting its new ear. It is also excluded if either closure enjoys one unit of slack below its ordinary ceiling. In fact the sum of the two closure ceilings is $`\lceil |V(G)|/2\rceil+1`$ for odd sides, regardless of whether either closure adds a vertex. Both closure graphs are smaller because each odd side has at least three vertices. When a side is even and has nonadjacent ports, closure does not consume any parity slack there. In particular no distinct-port two-edge cut in a minimum counterexample can have **all even-order sides with nonadjacent ports** and at least one even-order side; the sum of the two ceilings is then already the desired bound. In the coincident-port case with the distinct pair nonadjacent, the same conclusion holds if the side orders are not both odd and the individual augmented graphs are smaller in order or, at equal order, smaller in size. The displayed bound and the ceilings give this directly.

## A terminal lock on two tight odd sides

Assume instead both sides have odd order, have distinct ports, and are **tight**: each has path number equal to its ordinary Gallai ceiling. In a minimum-order, minimum-edge counterexample, at least one side's two ports have even degree **within that side**. The following argument does not assume that the internal chords are absent.

Let $`k=|V(G)|/2`$, so $`p(A)+p(B)=k+1`$. Delete either cut edge. The remaining graph, still connected, has fewer edges than $`G`$ and has path number at most $`k`$. The [exact bridge formula](BRANCH-REPLACEMENT.md#exact-bridge-criterion) implies that the one-leaf augmentation at **both** endpoints of the remaining edge must have zero extra cost; costs are nonnegative and $`p(A)+p(B)-1=k`$. A zero leaf cost means an optimal partition of the corresponding side can expose that endpoint. Thus every port is individually exposable in some optimal partition of its side.

No side can expose its two ports on distinct paths of a single optimum. If it could, take an optimum of the other side exposing either port, and join the matching exposed paths across that cut edge. Extend the second path on the first side by the other cut edge; it adds just the endpoint on the other side, so it stays simple. This uses at most $`p(A)+p(B)-1=k`$ paths. In particular mixed terminal parity is impossible: expose the even-degree port, which contributes at least two endpoint paths, and then the odd-degree port is automatically exposed and can be matched to a different path.

If both sides have both ports odd, in every optimum on each side the ports are the two ends of a single path, with exactly one endpoint occurrence at each. Join those two port-to-port paths by the cut edges into a cycle $`C`$. Some other path $`Q`$ of an optimum meets one of the port-to-port paths. Indeed if no other path meets that path, connectedness makes it the entire side, which would have path number one; an odd side with distinct ports has order at least three and its presumed tight count is at least two. A vertex on the opposite side of $`C`$ has degree two in $`C\cup Q`$. The path-cycle absorption result [Arumugam–Hamid–Abraham, Lemma 18](https://doi.org/10.1155/2013/721051) partitions $`C\cup Q`$ into two paths. This replaces three original paths by two and covers the two cut edges, yielding the contradiction. Thus at least one side has even/even ports, and on such a side simultaneous optimal endpoint exposure is impossible.
2+t`$ edges, where # Two-edge cuts and terminal parity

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

In a minimum-order, minimum-edge counterexample, a two-edge cut with distinct ports on each side and **both** side orders odd is excluded if either closure can stay within its inductive bound while splitting its new ear. It is also excluded if either closure enjoys one unit of slack below its ordinary ceiling. In fact the sum of the two closure ceilings is $`\lceil |V(G)|/2\rceil+1`$ for odd sides, regardless of whether either closure adds a vertex. Both closure graphs are smaller because each odd side has at least three vertices. When a side is even and has nonadjacent ports, closure does not consume any parity slack there. In particular no distinct-port two-edge cut in a minimum counterexample can have **all even-order sides with nonadjacent ports** and at least one even-order side; the sum of the two ceilings is then already the desired bound. In the coincident-port case with the distinct pair nonadjacent, the same conclusion holds if the side orders are not both odd and the individual augmented graphs are smaller in order or, at equal order, smaller in size. The displayed bound and the ceilings give this directly.

## A terminal lock on two tight odd sides

Assume instead both sides have odd order, have distinct ports, and are **tight**: each has path number equal to its ordinary Gallai ceiling. In a minimum-order, minimum-edge counterexample, at least one side's two ports have even degree **within that side**. The following argument does not assume that the internal chords are absent.

Let $`k=|V(G)|/2`$, so $`p(A)+p(B)=k+1`$. Delete either cut edge. The remaining graph, still connected, has fewer edges than $`G`$ and has path number at most $`k`$. The [exact bridge formula](BRANCH-REPLACEMENT.md#exact-bridge-criterion) implies that the one-leaf augmentation at **both** endpoints of the remaining edge must have zero extra cost; costs are nonnegative and $`p(A)+p(B)-1=k`$. A zero leaf cost means an optimal partition of the corresponding side can expose that endpoint. Thus every port is individually exposable in some optimal partition of its side.

No side can expose its two ports on distinct paths of a single optimum. If it could, take an optimum of the other side exposing either port, and join the matching exposed paths across that cut edge. Extend the second path on the first side by the other cut edge; it adds just the endpoint on the other side, so it stays simple. This uses at most $`p(A)+p(B)-1=k`$ paths. In particular mixed terminal parity is impossible: expose the even-degree port, which contributes at least two endpoint paths, and then the odd-degree port is automatically exposed and can be matched to a different path.

If both sides have both ports odd, in every optimum on each side the ports are the two ends of a single path, with exactly one endpoint occurrence at each. Join those two port-to-port paths by the cut edges into a cycle $`C`$. Some other path $`Q`$ of an optimum meets one of the port-to-port paths. Indeed if no other path meets that path, connectedness makes it the entire side, which would have path number one; an odd side with distinct ports has order at least three and its presumed tight count is at least two. A vertex on the opposite side of $`C`$ has degree two in $`C\cup Q`$. The path-cycle absorption result [Arumugam–Hamid–Abraham, Lemma 18](https://doi.org/10.1155/2013/721051) partitions $`C\cup Q`$ into two paths. This replaces three original paths by two and covers the two cut edges, yielding the contradiction. Thus at least one side has even/even ports, and on such a side simultaneous optimal endpoint exposure is impossible.
t`$ counts the support chords among its two edges. Put a low-degree vertex from each split support on either side; it contributes exactly one extra crossing edge, and all intact supports contribute zero. In particular the ordinary two-edge reductions apply directly to any core cut that contains no support chord. In the other cases the marked cut has size three or four, which is not covered by this proof.

Low-degree vertices and two-edge cuts have also been used in [Anto–Basavaraju](https://arxiv.org/abs/2211.07159) and [Botler et al.](https://arxiv.org/abs/1706.04334) for particular host classes. Here the closure and tight-side statements hold without a degeneracy or minor assumption; they do not eliminate an arbitrary cut of the low-degree-deleted core.

[Exact-cover fixture checker](verify_two_edge_closures.py).
