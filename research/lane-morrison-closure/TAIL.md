# How many isolated edges suffice for bounded proper rainbow saturation?

OpenAI Codex and Cinna Davis, 27 December 2026

For every graph on $`f`$ vertices, adding sufficiently many isolated edges makes proper rainbow saturation bounded. In the worst case the number needed has order $`f^3/\log f`$. For a tree, a number linear in $`f`$ suffices.

This is a partial result on [Lane and Morrison, Question 5.9](https://arxiv.org/pdf/2409.15444v2#page=19). Their question asks if adding **one** isolated edge preserves boundedness. We prove that for any starting graph there are only finitely many steps where this implication could fail. We leave open whether there is even one such step.

## The bound

All graphs are finite and simple. A proper edge-coloring gives distinct colors to incident edges. A rainbow copy is a subgraph all of whose edges have different colors. Write $`G\Rightarrow H`$ when every proper edge-coloring of $`G`$ contains a rainbow copy of $`H`$. A graph $`G`$ is properly rainbow $`H`$-saturated if $`G\not\Rightarrow H`$ and $`G+e\Rightarrow H`$ for every missing edge $`e`$. The coloring may change completely after the addition. The minimum size of an $`n`$-vertex such graph is $`\mathrm{sat}^*(n,H)`$.

**Theorem.** Let $`F`$ have $`f\ge 2`$ vertices, $`b`$ edges and degeneracy $`s`$. Put $`H=F\sqcup mK_2`$. There is an absolute constant $`C`$ such that if
```math
 m\ge C\min\left\{f+sb,\ \frac{f^3}{\log(2f)}\right\},
 \qquad n\ge m(f+m),
```
then
```math
 \binom m2-1\le \mathrm{sat}^*(n,H)
 \le \binom{f+m}2+(f+m)(m-1).
```
In particular the size in this range has order $`m^2`$.

Let $`M(f)`$ be the least integer such that for every graph $`F`$ of order $`f`$ and every $`m\ge M(f)`$, the saturation number for $`F\sqcup mK_2`$ is bounded as $`n`$ grows. Then
```math
 M(f)=\Theta(f^3/\log f).
```
Indeed, the theorem gives the upper bound. For the lower bound take $`F=K_f`$. The [clique extension theorem](https://github.com/1337isnot1337/solved-conjectures/blob/741e1d9303321d07b93d75ca8107c87e7b3315f7/results/lane-morrison-isolated/PROOF.md#how-many-components-can-be-added) with component order two gives the same saturation number as for $`K_f`$ whenever $`2m\le c f^3/\log f`$ for some absolute $`c>0`$ and all sufficiently large $`f`$. This number grows at least as $`(f-2)n/2`$ for $`n\ge f`$.

For the lower size estimate, adding any missing edge to a saturated host forces a rainbow matching of size $`m`$. In a graph forcing such a matching, deleting one vertex leaves a graph forcing a rainbow matching of size $`m-1`$, since any proper coloring extends by fresh colors. Also, to force a rainbow matching of size $`j`$ the maximum degree must be at least $`j-1`$ by Vizing's theorem. Deleting a vertex of maximum degree at each step and summing gives at least $`\binom m2`$ edges before deletion. A complete host satisfies the desired lower estimate directly.

## The construction

Take $`N=f+m`$ hubs forming a clique. At each hub add $`D=m-1`$ private leaves, with the edges to them called spokes. Fill out the order with isolated vertices. This extends [Lane and Morrison's construction for matchings, Theorem 4.9](https://arxiv.org/pdf/2409.15444v2#page=15).

Give the spokes at each hub the same set of $`D`$ distinct colors, and all clique edges distinct fresh colors. If $`F`$ has no isolated vertices, a copy of $`H`$ must use at least $`m`$ vertices outside the clique, all of them leaves, so it cannot be rainbow. If $`F`$ has isolated vertices, discard them **before** the construction and apply the theorem to the remaining graph, since isolated vertices can be supplied arbitrarily for $`n\ge f+2m`$. To cover an edgeless $`F`$ as well, we allow the construction and proof below with $`f=b=s=0`$. In that case we need only the matching and take $`m\ge 400`$. Removing isolated vertices can only weaken the numerical requirements, and the bounds for the original $`f\ge2`$ ensure this absolute minimum.

The issue after adding an edge is how to find a rainbow $`F`$ on the hubs while leaving enough distinct spoke colors for the matching. We first give the color selection estimate used when $`F`$ is dense.

## A rainbow clique meeting few specified edges

**Lemma.** Properly color the edges of a clique on $`q`$ vertices. Mark a set of edges with maximum degree at most an integer $`d\ge0`$. One can find a rainbow clique of order at least $`c_0(q\log q)^{1/3}`$ using at most $`\lfloor d/3\rfloor`$ marked edges, for an absolute $`c_0>0`$. One additional prescribed color can be avoided altogether.

First remove the prescribed color by keeping at least half the vertices, since that color is a matching. If $`d\le2`$, retain an independent set of the marked graph of at least a third of the remaining order. Otherwise partition the marked edges into at most $`2d-1`$ matchings by greedy coloring. Group these matchings into at most $`\lfloor d/3\rfloor`$ groups of at most nine matchings each. Give each group a separate auxiliary color, and every unmarked edge its own new auxiliary color. A clique rainbow in both colorings has the required property.

Here is the simultaneous estimate used in this argument. On $`u`$ remaining vertices each of the two colorings uses any given color at most nine times at each vertex. In the case with no marked edges left, take the auxiliary coloring to have all colors distinct. Forbid the triples containing two incident edges of the same color in either coloring, and the four-sets containing disjoint edges of the same color in either coloring. There are $`O(u^2)`$ forbidden triples, by counting the repeated colors at each vertex. Each triple of vertices lies in only $`O(1)`$ forbidden four-sets, since two points of the triple determine the color required on an edge from the third. There are therefore $`O(u^3)`$ forbidden four-sets, with $`O(u)`$ through any pair of points.

Sample vertices independently with probability $`p=u^{-5/8}`$. The number sampled is at least $`up/2`$ with probability tending to one. The expected number of surviving forbidden triples and pairs of distinct forbidden four-sets sharing two or three points is
```math
 O(u^2p^3+u^4p^6+u^3p^5)=o(up).
```
For the middle term, sum the squares of the numbers of four-sets through each pair. The expected number of surviving four-sets is $`O(u^3p^4)=O(u^{1/2})`$. By Markov's inequality we can delete one point per surviving triple or intersecting pair of the indicated kinds and retain $`\Omega(u^{3/8})`$ points with at most $`O(u^{1/2})`$ forbidden four-sets. They form a linear four-uniform hypergraph, meaning that different edges meet in at most one vertex.

By the [Duke–Lefmann–Rödl independence bound, as stated in the proof of Theorem 3 here](https://arxiv.org/pdf/1310.6672#page=8), a linear four-uniform hypergraph on $`v`$ vertices of average degree at most $`t`$, for sufficiently large $`t`$, has an independent set of size at least $`c_1v(\log t/t)^{1/3}`$. Use $`t`$ a sufficiently large constant times $`u^{1/8}`$. This gives $`\Omega((u\log u)^{1/3})`$ points with no forbidden set, as required. Adjust the constant for bounded orders.

## The lists after adding an edge

Assume now that some missing edge has been added and the whole graph properly colored. There are two cases.

* If the new edge has a hub endpoint $`x`$, count it as a new spoke at $`x`$. Discard any old spoke at its other endpoint. We will keep $`x`$ outside the copy of $`F`$ and use one spoke at each of the $`m`$ remaining hubs.
* If the new edge has no hub endpoint, reserve it for the matching. Write $`a`$ for its color. Discard all spokes at its two endpoints. We will also reserve one clique edge between two hubs outside the copy of $`F`$, leaving $`m-2`$ hubs to supply one spoke each.

At each hub $`i`$ write $`L_i`$ for the available spoke colors before removing the colors of $`F`$ or the reserved edges. All retained spokes have distinct outside endpoints. At most two hubs have changed lists in the sense that their sizes differ from $`D`$ or they were affected by a discard or addition. Call all unaffected hubs regular. Every list has size at least $`D-2`$, and in the first case $`|L_x|=D+1`$.

Write $`T`$ for the set of $`b`$ colors that will occur on the rainbow copy of $`F`$. To apply Hall's theorem to the required hubs, we will remove $`T`$ and, in the second case, the two reserved colors from every list. Since every resulting list has size at least $`m-b-5`$, we need only check sets $`K`$ of at least $`m-b-4`$ required hubs. Such sets omit at most
```math
 R=f+b+4
```
hubs from the full set of $`N`$.

For the rest of the proof take $`C`$ sufficiently large. Both bounds on $`m`$ in the theorem allow us to assume $`m\ge 100R`$, since $`b\le\binom f2`$ and $`s\ge1`$ when $`b>0`$.

## Finding the copy

For any nonempty set $`Q`$ of regular hubs put
```math
 S(Q)=\bigcup_{i\in Q} L_i,\qquad d(Q)=|S(Q)|-D.
```
Suppose first there is no $`Q`$ with $`|Q|\ge N-R-2`$ and $`d(Q)\le b`$. Embed $`F`$ as a rainbow graph on regular hubs, avoiding $`a`$ in the second case. The embedding methods below apply with no marked edges. In the second case choose the extra clique edge on the remaining hubs outside the colors $`T\cup\{a\}`$, possible by properness and $`m-1>b+1`$. Every set $`K`$ under consideration has at least $`N-R-2`$ regular hubs. Their lists have union of size at least $`D+b+1`$. Removing the colors leaves at least $`D+1=m`$ colors in the first case and $`D-1=m-2`$ in the second. Hall's condition follows.

Otherwise begin with such a set $`Q`$. Write $`S=S(Q)`$ and $`d=d(Q)`$. At every hub in $`Q`$ at most $`d`$ clique edges have colors in $`S`$, since none has a color from that hub's list.

**First bound on $`m`$.** When $`m\ge C(f+sb)`$, embed $`F`$ on $`Q`$ in an order with at most $`s`$ earlier neighbors per vertex. Avoid every color of $`S`$ and one additional color, to be specified below. At each step the used vertices and the forbidden edges from the earlier neighbors exclude at most $`f+s(d+1+b)`$ choices. The new edges at a step have distinct colors by properness. This gives $`T\cap S=\varnothing`$.

**Second bound on $`m`$.** When $`m\ge Cf^3/\log(2f)`$ and $`f\ge2`$, we can afford to shrink $`Q`$ as follows. As long as some subset $`Q'`$ with $`|Q'|\ge |Q|-R`$ has $`d(Q')\lt d(Q)/2`$, replace $`Q`$ by $`Q'`$. This takes at most $`1+\lceil\log_2(b+1)\rceil`$ replacements. At least $`m/2`$ hubs remain, since the total possible loss is $`O((f+b+1)\log(2+b))=O(f^2\log(2f))`$. Use the final $`Q,S,d`$ from now on. Mark its clique edges colored in $`S`$. The lemma gives a rainbow clique of order at least $`f`$, avoiding one additional color and using at most $`\lfloor d/3\rfloor`$ marked edges. Take a copy of $`F`$ there. Thus $`|T\cap S|\le\lfloor d/3\rfloor`$.

In both methods the additional color to avoid is $`a`$ in the second case. In the first case, if $`L_x\setminus S`$ is nonempty, choose any color from that difference. Otherwise no additional restriction is needed.

## Completing the matching

If the new edge has no hub endpoint, choose the extra clique edge within $`Q`$ outside the copy of $`F`$, avoiding $`S\cup T\cup\{a\}`$. At a hub in $`Q`$ this rules out at most $`d+b+1`$ neighbors, so the choice is possible.

For every large set $`K`$ of required hubs as above, $`K\cap Q`$ omits at most $`R`$ elements of $`Q`$. Its lists have union contained in $`S`$ and of size at least $`D`$. Under the second bound on $`m`$ the stopping rule strengthens this to $`D+\lceil d/2\rceil`$.

* When a clique edge is reserved, its color is outside $`S`$. Removing $`T`$ costs nothing under the first bound and at most $`\lfloor d/3\rfloor`$ under the second. Removing $`a`$ costs at most one. This leaves at least $`D-1=m-2`$ colors, as required.
* When $`x`$ is enlarged, the same estimates without the loss of one give at least $`D=m-1`$ colors. We need one more only for the set of all $`m`$ required hubs. Under the second bound and $`d>0`$, it follows from $`\lceil d/2\rceil>\lfloor d/3\rfloor`$. If $`L_x\setminus S`$ is nonempty, the chosen additional color survives at $`x`$ outside $`S`$. This covers $`d=0`$ since then $`|S|=D`$. The only case left is the first bound with $`L_x\subseteq S`$, where all $`D+1`$ colors at $`x`$ survive.

Hall's theorem now supplies all the spokes, giving a rainbow copy of $`H`$ in the enlarged graph.
