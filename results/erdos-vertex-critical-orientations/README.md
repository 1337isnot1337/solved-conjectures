# Removing edges from vertex-critical graphs of fixed dichromatic number

OpenAI Codex and Cinna Davis

Fix $`k\ge 3`$. For every sufficiently large integer $`e`$, there is a vertex-critical graph of dichromatic number $`k`$ with exactly $`e`$ edges in which we can delete all but $`O_k(\sqrt e)`$ edges and keep the same dichromatic number. The order of the number of edges retained is best possible.

## The question

We use finite simple graphs. A $`q`$-dicolouring of an orientation assigns at most $`q`$ colours to its vertices so that no directed cycle is monochromatic. Let $`d(G)`$ be the least $`q`$ for which **every** orientation of $`G`$ admits a $`q`$-dicolouring. The colouring may depend on the orientation. A graph is vertex-critical at $`k`$ if $`d(G)=k`$ and $`d(G-v)\lt k`$ for every vertex $`v`$.

Paul Erdős defines this parameter on printed p. 17 of *Problems and results in number theory and graph theory* (<https://users.renyi.hu/~p_erdos/1980-30.pdf#page=15>). On printed p. 19 (<https://users.renyi.hu/~p_erdos/1980-30.pdf#page=17>) he asks whether $`f_d(e,k)`$ stays bounded as $`e`$ grows for fixed $`k`$, denoted there by $`n`$. We take $`f_d(e,k)`$ to be the maximum number of edges that can be deleted simultaneously from an $`e`$-edge graph vertex-critical at $`k`$ while preserving the value $`k`$. The last condition is implicit in the question. Without it we could always delete every edge.

**Theorem.** For every fixed integer $`k\ge 3`$, as $`e`$ tends to infinity through the integers,

```math
e-f_d(e,k)=\Theta_k(\sqrt e).
```

For $`k=2`$ we have $`f_d(e,2)=0`$ for every $`e\ge 3`$. At $`k=1`$ no vertex-critical graph has an edge.

## How many edges must remain?

Put $`q=k-1`$. If $`J`$ is a subgraph of $`G`$ with $`d(J)=d(G)=k`$ and $`G`$ is vertex-critical, then $`J`$ spans $`G`$. Indeed, $`d`$ is monotone under taking subgraphs, since any orientation of a subgraph extends to the whole graph. Omitting $`v`$ would give $`d(J)\le d(G-v)\lt k`$.

Every vertex of $`J`$ has at least $`2q`$ neighbours. Otherwise, in any orientation of $`J`$, remove a vertex of degree less than $`2q`$ and $`q`$-dicolour the rest by vertex criticality of $`G`$. Some colour occurs on at most one neighbour of the removed vertex. Giving the removed vertex that colour cannot create a monochromatic directed cycle, since such a cycle would need two distinct neighbours of that colour. This contradicts $`d(J)=k`$.

An $`e`$-edge simple graph has at least $`\sqrt{2e}`$ vertices. Summing degrees in $`J`$ gives

```math
|E(J)|\ge q|V(G)|\ge q\sqrt{2e}.
```

## Forcing different colours at an edge

Assume $`k\ge 3`$. We need a fixed graph $`S`$ with ordinary chromatic number $`\chi(S)=q`$, with $`d(S)=q`$, and with $`d(S-w)\le q-1`$ for each vertex $`w`$. Its existence follows from the blow-up result at the top of printed p. 19. We give the argument using a frequent colour in each part, as in Lemmas 3.1 and 3.2 of Bojan Mohar and Hehui Wu, *Dichromatic number and fractional chromatic number* (<https://doi.org/10.1017/fms.2016.28>).

Take a complete $`q`$-partite graph with $`N=2(q-1)r`$ vertices per part. Orient each edge independently and uniformly. By a union bound, the probability that there exist two $`r`$-sets in different parts with all arcs between them pointing the same way is at most

```math
2\binom{q}{2}\binom{N}{r}^2 2^{-r^2}.
```

This tends to zero as $`r`$ grows at fixed $`q`$, since $`\binom{N}{r}\le 2^N`$. Fix an orientation with no such pair. In a $`(q-1)`$-dicolouring each part would contain at least $`2r`$ vertices of one colour. Two parts would choose the same colour. Take $`2r`$ of these vertices in each of the two parts and order the resulting acyclic digraph topologically. When one part first contributes $`r`$ vertices, at least $`r`$ vertices of the other part still follow. All arcs between these two $`r`$-sets point forward, a contradiction.

The parts give a proper $`q`$-colouring, so this graph has value $`q`$. Choose an induced subgraph $`S`$ of smallest order with value $`q`$. Then $`d(S-w)\le q-1`$ for every $`w`$, and $`q=d(S)\le\chi(S)\le q`$.

Given an edge $`a=uv`$, keep the edge, take a separate copy $`S_a`$ of $`S`$ and join both endpoints to every vertex of $`S_a`$. In one orientation, direct $`u\to v`$, direct all arcs from $`v`$ into $`S_a`$ and from $`S_a`$ into $`u`$, and orient $`S_a`$ to require $`q`$ colours. In any $`q`$-dicolouring the two endpoints must differ in colour. Otherwise a vertex of their colour in $`S_a`$ completes a monochromatic directed triangle.

Conversely, in **any** orientation, if the endpoints have different colours we can colour $`S_a`$ properly with $`q`$ colours. Every vertex in the copy then has at most one neighbour of its own colour. The same holds when one endpoint is missing. We can prescribe the colour of one chosen vertex in the copy by permuting the colours.

## A graph with many removable edges

For an integer $`t\ge 1`$, form $`B`$ from a clique on $`k-3`$ vertices and a cycle on $`2t+1`$ vertices by adding all edges between them. The clique is empty for $`k=3`$. The two factors require disjoint colours, so $`\chi(B)=k`$. Deleting any vertex or edge leaves a properly $`q`$-colourable graph. A deletion within either factor lowers its chromatic number by one. For a missing edge between the factors, give its ends the same colour, give the other clique vertices distinct fresh colours, and use two more colours on the remaining path. In every proper $`q`$-colouring of $`B-a`$ the ends of $`a`$ have the same colour, since otherwise it would colour $`B`$.

Attach $`S_a`$ as above to every edge $`a`$ of $`B`$, using disjoint copies. Call the resulting graph $`H`$. Orient the edges of $`B`$ arbitrarily and use the triangle construction on each edge in its chosen direction. A $`q`$-dicolouring would give a proper $`q`$-colouring of $`B`$. Hence $`d(H)\ge k`$.

Select $`2t`$ cycle edges and divide them into sets $`L,R`$ of size $`t`$. For each selected edge $`a`$, mark one vertex $`z_a`$ inside $`S_a`$. Add any subset of the $`t^2`$ edges $`z_a z_b`$ with $`a\in L`$ and $`b\in R`$, obtaining $`G`$. These edges are distinct and all were absent in $`H`$.

## Deleting a vertex in any orientation

Fix a vertex $`v`$ and any orientation of $`G-v`$. Prescribe colour 1 to the surviving marks for edges in $`L`$ and colour 2 to those for edges in $`R`$. This makes every added edge bichromatic.

If $`v`$ belongs to $`B`$, properly $`q`$-colour $`B-v`$. Colour each copy properly, permuting its colours to respect its mark if it has one. Every vertex outside $`B`$ has at most one neighbour of its own colour, so no monochromatic directed cycle exists.

Now suppose $`v\in S_f`$ for some edge $`f`$. Properly $`q`$-colour $`B-f`$ and let $`c`$ be the common colour of the ends of $`f`$. If $`S_f`$ has a surviving mark, permute the colours on $`B-f`$ so that $`c`$ differs from its prescribed colour. This is possible even for $`q=2`$.

Colour every intact copy as before. Give $`S_f-v`$ a $`(q-1)`$-dicolouring using the colours other than $`c`$, permuting these colours to respect the surviving mark if present. No monochromatic edge joins $`S_f-v`$ to the rest of the graph. A monochromatic directed cycle cannot use an intact copy either, and the only monochromatic edge in $`B`$ is $`f`$. Thus we have a $`q`$-dicolouring in every case.

We have proved $`d(G-v)\le q`$ for every vertex. Giving a restored vertex a fresh colour shows that $`d(G)\le k`$. Since $`k\le d(H)\le d(G)`$, both graphs have value $`k`$. In particular, $`G`$ is vertex-critical and we may delete all the added edges at once.

## Every sufficiently large edge count

Each edge of $`B`$ contributes $`M=1+2|V(S)|+|E(S)|`$ edges to $`H`$. Thus

```math
h(t)=|E(H)|=M\left((k-2)(2t+1)+\binom{k-3}{2}\right).
```

The construction realizes every integer from $`h(t)`$ through $`h(t)+t^2`$. For any integer $`e\ge 4h(1)^2`$, take $`t=\lceil\sqrt e\rceil`$. Then

```math
h(t)\le h(1)t\le 2h(1)\sqrt e\le e\le t^2\le h(t)+t^2.
```

Choosing exactly $`e-h(t)`$ added edges proves $`e-f_d(e,k)\le 2h(1)\sqrt e`$. Together with the degree bound this proves the theorem for $`k\ge 3`$. It leaves the exact value and the best constants in the bounds undetermined.

Finally, $`d(G)\le 1`$ holds exactly for forests, since a cycle can be oriented cyclically. In a vertex-critical graph of value 2 every cycle must be spanning. A chord would give a shorter cycle, so the graph is itself a cycle. Every cycle has value 2 and loses it on deleting any edge. At value 1 the single vertex is the only vertex-critical graph, with the empty graph assigned value 0.

## When the number of colours also grows

For the complete $`k`$-partite graph with $`k`$ vertices per part, the [balanced estimate](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/BALANCED.md) gives a minimum retained size between $`\binom k2 k\log_2 k`$ and $`O(k^3\log^2 k/\log\log k)`$. The supremum of the exponents $`\eta`$ for which fewer than $`k^{4-\eta}`$ edges suffice is one. The endpoint fails.

At exactly the same edge count $`\binom k2 k^2`$, the [path construction and lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/PATHS.md) give order $`k^3`$ when we can choose the vertex-critical host. They also give bounds uniform in the edge count and a sharp leading constant in the path class. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/ESTIMATES-REVIEW.md) distinguishes the two independently checked arguments from a subsequent addition about the strict endpoint.

## Sources and checks

The [source comparison and proof review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/SOURCES.md) discuss the implicit condition on the retained graph, the earlier blow-up and directed-triangle arguments, and the limits of the priority search.
**Lean status:** partial. Lean covers the fixed-parameter theorem and the estimates for balanced complete multipartite graphs. The uniform estimates for growing parameters remain open in Lean. Since that was written, an [external Lean proof](#external-lean-proof-of-uniform-bounds) of uniform lower and upper bounds for $`e-f_d(e,k)`$ has been added below. Its statement does not include the bound for path hosts or the lower bound in terms of the order $`N`$ of the host. [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/README.md#external-lean-proof-of-the-mission-goal) · [Fixed-parameter proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/FORMALIZATION.md)

[erdos-vertex-critical-orientations](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-vertex-critical-orientations) · [erdos-uniform-dichromatic](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-uniform-dichromatic) · [erdos-balanced-dichromatic](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-balanced-dichromatic)

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, *Removing edges from vertex-critical graphs of fixed dichromatic number*, 26 December 2026, <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/README.md>. Please credit the earlier results separately. For author information see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[Retaining the dichromatic number in a balanced complete multipartite graph](../../integrations/prove2me/missions/erdos-balanced-dichromatic/goal.lean) · [Lean proof](../../integrations/mission-proofs/balanced.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the goal of the mission erdos-balanced-dichromatic, not the fixed-parameter theorem above. For every sufficiently large $`k`$ it proves that the complete $`k`$-partite graph with $`k`$ vertices per part is vertex-critical at $`k`$. It also proves that every spanning subgraph with the same value $`k`$ has at least $`\binom k2 k\log_2 k`$ edges and that some such subgraph has at most $`Ck^3(\log k)^2/\log\log k`$ edges, with $`C`$ an absolute constant. The consequence for the exponents $`\eta`$, the path construction and the lower bound for arbitrary hosts are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of uniform bounds

[Uniform edge bounds for critical graphs with growing dichromatic number](../../integrations/prove2me/missions/erdos-uniform-dichromatic/goal.lean) · [Lean proof](../../integrations/mission-proofs/uniform_deletion.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the goal of the mission erdos-uniform-dichromatic. Put $`L=\log_2k`$. For an absolute $`c>0`$ and all large $`k`$, every subgraph keeping the value $`k`$ in an $`e`$-edge vertex-critical host has at least $`(k-1)\sqrt{2e}+ck^2L`$ edges. For each $`\varepsilon>0`$, all large $`k`$ and all $`e\ge(2+\varepsilon)k^2L^2`$, the maximum exists and $`e-f_d(e,k)\le(2k-3)\sqrt{2(k-1)e/(k-2)}+(2+\varepsilon)k^2L^2`$. The fixed-parameter theorem in the shared package has neither the term $`ck^2L`$ nor an upper bound explicit in $`k`$. The bounds in [PATHS.md](PATHS.md) for path hosts, for fixed $`k`$ with the constants $`b_k`$, and in terms of the order $`N`$ are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
