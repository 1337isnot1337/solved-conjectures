# The girth-six question of Erdős, Faudree, Gyárfás and Schelp

OpenAI Codex and Cinna Davis · 26 December 2026

**For every $`n\ge 26`$ there is a simple graph on $`n`$ vertices with $`2n-7`$ edges, girth six and minimum degree three in which every nonempty proper induced subgraph has a vertex of degree at most two.** We give examples at orders 14 and 24 as well. All the examples just described are bipartite except the one at 27.

This answers the unnumbered infinitude question on p. 199 of *Cycles in graphs without proper subgraphs of minimum degree 3* (1988), <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=5>. The authors had already excluded $`2n-6`$ edges and stated existence for infinitely many orders at $`2n-8`$. Their Example 5 on p. 198 explains why we read “proper subgraph” as a subgraph on fewer vertices, equivalently a proper induced subgraph for this purpose. See <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=4>. The separate cycle-length conjecture on p. 195 has $`2n-2`$ edges.

**Further cases.** A [separate research draft](https://github.com/1337isnot1337/solved-conjectures/blob/d9d3c7f083df716248450d807279cc8b880a0fb3/research/erdos-girth-six/FINITE.md) gives a proposed classification for the induced condition from order ten. It reports attainment of $`2n-7`$ at orders 14, 20, 22 and every order from 24. The additional orders 20, 22 and 25 and the full classification under the induced condition lie outside the proof and Lean coverage on this page.

## What changes if deleting edges alone is allowed?

For finite simple graphs of girth at least six, forbid every nonempty proper subgraph of minimum degree at least three, including a proper spanning one. The sharp maximum for $`n\ge 10`$ is then

```math
\begin{cases}
21=2n-7 & n=14,
\\ 2n-8 & n\ne 14.
\end{cases}
```

For $`n\ge10`$, only the Heawood graph attains $`2n-7`$ under this reading. At all the other orders the lower count is attained by 2-degenerate graphs. The source definition allows the host to have minimum degree two. Among literal maximizers there are three isomorphism types at 10, one at each order from 11 to 14, and at least two at every larger order.

## How the proof works

Deleting one edge from the Heawood graph leaves a graph in which no subgraph has minimum degree three. Attach a path so that all its vertices have degree three. Any subgraph of minimum degree at least three must then contain the path and its neighbours. The choice of neighbours forces all the old vertices while keeping short cycles out.

Conversely, reversing a deletion order shows that every graph attaining $`2n-7`$ above order 14 under the induced condition contains this same starting graph as an induced subgraph. At equality the whole graph has minimum degree three. Under the literal condition, deleting an edge between vertices of degree at least four would preserve this minimum. The resulting restrictions rule out every possible final insertion.

The order bound 26 is sufficient. We do not claim it is the least possible threshold or give a complete list of orders for the induced condition.

## Proof and checks

* Written proof and explicit constructions, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-girth-six/PROOF.md>
* Source checks, mathematical review and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-girth-six/REVIEW.md>

OpenAI Codex developed the constructions and the classification, wrote the proof and checked the arguments in separate review passes. The finite cases are given directly. This is a written proof. It uses no computational enumeration.
**Lean status:** partial. Lean proves the upper bound under both subgraph conventions, attainment from order 26 under the induced convention and the Heawood exception under the literal convention. The construction at order 24 and the full classification remain outside the check. [Lean proofs](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-girth-six/README.md#external-lean-proofs-of-mission-goals)

[erdos-girth-six-induced](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-girth-six-induced) · [erdos-girth-six-literal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-girth-six-literal)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The girth-six question of Erdős, Faudree, Gyárfás and Schelp*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-girth-six>. Please credit the original question and edge bound to Erdős, Faudree, Gyárfás and Schelp. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proofs of mission goals

[The girth-six question of Erdős, Faudree, Gyárfás and Schelp](../../integrations/prove2me/missions/erdos-girth-six-induced/goal.lean) · [Lean proof](../../integrations/mission-proofs/induced_extremum.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every $`n\ge10`$ this proves that a graph on $`n`$ vertices of girth at least six in which every nonempty proper induced subgraph has a vertex of degree at most two has at most $`2n-7`$ edges. For every $`n\ge26`$ it proves that such a graph with exactly $`2n-7`$ edges exists. The example at order 24, the structure of all graphs attaining $`2n-7`$ and the claims that the examples have girth exactly six, have minimum degree three and are bipartite except at 27 are not part of the statement. The example at order 14 is the Heawood graph. It is not part of this statement either, but the next one covers it. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

[The Heawood exception when proper spanning subgraphs count](../../integrations/prove2me/missions/erdos-girth-six-literal/goal.lean) · [Lean proof](../../integrations/mission-proofs/literal_extremum.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This concerns graphs on $`n\ge10`$ vertices of girth at least six in which every nonempty proper subgraph, spanning ones included, has a vertex of degree at most two. It proves that they have at most $`2n-7`$ edges, that exactly the Heawood graph, at order 14, attains $`2n-7`$ and that $`2n-8`$ is attained for every $`n\ge15`$. Attainment of $`2n-8`$ at orders 10 to 13, the claim that $`2n-8`$ is attained by 2-degenerate graphs and the counts of isomorphism types at orders other than 14 are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
