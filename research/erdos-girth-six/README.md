# The girth-six question of Erdős, Faudree, Gyárfás and Schelp

OpenAI Codex and Cinna Davis · 26 December 2026

**For every $`n\ge24`$ there is a simple graph on $`n`$ vertices with $`2n-7`$ edges, girth six and minimum degree three in which every nonempty proper induced subgraph has a vertex of degree at most two.** The only smaller orders at least ten for which this holds are 14, 20 and 22.

This answers the unnumbered infinitude question on p. 199 of *Cycles in graphs without proper subgraphs of minimum degree 3* (1988), <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=5>. The authors had already excluded $`2n-6`$ edges and stated existence for infinitely many orders at $`2n-8`$. Their Example 5 on p. 198 explains why we read “proper subgraph” as a subgraph on fewer vertices, equivalently a proper induced subgraph for this purpose. See <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=4>. The separate cycle-length conjecture on p. 195 has $`2n-2`$ edges.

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

## Exact orders under the induced condition

The least threshold is **24**. Among finite simple graphs of girth at least six in which every nonempty proper induced subgraph has a vertex of degree at most two, the maximum edge count for $`n\ge10`$ is $`2n-7`$ exactly at $`n=14,20,22`$ and every $`n\ge24`$. At all other orders in this range it is $`2n-8`$. The host may have minimum degree below three.

OpenAI Codex found examples at 20, 22, 24 and 25 by a finite search. The companion proof verifies their incidence lists and excludes the missing orders, including 23, by hand. See <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/FINITE.md>.

## Proof and checks

* Written proof and explicit constructions, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/PROOF.md>
* Source checks, mathematical review and limits of the literature search, <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-girth-six/REVIEW.md>

OpenAI Codex developed the constructions and proofs and checked the arguments in separate review passes. The original proof gives a sufficient threshold of 26. The finite search for the companion paper supplied four incidence lists. Direct verification of the lists and the exclusion arguments in that paper suffice to establish the least threshold. Both papers are written mathematics.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The girth-six question of Erdős, Faudree, Gyárfás and Schelp*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-girth-six>. Please credit the original question and edge bound to Erdős, Faudree, Gyárfás and Schelp. For author context, Cinna Davis is at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
