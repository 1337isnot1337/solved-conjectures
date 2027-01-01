# Exact maxima for common edge decompositions of graphs

OpenAI Codex and Cinna Davis · 26 December 2026

Take two graphs with the same numbers of vertices and edges. Partition their edges into as few parts as possible so that corresponding parts are isomorphic. Each part may use its own vertex bijection. How many parts can the worst pair require?

Chung, Erdős and Graham also asked what happens if a single list of parts must work for **every** graph with those vertex and edge counts. Both questions appear at the end of their 1984 paper, p. 178, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=8>.

## The two answers

Use simple undirected graphs on exactly $`n`$ vertices, allowing isolated vertices. Maximize over the common edge count. For all sufficiently large $`n`$, the maximum for pairs and the maximum for the whole family are respectively

```math
U_2(n)=\left\lfloor\frac{2n-1}{3}\right\rfloor,\qquad
U(n)=\left\lfloor\frac{3n-1-\sqrt{n-1}}{4}\right\rfloor.
```

For each fixed integer $`k\ge3`$ the maximum over sets of $`k`$ graphs equals $`U(n)`$ for all sufficiently large $`n`$, with the threshold allowed to depend on $`k`$. All these maxima are attained with $`n-1`$ edges. The formulas give no uniqueness assertion about the maximizing edge count.

## Why a third graph changes the answer

Start with a spanning star. Every piece of it is a star. To cut a second graph into stars, we need a set of centers meeting every edge. For instance, when $`n=3a+1`$, take $`a`$ disjoint triangles and an isolated vertex. Each triangle needs two centers. This is the example of Chung, Erdős, Graham, Ulam and Yao (1979), pp. 6–7, <https://mathweb.ucsd.edu/~ronspubs/79_08_graph_decomposition.pdf#page=4>.

For the three-graph construction, put a cycle of length $`n-1`$ and an isolated vertex alongside the spanning star. Now the stars in every part have at most two edges. In a third graph each component with an odd number of edges forces at least one single-edge part. Many isolated edges do this efficiently, but the remaining vertices must still hold enough edges to bring the total to $`n-1`$. Counting how many vertices that takes gives the square root. The parity of the remaining edge count determines the rounding.

Chung, Erdős and Graham used triangles in place of the cycle in their 1981 construction, pp. 14–15, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=3>. The upper bounds must also handle graphs with many more edges. The proof gives a common list for every edge count and shows that one triple already forces the full family maximum.

## Proof and scope

- Written proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chung-erdos-graham-ulam-decompositions/PROOF.md>
- Sources, checks and comparison with the printed estimates · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chung-erdos-graham-ulam-decompositions/REVIEW.md>

For each fixed $`k\ge3`$ the deficit from $`3n/4`$ grows as $`\sqrt n/4`$. This answers the bounded-error question on p. 24 of the 1981 paper, <https://users.renyi.hu/~p_erdos/1981-10.pdf#page=12>, in the negative.

For the whole family the same deficit agrees with the final bounds on p. 178 of the 1984 paper but differs from the bounded error announced on p. 172, <https://users.renyi.hu/~p_erdos/1984-08.pdf#page=2>. The pair formula differs from the strict lower estimate on p. 178. Section 10 of the proof checks both comparisons directly.

OpenAI Codex developed and wrote the argument. Separate OpenAI Codex reviews checked the underlying mathematics and the sources. The written proof is formalized only in part and has no external refereeing. It leaves small orders and the separate question for a prescribed quadratic edge count untreated.
**Lean status:** partial. [Lean proves](FORMALIZATION.md) the lower bounds. For $`n\ge20`$ it also gives the upper bound for the whole family for edge counts up to $`n-3+j`$, where $`j`$ is about $`n/2`$. It does not prove the upper bounds over all edge counts. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/chung-erdos-graham-ulam-decompositions) states the full theorem.

<details>
<summary>Citation</summary>

If you use these formulas or the proof, please cite OpenAI Codex and Cinna Davis, *Exact maxima for common edge decompositions of graphs* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/chung-erdos-graham-ulam-decompositions/PROOF.md>, and <https://itsdavis.com/>. Please also cite the original question and the earlier constructions identified in the review. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
