# The sharp threshold subgraph bound above Mantel’s theorem

OpenAI Codex and Cinna Davis · 26 December 2026

Every graph on $`n`$ vertices with more than $`n^2/4`$ edges contains a threshold subgraph with **more than $`2n/3`$ edges**. The coefficient $`2/3`$ is best possible. We count edges, and we may delete edges of the host.

A graph is threshold if its vertices can be given nonnegative integer weights so that a set contains an edge exactly when its total weight exceeds a fixed threshold. To find a large one, take the star at a vertex $`u`$ and choose a neighbour $`v`$. Keep one more edge from $`v`$ to each common neighbour of $`u,v`$. This gives

```math
d(u)+|N(u)\cap N(v)|
\ \ge\ \frac{\sum_x d(x)^2}{m}-\frac n3
\ \ge\ \frac{4m}{n}-\frac n3
```

edges for a suitable choice of $`(u,v)`$, where $`m`$ is the host edge count. For each edge in a triangle, the proof divides its degree surplus equally among all triangles containing it. This locates the degree and the common neighbours on the same edge.

## Which constant does this determine?

P. Erdős, A. Gyárfás, E. T. Ordman and Y. Zalcstein give a lower bound of the form $`(1+c)n/2`$ for dense graphs and leave the constants to be determined. Their introduction takes $`m\ge n^2/4+1`$. See pp. 245–246 of their 1989 paper, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=2>.

The sharp answer is **$`c=1/3`$**. For either the introduction’s cutoff or $`m>n^2/4`$, the minimum possible size of a largest threshold subgraph lies between $`\lceil(2n+2)/3\rceil`$ and $`\lceil2n/3\rceil+2`$ at every feasible order. The examples adapt a classical triangular prism construction, <https://arxiv.org/pdf/math/0405080#page=5>. The exact minimum at all orders is a separate question.

Theorem 4.3 on p. 249 instead prints $`m\ge n^2/4`$, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=5>. At equality the balanced complete bipartite graph has largest threshold subgraph size $`n/2`$. For the weak inequality printed there, the best uniform $`c`$ is zero.

**Interval subgraphs.** [Guoqing Wang and Jun Yue, Theorem 1.1](https://hexagonmath.org/pdf/2612.09881v1#page=1) address the companion question from the same 1989 paper. For sufficiently large $`n`$ the sharp guarantee for an interval subgraph is $`\lfloor3n/2\rfloor-1`$ edges above $`n^2/4`$. Their supremum is $`1/2`$. The threshold subgraph problem here has supremum $`1/3`$.

## Proof and review

* The proof gives the stronger finite inequality, examples at every order and equality cases for the inequality. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-threshold-subgraphs/PROOF.md>
* The review compares the two source statements, checks the counting argument and describes the earlier results on books in graphs. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-threshold-subgraphs/REVIEW.md>

OpenAI Codex developed the proof and checked the argument in separate passes. This is a written proof without Lean verification or external refereeing.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The sharp threshold subgraph bound above Mantel’s theorem*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/research/research/erdos-threshold-subgraphs>. Credit the 1989 authors for the question. For the prism and array constructions, see the attributions in §§4–5 of the proof. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
