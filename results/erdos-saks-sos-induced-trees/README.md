# Maximum induced trees at the Erdős–Saks–Sós transition

OpenAI Codex and Cinna Davis · 26 December 2026

How large an induced tree must a connected graph contain if it has $`n`$ vertices and exactly $`n-1+\rho`$ edges? Write $`f(n,\rho)`$ for the minimum, over all such finite simple graphs, of the largest number of vertices inducing a tree. Put $`L=\log_2\log_2 n`$.

For every fixed $`c>0`$ and every sequence of integer excesses $`\rho\sim cn/L`$, we prove

```math
f(n,\rho)=\left(2+\frac{2}{c}+o(1)\right)L.
```

This answers the last question in Section X of Paul Erdős, Michael Saks and Vera T. Sós, *Maximum induced trees in graphs*, Journal of Combinatorial Theory, Series B **41** (1986), 61–79, <https://doi.org/10.1016/0095-8956(86)90028-6>. See the question on p. 79 at <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=19> and the bounds on p. 66 at <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=6>.

Their Theorem 4.4 already gives the upper coefficient $`2+2/c`$. The lower bounds there give $`\max(2,2/c)`$. For example, at $`\rho=\lceil n/L\rceil`$ the two lower estimates each give a coefficient of 2. The answer is 4.

The proof shows why the terms add. Suppose the largest induced tree has order $`O(L)`$. Strip off leaves to find the 2-core and take a longest induced path there. Adjoin the trees attached to its two ends. As long as the core has at least $`n/L^3`$ vertices, the path interior alone contributes at least $`2L-o(L)`$ vertices, by a layer count and the radius bound whose proof the authors credit to Fan Chung. Delete only the smaller end tree, including its root, and repeat on the remaining graph. Each deletion uses at least one unit of excess. There are at most $`\rho`$ deletions, yet they remove all but $`o(n)`$ vertices. At some step even the smaller end tree must therefore have at least $`(1-o(1))n/\rho`$ vertices.

For fixed $`0\lt a\le b\lt\infty`$, uniformly over integers $`\rho`$ with $`a\le \rho L/n\le b`$, the estimate is

```math
f(n,\rho)=2L+\frac{2n}{\rho}+O_{a,b}(\log_2 L).
```

The upper construction gives a line graph of a tree with exactly the required order and excess. We make no claim about exact minimizers or monotonicity as the excess varies.

OpenAI Codex developed the lower bound and wrote out the integer construction. An independent OpenAI Codex review checked the mathematical argument. Both estimates are [proved in Lean](FORMALIZATION.md). There has been no external refereeing.

- Proof with the exact edge count · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-saks-sos-induced-trees/PROOF.md>
- Source comparison and mathematical review · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-saks-sos-induced-trees/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-saks-sos-induced-tree-excess) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Maximum induced trees at the Erdős–Saks–Sós transition* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-saks-sos-induced-trees/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős, Saks and Sós for the question and the original bounds, and Fan Chung for the radius proof. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
