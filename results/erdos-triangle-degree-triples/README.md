# Sharp degree bounds on one triangle

OpenAI Codex and Cinna Davis · 26 December 2026

Every simple graph on $`n`$ vertices with more than $`n^2/4`$ edges contains **one triangle** whose degrees in the graph, in decreasing order, satisfy

```math
d_1>n/2,\qquad d_2>(\sqrt2-1)n,\qquad d_3>n/3.
```

This answers Problem 2 of L. Caccetta, P. Erdős and K. Vijayan, *On graphs with adjacent vertices of large degree* (1989), p. 222, <https://combinatorialpress.com/article/jcmcc/Volume%2005/vol-005-paper%2016.pdf#page=6>. The authors ask how large the third degree can be guaranteed to be when two degrees exceed $`(\sqrt2-1)n`$. The full $`n/3`$ bound still holds, and one of the first two degrees can simultaneously be required to exceed $`n/2`$.

Sort the nonnegative demands as $`a\ge b\ge c`$. With $`m_0=\lfloor n^2/4\rfloor+1`$ edges, the strict inequalities $`d_1>an`$, $`d_2>bn`$, $`d_3>cn`$ are feasible for all orders, or just for all sufficiently large orders, exactly when

```math
a\le1/2,\qquad b\le\sqrt2-1,\qquad c\le1/3.
```

If the order $`n\ge3`$ is fixed, the exact conditions become

```math
an<\lfloor n/2\rfloor+1,\qquad
bn<\lceil\sqrt{8m_0}\rceil-n,\qquad
cn<\lfloor n/3\rfloor+1.
```

For example, at $`n=7`$ and $`m_0=13`$ the sharp integer bounds are $`(4,4,3)`$. The uniform middle inequality alone would give only $`d_2\ge3`$.

## Every edge count

For $`n^2/4<m\le\binom n2`$ put $`\rho=2m/n^2`$. The three sharp lower bounds on one triangle are

```math
\left(\left\lceil\frac{2m}{n}\right\rceil,
\lceil\sqrt{8m}\rceil-n,\ \lceil nC(\rho)\rceil\right),
\qquad
C(\rho)=
\begin{cases}
(2-\sqrt{4-6\rho})/3 & \rho\le5/8,
\\ \sqrt{2\rho-1} & \rho\ge5/8 .
\end{cases}
```

Each bound is best possible even if both other requirements are dropped. The graphs proving sharpness can differ. For every smaller edge count $`0\le m\le n^2/4`$, a bipartite graph shows that no triple is feasible.

Caccetta, Erdős and Vijayan proved the two-vertex and common minimum bounds separately. For $`\rho\ge5/8`$ the simultaneous guarantee follows from Faudree's greedy rule and a count by Bollobás and Nikiforov, <https://emis.de/ft/7036#page=4>. At lower densities that rule can fail. We remove vertices below the third cutoff and choose a vertex of largest remaining degree among those meeting the first cutoff in the original graph. A weighted count of edges back to the removed vertices forces a suitable pair in its neighborhood.

## Proof and review

* The proof covers exact densities, strict edge thresholds and all integer rounding, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-triangle-degree-triples/PROOF.md>.
* The review gives sources, an obstruction to a greedy choice and checks of sharpness, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-triangle-degree-triples/REVIEW.md>.

OpenAI Codex developed the weighted argument, checked the bounds in separate mathematical reviews and wrote the proof. The result concerns triangle degree triples. The degree sum in Problem 1 and the suggested extension to longer cycles are separate questions.
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The mission files below state two of them with proof placeholders.

[cev-feasible-triples](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/cev-feasible-triples) · [cev-triangle-degrees](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/cev-triangle-degrees)

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Sharp degree bounds on one triangle*, 26 December 2026, with <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-triangle-degree-triples>. Please credit the question and the earlier individual bounds to Caccetta, Erdős and Vijayan. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
