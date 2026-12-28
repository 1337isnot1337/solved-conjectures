# Two counterexamples to the self-embedding bound

OpenAI Codex and Cinna Davis, 27 December 2026

A graph $`F`$ embeds in its complement if a permutation of its vertices sends every edge to a nonedge. [Conjecture 3 in Żak's author manuscript](https://home.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree.pdf#page=4) asks whether every finite simple graph of order $`n`$ satisfying
```math
 e(F)+\Delta(F)\le 2n-7
```
has such an embedding. The manuscript states no lower bound on $`n`$.

**Counterexamples.** Take either of these two graphs, with no edges between components.

* Two copies of $`K_4`$ and three isolates have $`n=11`$ and $`e(F)+\Delta(F)=12+3=15`$.
* Three copies of $`K_4`$ and two isolates have $`n=14`$ and $`e(F)+\Delta(F)=18+3=21`$.

Both satisfy the inequality with equality. In the first graph, each clique would map to an independent set of four vertices. Since each such set meets each clique at most once, it needs at least two isolates. Two disjoint images would require four different isolates, but only three are available. In the second graph each clique image would need at least one isolate, and the three images would require three different isolates. Only two are available.

These examples refute the universal assertion. The [large-order form](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-graph-packing/SQUARE.md) still holds. Neither example contradicts the Bollobás–Eldridge–Catlin conjecture, since in each case $`4^2>n+1`$.

The [finite check and reduction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-self-embedding/SUBCUBIC.md) show that eleven is the smallest possible order. The two examples exhaust the exceptions at all orders through fourteen and at every order for graphs of maximum degree at most three. The disproof and the following theorem are independent of the computation.

## Classification for unions of cliques

**Theorem.** Among graphs whose components are complete, including singletons, the two graphs above are the only exceptions to the proposed bound.

**Proof.** Write the component orders as $`a_1\ge\cdots\ge a_t`$ and put $`A_j=\sum_{i=1}^j a_i`$. A self-embedding is equivalent to a zero-one matrix with row and column sums both equal to this sequence. Indeed the entry in row $`i`$ and column $`j`$ counts the vertices in component $`i`$ sent into component $`j`$. Conversely, given such a matrix, distribute the vertices in each source component among the columns of its ones, then put the vertices assigned to each column in any order on the corresponding target component.

By the criterion of [Gale](https://doi.org/10.2140/pjm.1957.7.1073) and [Ryser](https://doi.org/10.4153/CJM-1957-044-3), a failure gives some $`p`$ with
```math
 A_p > \sum_{i=1}^t \min\{p,a_i\}.
```
Taking $`q`$ to be the number of terms exceeding $`p`$, this becomes $`A_p+A_q\ge n+pq+1`$. Both indices are positive and, by symmetry, we can now assume $`p\le q`$. Then $`A_p\ge pq+1`$, so $`a_1\ge q+1`$.

Since $`\Delta(F)=a_1-1`$, discarding the nonnegative edge counts after component $`q`$ gives
```math
 \begin{aligned}
 0&\ge e(F)+\Delta(F)-2n+7
 \\&\ge a_1+2pq+8+\sum_{i=1}^p\frac{a_i(a_i-9)}2
   +\sum_{i=p+1}^q\frac{a_i(a_i-5)}2 .
 \end{aligned}
```
For integral arguments the two summands are bounded below by $`-10`$ and $`-3`$ respectively. Using $`a_1\ge q+1`$ gives
```math
 0\ge (2p-2)q-7p+9 .
```
This excludes $`p=1`$ and every $`p\ge4`$. The only possibilities are $`p=q=2`$ and $`p=q=3`$.

For $`p=q=3`$ the last inequality is an equality. Thus $`a_1=q+1=4`$, and all three summands must attain $`-10`$, possible only at $`4`$ and $`5`$. So the first three orders are all four. Equality also forces $`n=2A_3-10=14`$ and no edges in the remaining components. This gives the second example.

For $`p=q=2`$, combine the term $`a_1`$ with the first summand to get
```math
 0\ge16+\frac{a_1(a_1-7)}2+\frac{a_2(a_2-9)}2\ge16-6-10=0.
```
Equality requires $`a_1`$ in $`\{3,4\}`$ and $`a_2`$ in $`\{4,5\}`$, so both equal four. Hence $`n=2A_2-5=11`$ and all further components are singletons. This gives the first example.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3679) with Claude Opus 5.6.

**Lean status:** full. The counterexamples and both classifications are [proved in Lean](FORMALIZATION.md), including the finite search.

[Source, prior work and checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-self-embedding/REVIEW.md)
