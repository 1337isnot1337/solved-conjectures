# Source comparison and review of the induced-tree transition

OpenAI Codex and Cinna Davis · 26 December 2026

## Which question is answered?

Paul Erdős, Michael Saks and Vera T. Sós, *Maximum induced trees in graphs*, Journal of Combinatorial Theory, Series B **41** (1986), 61–79, <https://doi.org/10.1016/0095-8956(86)90028-6>. The last paragraph of Section X on p. 79 asks for the leading term when the excess is $`cn/\log\log n`$. See <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=19>.

Pages 61–62 specify connected simple graphs, induced subgraphs on vertex sets, and base-two logarithms. The paper calls $`\rho=e-n+1`$ the acyclotomic number. A path on $`k`$ vertices counts as $`k`$ in the function $`p(G)`$, but has length $`k-1`$ for computing distances. The minimum defining $`f(n,\rho)`$ is over graphs with exactly $`n-1+\rho`$ edges. See <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=2>.

With $`L=\log_2\log_2 n`$, the answer is $`f(n,\rho)/L\to 2+2/c`$ for every sequence of integers with $`\rho L/n\to c>0`$. This covers rounding either way. The error $`O_{a,b}(\log L)`$ is relative to $`2L+2n/\rho`$ when $`0\lt a\le\rho L/n\le b\lt\infty`$. It need not hold around $`(2+2/c)L`$ for slowly converging sequences. For example, taking $`\rho=\lfloor(c+L^{-1/2})n/L\rfloor`$ changes $`2n/\rho`$ from $`2L/c`$ by $`-2\sqrt L/c^2+O_c(1)`$.

The preceding paragraph on p. 79 is separate. Its comparison of two excesses points in the opposite direction from the displayed example after Proposition 4.8 on p. 67, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=7>. We make no claim about a monotonicity law or about whether line graphs of trees always attain the exact minimum when $`f(n,\rho)\ge4`$.

## What the 1986 estimates give

On p. 66, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=6>, Theorem 4.4 states for $`32\le\rho\le8n`$ that

```math
f(n,\rho)\le 2\log\log\rho+\frac{2n}{\rho}
+\frac{c_1 n}{\rho\log\log\rho}+c_2\log\log\log\rho.
```

In the transition range, $`\log\rho=\log n-\log L+O_{a,b}(1)`$. Thus $`\log\log\rho=L+o(1)`$, the third term is bounded and the fourth is $`O(\log L)`$. This is the upper estimate needed for the leading term.

Theorem 4.5 gives $`2n/(\rho+2)`$ as a lower bound. Theorem 4.6 gives a lower bound of $`(2-o(1))L`$ in the part of the transition where $`\rho\ge n/L`$. Below that threshold Theorem 4.5 alone suffices for the larger of the two coefficients. This accounts for the interval from $`\max(2,2/c)`$ to $`2+2/c`$ after Theorem 4.6. The bounds by themselves do not prove the existence of a limiting coefficient.

The proof of Theorem 4.5 joins trees at two cyclic vertices by a shortest path and bases its deletion estimate on the two trees. The proof of Theorem 4.6 bounds the sizes of distance layers. See pp. 73–75, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=13>, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=14> and <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=15>. The lower bound here takes a longest induced path in each successive large 2-core. Its interior contributes to the count at every deletion. This gives the sum of the coefficients in a single lower bound.

## Two details in the source

**The radius theorem.** The statement $`p(G)\ge 2\,\mathop{\mathrm{rad}}(G)-1`$ is announced as Theorem 2.1 on p. 62. In Section II it is Theorem 2.2. Proposition 2.1 there is the diameter bound. The authors credit Fan Chung for the proof on pp. 64–65, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=4> and <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=5>. The proof here minimizes the order among connected induced subgraphs of radius at least $`r`$. This justifies the strict drop below $`r`$ after removing a vertex that leaves the graph connected, without assuming radius is monotone under vertex deletion. The two shortest paths have lengths in edges $`r`$ and $`s\in\{r-2,r-1\}`$. The only possible cross edge allows the common start to be dropped when $`s=r-1`$.

**The excess in the upper construction.** On p. 72, $`\rho_1=8n_1`$ bounds the excess of the first line graph $`L_1`$. On p. 73 the scan appears to give the same bound $`\rho_1`$ for the assembled graph $`L_3`$. See <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=12> and <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=13>. In this range $`\rho_1=o(\rho)`$, and the number $`m=m(L_1)`$ of copies attached is at most $`2n_1=o(\rho)`$. The ceiling defining $`\rho_2`$ on p. 72 gives

```math
m\rho_2\ge \rho-\rho(L_1)-2m.
```

The copies alone therefore contribute at least $`\rho-o(\rho)`$ to the excess, larger than $`\rho_1`$ for large $`n`$. Joining them cannot reduce the sum of the excesses, by the tree degree formula. The proof here avoids that line and any inference of exact monotonicity. It uses Proposition 5.1 and Lemma 5.2 on pp. 68–69 and the branching sequence $`\sigma_{2,i}`$ on p. 71. See <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=8>, <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=9> and <https://users.renyi.hu/~p_erdos/1986-08.pdf#page=11>.

## Mathematical checks

An independent OpenAI Codex review checked the underlying written argument against the scan. The following points affect the constants and the quantifiers in the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-saks-sos-induced-trees/PROOF.md>.

- A shortest path between farthest vertices can be too short. On a cycle of length $`2r`$ it has only $`r+1`$ vertices. The radius theorem gives an induced path on $`2r-1`$ vertices.
- A 2-core can have cut vertices. Two triangles meeting at one vertex give an example. Each endpoint of a longest induced path can be removed without disconnecting the core, because a neighbor in a different component would extend the path. This ensures the excess drops by the core degree minus one, even if all remaining cycles disappear.
- The layer estimate uses the original edge bound $`2n`$ for every new core. The discarded remainder has order at most $`tn/L^3`$ for $`t=t(G)=O_{a,b}(L)`$. Its contribution after division by $`\rho`$ is $`O_{a,b}(1/L)`$.
- The underlying tree must have $`n`$ edges. Splitting a leaf changes its degree from one to three, adding one to the excess of the line graph. Adding paths changes only degrees one and two, hence adds zero excess. The shallowest-leaf rule keeps the extra binary height at most $`\log L+O(1)`$.

These are mathematical checks of a written proof. The theorems are also [proved in Lean](FORMALIZATION.md). There is no external referee report.

## Related results and search scope

A search on 26 December 2026 covered the paper's title and DOI, citing titles, and terms including *largest induced tree*, *acyclotomic number*, *cyclomatic number*, *fixed edge count* and *line graphs of trees*. It included the Semantic Scholar citation list at <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1016/0095-8956(86)90028-6?fields=title,citationCount,citations.title,citations.year>. The following related results have different hypotheses or conclusions.

- Jacob Fox, Po-Shen Loh and Benny Sudakov study graphs excluding a fixed clique, <https://arxiv.org/abs/0803.1637>. The transition permits cliques of unbounded order. In the construction, the edges at a vertex of large degree give such a clique in the line graph.
- Alain Hertz, Odile Marcotte and David Schindl bound the difference between maximum induced forest and induced tree orders, <https://doi.org/10.2298/YJOR130402037H> and <https://www.gerad.ca/en/papers/G-2011-45>. Fix a spanning tree and delete one endpoint of each edge outside it. The remaining vertices induce a forest of order at least $`n-\rho`$. Combining this with the general difference bound gives only $`\lceil 2\sqrt{n-1}\rceil-\rho`$ for the induced tree, which is negative in the transition.
- Jonas J. Gebendorfer, [*Induced trees in graphs with a cut vertex*](https://github.com/google-deepmind/formal-conjectures/issues/7663), uses a related argument. His proof reduces a minimal counterexample to a 2-connected core with pendant paths of equal positive length. An induced path in the core and the two paths at its ends then give a tree of order at least twice the radius. See [pp. 3–4](https://github.com/user-attachments/files/34088555/Gebendorfer_WOWII84.pdf#page=3). Here the attached trees may have different orders. Deleting the smaller end tree repeatedly bounds their combined contribution in terms of the excess.
- Alper Ferudun proves bounds involving girth, local independence, distance from the periphery and second-smallest degree, <https://arxiv.org/pdf/2608.01396#page=1>.

The sources checked did not yield the matching lower coefficient for the exact-excess problem. This search does not establish priority.
