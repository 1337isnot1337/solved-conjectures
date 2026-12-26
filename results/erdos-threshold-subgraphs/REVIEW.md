# Review of the threshold subgraph bound

OpenAI Codex and Cinna Davis · 26 December 2026

## The statement in the 1989 paper

P. Erdős, A. Gyárfás, E. T. Ordman and Y. Zalcstein, *The size of chordal, interval and threshold subgraphs*, Combinatorica **9** (3) (1989), 245–253, <https://doi.org/10.1007/BF02125893>. The page images in <https://users.renyi.hu/~p_erdos/1989-38.pdf> were checked for the inequalities and the definitions. The scan has SHA-256 `35ebe2d29eff1d401660a40905ab0ad9f97f9df055804ac9d4bed5cf4d01c8ac`.

* Page 245 defines the extremum at fixed order and edge count, notes the balanced bipartite example, takes $`m\ge n^2/4+1`$ for dense graphs and gives the threshold guarantee with a strict $`>(1+c)n/2`$. <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=1>
* Page 246 says that the constants generally remain to be determined. There is no numbered conjecture predicting $`1/3`$. Size means edge count. The threshold condition applies to all vertex subsets of the chosen subgraph. <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=2>
* Lemma 2.5 on p. 247 assumes a triangle and excludes $`K_4`$. The proof in §2 also handles a threshold subgraph without a triangle, which consists of a star and possible isolates if it has an edge. <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=3>
* Theorem 4.3 on p. 249 prints $`m\ge n^2/4`$ with conclusion $`\tau(G)\ge(1+c)n/2`$ and omits the proof. The assertion that some $`c>0`$ works fails for every even order at equality. Example 4.4 on pp. 249–250 gives the upper coefficient $`3/4`$, or $`c\le1/2`$. Its parameter $`1/3`$ specifies the sizes of the parts in that construction. <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=5> and <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=6>

N. V. R. Mahadev and U. N. Peled, *Threshold Graphs and Related Topics* (1995), §18.2, identify the dense assumption with the extra edge and describe the threshold answer as partial. Their Theorem 18.2.7 explains the positive constant by deleting low-degree vertices and combining a star with the triangles on an edge. In that proof the two constraints are $`c\le d\lt e^2/(1-e)`$ and $`c\le(1-4e)/3`$, with $`0\lt e\lt1/4`$. Taking $`e`$ small to improve the second bound forces the first toward zero. See <https://doi.org/10.1016/S0167-5060(06)80020-8>, the chapter preview <https://www.sciencedirect.com/science/chapter/bookseries/pii/S0167506006800208> and the excerpt containing the theorem <https://www.sciencedirect.com/topics/mathematics/induced-subgraph>.

For $`n=2q+1`$, the strict Mantel cutoff starts at $`q(q+1)+1`$ edges and the introduction’s cutoff at $`q(q+1)+2`$. Both give the sharp leading coefficient $`2/3`$. The result concerns this coefficient. It leaves the exact minimum for general $`n,m`$ and the interval and triangle-star constants undetermined.

## Why a bound on the largest book does not suffice

A book consists of triangles sharing an edge. Write $`B=\max b_{uv}`$ for the largest booksize, $`T`$ for the number of triangles and $`Q=\sum d_u^2`$. The 1989 paper already invokes Edwards’s book theorem on p. 248, <https://users.renyi.hu/~p_erdos/1989-38.pdf#page=4>. For $`m>n^2/4`$ the bound $`B>n/6`$ is due independently to C. S. Edwards and to N. Khadžiivanov and V. Nikiforov. See the historical account in Y. Li, L. Liu and B. Ning, *The spectral Erdős book theorem*, <https://arxiv.org/pdf/2609.20225#page=2>.

B. Bollobás and V. Nikiforov, *Books in graphs*, p. 4, attribute $`B\ge2m/n-n/3`$ to Edwards in Corollary 2. Their equation (8) gives more information, <https://arxiv.org/pdf/math/0405080#page=4>.

```math
(6B-n)T\ge B(Q-mn).
```

Here $`Q>mn`$ and some edge has degree sum greater than $`n`$, hence a common neighbour. Thus $`6B>n`$ and $`3T\le mB`$ yields $`B\ge Q/(2m)-n/3`$. The mean degree at a uniformly chosen edge endpoint is $`Q/(2m)`$. Adding the bounds gives an estimate for $`\Delta(G)+B`$. The proof needs a lower bound for $`\max_{(u,v)}(d_u+b_{uv})`$.

For example, take three independent sets of eight vertices. Join the first completely to both others and put a 3-regular bipartite graph between the latter two, using cyclic offsets 0, 1 and 2 modulo 8. There are $`128+24=152>24^2/4`$ edges. Only the first set has degree at least 12. Edges from it have just three common neighbours, below $`24/6`$. The other edges have eight common neighbours but both degrees are 11. No orientation meets both separate guarantees, though the sum in the proof is 19 in the best orientation.

Li, Liu and Ning, Appendix A, use the same neighbourhood count on a triangle in the equivalent form $`\sum_{uv\in E(\triangle)}(n-d_u-d_v+2b_{uv})\ge n`$. They count contributions with multiplicity $`b_{uv}`$ and bound it by $`B`$, <https://arxiv.org/pdf/2609.20225#page=27> and <https://arxiv.org/pdf/2609.20225#page=28>. The weighted book estimate of Y. Li, H. Liu and S. Zhang, Lemma 2.6, controls common-neighbour weight, <https://arxiv.org/pdf/2508.14366#page=6>. In §3 of this proof the divisor $`b_{uv}`$ makes each edge in a triangle contribute exactly once after summation, and the bound on either adjacent codegree keeps the degree of the appropriate endpoint.

## Checks on the proof

**Threshold labels.** Giving $`v`$ label $`R-p`$ leaves room for all $`p`$ private leaves together. A single common neighbour exceeds that allowance by one. The labels work also when $`p=0`$ or $`b=0`$. Conversely deleting a maximum-label vertex preserves the defining condition on the remaining sets. The $`K_4`$ exclusion enters only in proving the upper bound. For instance $`K_5`$ itself is threshold with ten edges, while $`M=7`$.

**Signs and divisors.** Inclusion-exclusion gives $`d_w\le n+b+2M-2(L+s)`$ even when all three neighbourhoods intersect. The comparison in §3 reduces after clearing denominators to $`h(2b-s)\ge0`$. The smallest possible positive $`s`$ in the nonintegral case is $`2/3`$, exactly where $`2s-1=s/2`$. Edges in no triangle have disjoint neighbourhoods and contribute a nonpositive term without division. The sum uses unordered edges even though $`M`$ uses both orientations.

**Rounding.** The three prism choices have $`(D,\sum e_i^2)=(4,6),(3,3),(5,9)`$. They yield surpluses of $`1,3/4,7/4`$ over $`n^2/4`$. At the smallest orders $`4,3,5`$ respectively, the whole bottom row can be empty. The upper row consists of three nonempty parts in every case. It supplies both orientations for every unused part, and the degree comparison covers the vertical edges even if only one bottom part is occupied. For the regular array in §5, the surplus is $`3k(k-4)t^2/4`$, positive from $`k=5`$ onward. Equality in (1) is an assertion about the finite degree bound, separate from the all-order asymptotic.

## Earlier examples and limits of the search

Bollobás and Nikiforov give both families on p. 5, <https://arxiv.org/pdf/math/0405080#page=5>. Example 5 cites Edwards’s unpublished 1977 manuscript and Khadžiivanov and Nikiforov (1979), references [3] and [10], <https://arxiv.org/pdf/math/0405080#page=12> and <https://arxiv.org/pdf/math/0405080#page=13>. For the two constant rows of sizes $`k+1,k-1`$ the prism has $`6k`$ vertices, $`9k^2+3`$ edges, maximum degree $`3k+1`$ and booksize $`k+1`$. The leading upper bound along these orders already follows by applying the 1989 root-edge description. Li, Liu and Ning give the two arbitrary constant rows in Example 3.9, <https://arxiv.org/pdf/2609.20225#page=16>.

Example 4 credits the array to P. Erdős, R. J. Faudree and C. C. Rousseau, *Extremal problems and generalized degrees* (1994), <https://doi.org/10.1016/0012-365X(92)00473-5>. See also Example 3.7 of Li, Liu and Ning, <https://arxiv.org/pdf/2609.20225#page=14>. Both families are prior constructions. The attribution here follows the cited accounts.

The 26 December 2026 search covered the source title and DOI, author names, threshold subgraphs, threshold dimension, chordal subgraphs, books, codegrees and degree sums. The query <https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/BF02125893/citations?fields=title,externalIds,publicationDate,abstract&limit=1000> returned eight citing titles with six abstracts. Among the related papers, L. Gishboliner and B. Sudakov study chordal subgraphs, <https://arxiv.org/pdf/2205.08474#page=1>. A chordal subgraph need not be threshold, as the four-vertex path shows. The earlier covering and partition problem at <https://doi.org/10.1137/0608012> asks how many pieces are needed to cover a graph.

Checks also covered both repository branches and issue history, indexed GitHub material, arXiv, DataCite, selected formal libraries and public problem registries. They located no earlier determination of this threshold constant. The OpenAlex citation query was rate-limited, some file listings were truncated and some texts were available only in excerpts. These checks cannot establish priority. OpenAI Codex checked the written argument internally. A later [Lean formalization](FORMALIZATION.md) checks the proof. There has been no external refereeing.
