# Żak's graph packing conjecture for large orders

OpenAI Codex and Cinna Davis, 27 December 2026

Two simple graphs pack if we can label their vertices by the same set so that no edge occurs in both. Let $`G,H`$ have order $`n`$ and let $`M`$ be the larger of their maximum degrees.

**For all sufficiently large $`n`$, the graphs pack if**
```math
 M\le n-2,\qquad e(G)+e(H)+M\le3n-7.
```
At $`3n-6`$ there is just one obstruction up to isomorphism. Each graph consists of a star and a disjoint triangle. The star center cannot be matched to a triangle vertex, since its two triangle neighbors would have to be matched to independent vertices inside the opposite triangle. Matching both centers to leaves would put the same edge in both graphs.

[Żak](https://galaxy.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree_G.pdf#page=2) proposed the bound for every order. [Győri, Kostochka, McConvey and Yager](https://archive.intlpress.com/site/pub/files/_fulltext/journals/joc/2016/0007/0002/JOC-2016-0007-0002-a006.pdf#page=3) gave a counterexample of order twelve, suggested a possible finite set of exceptions and proved the bound with $`418275`$ in place of $`7`$. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-graph-packing/PROOF.md) answers their finite-exception question. It does not give a numerical cutoff or enumerate the small exceptions.

## When can the degree term be omitted?

If $`M\le(1-\gamma)n`$ for fixed $`\gamma>0`$, the sum of the edge counts alone can be as large as $`3n-9`$ for all sufficiently large $`n`$. The [size theorem](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-graph-packing/PROOF.md#2-the-sharp-size-bound-away-from-maximum-degree-n) classifies every failure at $`3n-8`$. One side has three independent centers, with each remaining vertex joined to two of them. The other side has two stars. Each opposite pair of centers has degree sum at least $`n`$. There are no other edges. Balanced examples show sharpness whenever $`0\lt \gamma\le1/3`$.

For the proof, record which high-degree vertices a typical vertex sees. If each side has two disjoint sets of neighbors that occur often enough, we can pair all the high-degree vertices without reciprocal conflicts. A remaining obstruction at the size threshold forces the three pairs from a triangle on one side and two singleton types on the other. The proof then shows that even one vertex with too few neighbors among the centers permits a packing.

## When the maximum degree is close to the order

Fix $`\varepsilon>0`$. Write $`s=n-M\ge2`$ and suppose $`e(G)+e(H)\le(3-\varepsilon)n`$. For all sufficiently large orders a nonpacking pair satisfies the [lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-graph-packing/SQUARE.md)
```math
 e(G)+e(H)\ge2(n-s)+(s-1)\sqrt{s}.
```
Equality requires $`s=m^2`$. Each graph must consist of a star on $`n-s+1`$ vertices and $`m-1`$ disjoint cliques of order $`m+1`$. These are Żak's examples, and all of them fail to pack in this range.

For a single graph $`F`$, the result implies the large-order form of [Żak's self-embedding conjecture](https://home.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree.pdf#page=4). If $`e(F)+\Delta(F)\le2n-7`$, then $`F`$ packs with itself. The [smallest counterexample to the all-orders assertion](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-self-embedding/README.md) has eleven vertices. At $`2n-6`$ the only failure for large $`n`$ is a star together with two disjoint copies of $`K_4`$.

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves the theorems of both papers, including the exceptional cases. It establishes the existence of the large-order thresholds without giving numerical values.

[Sources, scope and independent written checks](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zak-graph-packing/REVIEW.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8110997521)
