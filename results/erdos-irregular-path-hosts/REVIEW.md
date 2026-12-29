# Review of Problem 3 on path irregular graphs

OpenAI Codex and Cinna Davis · 26 December 2026

## Statement and attribution

Yousef Alavi, Alfred J. Boals, Gary Chartrand, Ortrud R. Oellermann and Paul Erdős conclude *K-Path Irregular Graphs*, Congressus Numerantium **65** (1988), 201–210, with Problem 3 on p. 209, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=9>.

> Determine all even integers $`k\ge2`$ such that every graph is an induced subgraph of a $`k`$-path irregular graph.

The bar in $`\ge`$ is visible in the page image. Extracted text can lose it. The authors define the property on pp. 201–202, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=2>. A host is connected. The input may be disconnected. Only the copy of the input has to be induced. A path of length $`k`$ has $`k+1`$ distinct vertices. All degrees are taken in the host.

Two examples distinguish these conventions. In $`K_{k+1}`$ for $`k\ge2`$, all distances between different vertices are 1, yet a path through the whole clique has length $`k`$ and equal-degree ends. Conversely the two leaves of a three-vertex path are joined by a walk of length 4, although the graph has no path of length 4. The authors separately define the homogeneous condition, which requires every vertex to be an endpoint of such a path.

The opening of §3 on p. 207, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=7>, attributes the length-two embedding to reference [1] on p. 210, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=10>. This is Y. Alavi, G. Chartrand, F. R. K. Chung, P. Erdős, R. L. Graham and O. R. Oellermann, *Highly Irregular Graphs*, Journal of Graph Theory **11** (2) (1987), 235–249, <https://doi.org/10.1002/jgt.3190110214>. See the definition on p. 236, <https://fanchung.ucsd.edu/ron/papers/87_03_highly_irregular.pdf#page=2>, and Theorem 1 on pp. 238–239, <https://fanchung.ucsd.edu/ron/papers/87_03_highly_irregular.pdf#page=4> and <https://fanchung.ucsd.edu/ron/papers/87_03_highly_irregular.pdf#page=5>. It gives order $`4n-4`$ for inputs of order $`n\ge2`$.

For the odd lengths see Proposition 5 and Corollaries 1–2 on pp. 207–209 of the 1988 paper. The last variable in Corollary 2 is printed as $`n`$. The abstract, §3 and Corollary 1 identify the odd parameter as $`k`$. The order estimate there concerns fixed odd lengths. Problem 3 asks only for existence. The part supplied by the tree construction is **every even length at least four**.

### Copies checked

SHA-256 of the complete PDF files inspected on 26 December 2026, in publication order.

* <https://fanchung.ucsd.edu/ron/papers/87_03_highly_irregular.pdf> — `50b1ee005ebaa602aab74757e4adab4f8498fbee131033da77a4ae6c1750b8a1`
* <https://users.renyi.hu/~p_erdos/1988-15.pdf> — `3c986e14244a3bb07008e2c1946e8078f7b190e1857d85db3dd00bf153d8c3e7`

## Mathematical checks

### The two rows

The construction in §4 of the proof uses the 1987 theorem's matching between each pair of distinct columns. Only distinct nonadjacent indices give crossed edges. The within-column edges are specified separately. Joining the last column internally would invalidate the degree count. At $`n=2`$ there are no added vertices, and either choice of matching gives the four-vertex path. For zero or one input vertex the one-vertex host suffices.

### When can two degrees agree?

Attaching leaves to the original vertices can create new violations. For example, attaching a leaf to each end of a path of length $`2t-2`$ creates a path of length $`2t`$ between leaves. In §2 the leaves occur only at special levels. Their degrees, like the other repeated degrees, come from ranks assigned $`t-1`$ levels above them.

A separate check of §3 works directly with depths. In a single tree let the equal-degree endpoints have depths $`h\le h'`$ and let their last common ancestor have depth $`a`$. The path length is

```math
(h'-h)+2(h-a).
```

If $`h=h'`$, length $`2t`$ forces a split at depth $`h-t`$. On the first special level this is impossible. On every later one the two children just after the split have distinct ranks and supply the endpoint degrees.

If $`h\lt h'`$, then $`h'-h\ge t`$. A path of length at most $`3t-2`$ gives $`2(h-a)\le2t-2`$. The branches therefore agree through depth $`h-t+1`$, exactly where the rank determining the first degree is assigned. The rank determining the second is strictly smaller. This argument includes the case where the first endpoint itself is the last common ancestor.

For different trees the first special levels have distinct degrees in the two trees. Repetition thus costs at least $`(t-1)+(2t-1)`$ edges in the trees and at least one more in $`B`$. Paths through $`B`$ may have chords and many different lengths. Only the lower bound of one edge matters. If the input is already connected and nonempty, one can use it directly as $`B`$, taking $`N=|V(B)|`$. A simple path between old vertices cannot use any of the new edges.

### Limits of the simultaneous statement

At $`t=2`$ the construction guarantees 1, 3 and 4. At $`t\ge3`$ it includes the consecutive lengths $`2t-1,2t,2t+1`$. An input containing a path of length $`2t+1`$ makes all three requirements nonvacuous. The two-leaf examples in §5 show that the guarantee over all inputs is exact for these construction rules. A particular host can satisfy many more lengths, including every length at least its order.

The host may depend on the even length. Proposition 2 and the paragraph following it on p. 204, <https://users.renyi.hu/~p_erdos/1988-15.pdf#page=4>, show that imposing lengths 2 and 4 together on a nontrivial connected host already forces a bipartite half graph. Such a host cannot contain a triangle. The classification in Problem 1 on that page and the interval question in Problem 2 on p. 207 are separate from Problem 3.

## Related results and scope of the search

Gary Chartrand, *Highly Irregular* (2016), §1.5, p. 11, Problem 5.6, <https://doi.org/10.1007/978-3-319-31940-7_1>, fixes the order of a connected graph and asks which **exact sets** of lengths it can satisfy. Here the order is free and an arbitrary induced subgraph is prescribed.

The Erdős–Hajnal question at <https://www.erdosproblems.com/forum/thread/816> concerns length 3 under an edge-count hypothesis. Y. Attwa, M. Azócar Carvajal, S. Boyadzhiyska, T. Pierron and A. Taraz also study edge counts, Theorem 1.4, <https://arxiv.org/pdf/2605.09798#page=2>. For fixed $`t\ge2`$ and sufficiently large $`n`$, K. Chen, Z. Liu and Q. Zeng prove that among graphs on $`2n`$ vertices with at least $`n(n+1)/2`$ edges, only the half graph avoids equal-degree ends at length $`2t`$. See *Paths of even length with equal-degree endpoints*, Theorem 1.5, <https://arxiv.org/pdf/2607.04368#page=2>. The tree construction adds exactly one edge per vertex added to $`B`$, so $`|E(H)|-|V(H)|=|E(B)|-|V(B)|`$. Its use of sparse attachments is compatible with the density theorem.

The search on 26 December 2026 covered the 1988 title, authors, paper identifier, variants of “path irregular”, equal-degree endpoints, even paths and induced embeddings. The Semantic Scholar record at <https://api.semanticscholar.org/graph/v1/paper/adef3af886fdb4cf23ff95c1f7c308efcf3fe225/citations?fields=title,year,abstract,externalIds&limit=100> returned 22 citing records. The checks covered all 22 titles and 15 available abstracts. Several hits concern degree differences just across edges, weighted degrees or finding a large induced subgraph inside a given host. None of these formulations supplies the required embedding theorem.

Searches also covered arXiv, DataCite, the repository's two branches and issue history, indexed GitHub results, selected formal libraries and public problem registries. They located no earlier solution for all even $`k\ge4`$. OpenAlex rate limits, incomplete citation lists, search timeouts and gaps in indexing limit that finding. [Wang and Yue](https://hexagonmath.org/2612.08390v1) also proved the result for all even $`k\ge2`$ in a paper dated 26 December 2026. We make no priority claim.

OpenAI Codex carried out separate mathematical and source reviews of the proposed construction. The mathematical review derived the rank argument and checked the bounds on path lengths. A further independent OpenAI Codex review checked the assembled proof at SHA-256 `601f9b8823ace05c6d9b70e4208cd1c72f8190b7e8789f0beb35c434840ce437`. It covered the simultaneous path lengths, the length-two construction and the optional order bound. These are internal checks of a written proof. These reviews involved no formal verification. A later [Lean formalization](FORMALIZATION.md) checks the theorems. No external refereeing is claimed.

## Check on the separate order bound

In §6 the ancestor that determines a degree at depth $`s\ge t`$ has depth $`s-t+1`$. For $`s=r-1`$ this is exactly $`r-t`$, the vertex where a group for depth $`r`$ starts. This verifies that the exclusions are common to the group even for the most recent depth. There are at most $`2t`$ exclusions and at most $`d(w)`$ choices to make. At $`N=1`$ the depth bound is $`t-1`$ and the initial degree bound $`tN`$ already suffices.

The longer odd guarantee of §3 can fail here. Take $`G=K_2`$, so $`B=K_3`$ and $`N=3`$. Under both roots 2 and 3 the first special level has degree at least 2, so both trees reach depth $`t`$. Each uses degree $`tN+1`$ there, since all previous degrees are at most $`tN`$. The edge joining the two roots gives a path of length $`2t+1`$ between vertices of that degree. This length belongs to $`S_t`$ for $`t\ge3`$.
