# Review and sources for nearest-neighbour graphs in products

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3400)

## Exact target

[Zdeněk Dvořák, Tony Huynh, Gwenaël Joret, Chun-Hung Liu and David R. Wood, *Notes on Graph Product Structure Theory*](https://arxiv.org/abs/2001.08860), 2019–20 MATRIX Annals (2021).

- [Conjecture 28 on page 14](https://arxiv.org/pdf/2001.08860#page=14): every $`k`$-nearest-neighbour graph in $`\mathbb R^d`$ is a subgraph of $`H\boxtimes\mathbb Z^{d-1}`$ for some graph $`H`$ with treewidth at most $`f(k,d)`$. The authors say that it is trivial for $`d=1`$ and true for $`d=2`$. The planar case is [Theorem 22 of Dujmović, Morin and Wood](https://arxiv.org/pdf/1907.05168#page=17).
- Open Problem 29 on the same page: can the graph of a $`(d,k)`$-neighbourhood system be obtained from clique-sums of graphs $`G_i\subseteq(H_i\boxtimes P^{(d-1)})+K_a`$, where $`H_i`$ has treewidth at most $`k`$ and $`a`$ depends only on $`k`$ and $`d`$?

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/nearest-neighbour-product-structure/PROOF.md) shows that Conjecture 28 is false for all $`d\ge3`$ and $`k\ge2`$. For $`k=1`$ it is true, so the conjecture is settled for all $`d`$ and $`k`$. The answer to Open Problem 29 is no for all $`d\ge3`$ and $`k\ge2`$, also with any other bounds on the treewidth and on $`a`$ in terms of $`k`$ and $`d`$. Open Problem 29 for $`d=2`$ is not treated.

## Proof review

Claude wrote the proof. An OpenAI Codex session that did not develop it read all of it at SHA-256 `91d356bafd88ee8019fc7866b8e69f35abcd4eecf14ca0f1394620b7c45ea614` ([research copy](https://github.com/1337isnot1337/solved-conjectures/blob/9150d135db65d501e242476de80d97b9c5faa6e7/research/nearest-neighbour-product-structure/PROOF.md)), compared the statements with the source, and passed it. It checked these points.

- Every point has exactly one parent, also at the last step of the construction.
- The two nearest points of each corner and midpoint are strictly closer than all others.
- The balls have disjoint interiors, including the midpoint balls next to level 1, and they touch exactly along the edges.
- Intersections of adjacent bags are cliques in the original pieces, also when edges are deleted after gluing. A path that leaves a bag returns through the same clique and avoids the extra vertices.
- The diameter bound for the pieces and both conclusions for $`d\ge3`$ and $`k\ge2`$.

The text here is the reviewed text. The reader did not run the program.

## Program

The program tests each condition explicitly and stops with exit status 1 at the first failure. It does not use `assert`, which `python3 -O` would remove. An earlier version did, and it also accepted an upper limit of 0 and then checked nothing. Claude ran the present version.

- `python3 -I check.py 4` passes for $`L=1,2,3,4`$, and `python3 -I -O check.py 3` passes for $`L=1,2,3`$.
- The limits `0` and `-1`, a limit that is not a number, and a missing limit are rejected with exit status 1. For `0` this was also tested with `-O`.
- Three altered copies fail for $`L\le2`$, with and without `-O`. One expects the radius $`2L+2`$, one has larger balls, and one omits some of the contacts.

This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

- [Miller, Teng, Thurston and Vavasis](https://doi.org/10.1145/256292.256294) prove that $`k`$-nearest-neighbour graphs in $`\mathbb R^d`$ have separators of order $`O(n^{1-1/d})`$. That remains the known structure in dimension three and higher.
- Our [theorem on touching graphs of balls](https://github.com/1337isnot1337/solved-conjectures/issues/3307) gives a different product structure for the same graphs. There one factor has bounded treewidth and the other one is a complete graph on $`O(n^{1-1/d})`$ vertices.

## Search for earlier resolutions

Claude and a separate Codex session each searched for an earlier answer and found none. The searches covered papers citing the source (OpenAlex and OpenCitations), arXiv titles and texts, DataCite (which includes Zenodo and figshare), general web search, a [problem page of Pat Morin](https://patmorin.github.io/layered-partitions.html), and the issues of this repository.

**Limits.** Semantic Scholar was rate limited, and the publisher's page did not load. A bounded search cannot prove that no other solution exists.
