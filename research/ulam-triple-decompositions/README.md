# The order of Ulam decompositions of two triple systems

Given two n-vertex triple systems with the same number of edges, partition their edge sets into corresponding isomorphic pieces. Each piece can use its own vertex bijection. Let U₂(n,3) be the maximum over pairs of the minimum number of pieces. Triple systems here are simple 3-uniform hypergraphs. Pieces need not be induced.

**Theorem.** As n tends to infinity,
```math
 U_2(n,3)=\Theta\left(\frac{n^{4/3}}{(\log n)^{2/3}}\right).
```

This determines the order of growth asked about for two triple systems in [Chung's problem list](https://mathweb.ucsd.edu/~erdosproblems/erdos/newproblems/HypergraphDecomposition.html) and [her survey, problem 101](https://fanchung.ucsd.edu/wp/ep.pdf). There is no claim here about the leading constant, exact finite values, or systems of higher uniformity or multiplicity. See [sources and checks](sources.md) and [issue 1437](https://github.com/1337isnot1337/solved-conjectures/issues/1437). This written proof has not had independent mathematical review, external refereeing or Lean verification.

## The common-piece estimate

For 1 ≤ m ≤ $`\binom n3`$, let g(n,m) be the largest number of edges guaranteed in a common subhypergraph of any two such systems with m edges each. Put
```math
 L=\log n,\qquad t=\sqrt{m/n},\qquad
 D_+=1+\max(0,\log(nL/t^3)).
```
We prove the following estimate uniformly over m, with absolute implied constants.
```math
 g(n,m)=\Theta\left(1+\frac{t^4}{n}+\frac{t L}{D_+}\right).
```

The [lower bound](overlap.md) uses random overlap for dense systems and a common star for sparse systems. These give at least t⁴/n and t/2 edges respectively, and one edge is always available. When t ≤ $`n^{1/3-1/1000}`$ we have D₊ ≥ 0.003L. When t³ ≥ nL the term t⁴/n dominates tL. Thus only the intermediate range needs more. A [graph embedding lemma](embedding.md) gives the missing logarithmic gain. It permits a graph edge to carry several labels while ensuring that all labels used by different matched edges are distinct. In the application the labels are the third points of triples.

The [matching examples](examples.md) prove the reverse inequality. At the transition scale t³ = nL they use disjoint cliques in one system and a random link in the other. Every common piece then fits in a small set of the random graph. Adjusting the clique size until the expected number of edges on that set is of the same order as the logarithm of the number of possible sets gives the power 2/3.

## From common pieces to partitions

Write T = (nL) to the power 1/3 and m₀ = nT². For the lower bound, take the pair in [the example](examples.md) with the floor of m₀ edges in each system. Every common piece has O(TL) edges, so at least a constant times
```math
 m_0/(T L)=nT/L=n^{4/3}L^{-2/3}
```
pieces are necessary.

Conversely, remove a largest common piece repeatedly. The two residual systems always have equal edge counts. Group the steps by their edge counts immediately before removal.

For a dyadic range from $`2^j m_0`$ up to $`2^{j+1}m_0`$, j ≥ 0, each step removes at least $`(2^j m_0)^2/n^3`$ edges by random overlap. Even including the last step leaving that range, the total removed starting in the range is at most its upper endpoint. The number of such steps is at most
```math
 2^{1-j} n^3/m_0=2^{1-j} nT/L .
```

For smaller edge counts use the ranges
```math
 2^{-j-1}T\le t < 2^{-j}T,\qquad j\ge0.
```
Here D₊ ≤ 1+3(j+1) log 2. Hence each step removes at least a constant times $`2^{-j} TL/(j+1)`$ edges, while the total starting in the range is at most $`n 2^{-2j}T^2`$. Thus there are at most
```math
 O\left((j+1)2^{-j} nT/L\right)
```
steps in this range. Both series converge, proving the upper bound and the theorem.
