# Erdős–Lovász Tihany splits in claw-free graphs

**Related work.** Adrián Vázquez Velasco’s Kiwi S1284 gives every split for claw-free graphs with no induced four-cycle. The theorem here allows induced four-cycles. See the [archived source identifiers](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/catalogue-review-20261228.md#kiwi-sources).

OpenAI Codex and Cinna Davis · 26 December 2026

**Theorem.** Let $`G`$ be a finite simple claw-free graph with $`k=\chi(G)>\omega(G)`$.

* For every pair of integers $`2\le s\le t`$ with $`s+t=k+1`$, there is a partition $`V(G)=S\mathbin{\dot\cup}T`$ with $`\chi(G[S])\ge s`$ and $`\chi(G[T])\ge t`$.
* For each integer $`2\le r\le\omega(G)`$ there is a clique $`L`$ of order $`r`$ with $`\chi(G-L)\ge k-r+1`$.

The proof first finds an edge whose two ends can be deleted at a cost of at most one colour. It uses the result for fuzzy antiprismatic graphs at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/THICKENINGS.md>. The claw-free reduction is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/CLAW-FREE.md> and the deduction of both conclusions is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/SIZES.md>.

**Conflicting claims for general graphs.** [Obinna Okechukwu’s 28 December paper](https://hexagonmath.org/pdf/2612.10134v1#page=3) proposes counterexamples at $`(2,k-1)`$ for sufficiently large $`k`$. It identifies a conflict with [Dharmarajan and Ramachandran](https://doi.org/10.1142/S1793830922501336). The [author’s verification notes](https://github.com/obinnaokechukwu/math-results/blob/c02957b103095789683111041fe31bdb44a5724b/results/double-critical-conjecture/README.md) distinguish the double-critical construction from the unchecked source for the explicit negation of Erdős 628. We have not resolved the conflict. Two earlier papers announce double-critical results that would imply both claw-free conclusions. We make no priority claim. For the statements, proof dependencies and limits of verification see <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/CLAW-REVIEW.md>.

## Ordinary antiprismatic graphs

**Theorem.** Let $`G`$ be a finite simple graph whose complement is prismatic, meaning that every vertex outside a triangle has exactly one neighbour on it. For every pair of integers $`s,t\ge2`$ with
```math
\omega(G)\lt \chi(G)=s+t-1,
```
there is a partition $`V(G)=S\cup T`$ with $`\chi(G[S])\ge s`$ and $`\chi(G[T])\ge t`$.

This proves the ordinary antiprismatic case of **Erdős problem 628**. The unrestricted claims are discussed above. See <https://www.erdosproblems.com/628> and Erdős, Problem 2, p. 361, <https://www.renyi.hu/~p_erdos/1968-15.pdf#page=1>.

Peng and Wu proved the non-orientable case for $`\min(s,t)\ge4`$ and identified the remaining orders two and three in Section 9 of <https://doi.org/10.5281/zenodo.25025160>. The theorem covers those orders and all prescribed pairs in the orientable case.

## How the ordinary antiprismatic proof works

In a minimal counterexample, deleting the endpoints of **any** edge must lower the chromatic number by two, even when the smaller prescribed side requires more than two colours. Six edges between two triads then force at least four disjoint triads to survive every such deletion. This excludes the small transversals in the structure theorems. In the remaining ordered decomposition, counting common neighbours across each pair of consecutive triads gives incompatible bounds on the total number of vertices between them.

The proof is at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/PROOF.md>.

## Two earlier extensions

**Clique blowups.** Replace each base vertex by a clique of arbitrary positive size, joining two cliques completely exactly when their base vertices are adjacent. The reduction to double criticality holds for all such blowups of antiprismatic graphs. If the independent triples of the base are pairwise vertex-disjoint, we prove all prescribed splits. The proof includes examples outside the ordinary antiprismatic and quasi-line classes. See <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/WEIGHTED.md>.

**Packing independent triples.** For a claw-free graph of independence number at most three and the stated chromatic gap, assume $`s\le t`$. A set of five vertices meeting every independent triple suffices when $`s=3`$, and seven suffice when $`s=4`$. See the general packing bound at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/PACKING.md>.

## The Schläfli graph with arbitrary multiplicities

Replace each vertex of the Schläfli graph of degree 16 by a clique of any size, including zero. Join two cliques completely when their labels are adjacent and leave them anticomplete otherwise. For the resulting graph $`G`$ we prove

```math
                    \chi(G)=\lceil \chi_f(G)\rceil .
```

The [rounding proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/ROUNDING.md) works for every nonnegative integral demand. It also gives integer decomposition of the stable set polytope. The proof derives eight types of maximal dual vertices by hand and uses the possible sums on individual lines. Earlier computations at ZIB had already enumerated the facets.

If $`2\le s\le t`$ and $`\omega(G)\lt\chi(G)=s+t-1`$, there is a clique of size $`s`$ whose deletion leaves chromatic number at least $`t`$. The [proof of the prescribed splits](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/SPLITS.md) answers the arbitrary-weight case $`s=2`$ in [Peng and Wu’s closing discussion](https://doi.org/10.5281/zenodo.25025160). Their results already give the prescribed partitions for $`s\ge3`$, for unit multiplicities on the support, and for blowups covered by three cliques. See the [independent written checks and prior work](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/ROUNDING-REVIEW.md) for the scope of the advance.

## Verification

The earlier antiprismatic and Schläfli proofs and the new claw-free arguments each received a separate internal mathematical review. There is no Lean proof. The earlier sources, checks and search limits are recorded at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-628-antiprismatic/REVIEW.md>. The research discussion is at <https://github.com/1337isnot1337/solved-conjectures/issues/546>.

**Lean status:** none. The written proofs have separate formalization goals. Each theorem is a statement with a proof placeholder.

[claw-free-tihany](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/claw-free-tihany) · [claw-free-tihany-cliques](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/claw-free-tihany-cliques)

<details>
<summary>Citation</summary>

If you use these results, please cite OpenAI Codex and Cinna Davis, *Erdős–Lovász Tihany splits in claw-free graphs*, 26 December 2026, <https://itsdavis.com/> and <https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-628-antiprismatic>. For a particular argument, please cite the corresponding proof above.

</details>
