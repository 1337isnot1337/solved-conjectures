# Lean formalization of the graph packing theorems

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3839) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The module covers every theorem of the [mixed theorem paper](PROOF.md) and of the [square theorem paper](SQUARE.md). No cited theorem is assumed. All names below are in the namespace `ZakGraphPacking`.

[Lean source](../../lean/Conjectures/ZakGraphPacking.lean)

## Definitions

- `Packs G H` says that some bijection of the vertices sends every edge of $`G`$ to a non-edge of $`H`$. The two graphs may have different vertex types.
- `StarCliques G s q` says that some vertex $`v`$ has degree $`n-s`$, every neighbor of $`v`$ has $`v`$ as its only neighbor, and the $`s-1`$ other vertices form disjoint cliques of order $`q`$. This is a star on $`n-s+1`$ vertices together with $`(s-1)/q`$ cliques.
- `SizeExc G H` is the exceptional pair of the size theorem. In $`G`$ there are three independent centers, every other vertex is joined to exactly two of them, and there are no further edges. In $`H`$ there are two independent centers, every other vertex is joined to exactly one of them, and there are no further edges. Opposite centers have degree sum at least $`n`$.
- `IsPP G H P` says that the finite set of pairs `P` is a partial packing.

Below, $`M`$ is the larger maximum degree of $`G`$ and $`H`$, both of order $`n`$. "For large $`n`$" means that a threshold exists, depending only on the constants fixed before it. No numerical threshold is given.

## The mixed theorem paper

- `mixed_theorem`: for large $`n`$, if $`M\le n-2`$ and $`e(G)+e(H)+M\le3n-6`$, then the graphs fail to pack if and only if each is a triangle and a star on $`n-3`$ vertices.
- `zak_large_order`: for large $`n`$, the bounds $`M\le n-2`$ and $`e(G)+e(H)+M\le3n-7`$ suffice for packing.
- `mixed_sharp`: at every order $`n\ge8`$ some nonpacking pair has $`M\le n-2`$ and $`e(G)+e(H)+M=3n-6`$. `mixed_exception_card` gives $`n-1`$ edges for each graph of the exceptional pair and $`M=n-4`$.
- `order_twelve_counterexample`: four disjoint triangles and a clique of order five with seven isolated vertices do not pack, although $`M\le n-2`$ and $`e(G)+e(H)+M=3n-10`$ at $`n=12`$. This is the known example of Győri, Kostochka, McConvey and Yager.
- `extend_bounded`: the auxiliary assertion of Section 1. For every bound on the number of pairs and all large $`n`$, a partial packing extends to a packing when both graphs have at most $`3n`$ edges and every unpaired vertex has degree at most $`n/10^7`$ and weight at most $`n/100`$. The general form `extend` also allows a small linear number of pairs, a few heavier vertices, and a set of forbidden assignments.
- `size_theorem`: fix $`0\lt\gamma\lt1`$. For large $`n`$, if $`M\le(1-\gamma)n`$ and $`e(G)+e(H)\le3n-8`$, then the graphs fail to pack if and only if they form a `SizeExc` pair in one of the two orders.
- `size_theorem_suffices`: under the same degree bound, $`e(G)+e(H)\le3n-9`$ suffices for large $`n`$.
- `size_theorem_sharp`: for every $`\gamma\le1/3`$ and every $`n\ge30`$ there is a `SizeExc` pair with $`M\le(1-\gamma)n`$ and exactly $`3n-8`$ edges, and it does not pack.

**Lean excerpt**

```lean
theorem mixed_theorem :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (n : ℕ), N ≤ n → Fintype.card α = n → Fintype.card β = n →
      max G.maxDegree H.maxDegree + 2 ≤ n →
      G.edgeFinset.card + H.edgeFinset.card + max G.maxDegree H.maxDegree + 6 ≤ 3 * n →
      (¬ Packs G H ↔ StarCliques G 4 3 ∧ StarCliques H 4 3)
```

## The square theorem paper

- `square_theorem`: fix $`\varepsilon\gt0`$. For large $`n`$, if $`M=n-s\le n-2`$, $`e(G)+e(H)\le(3-\varepsilon)n`$ and the graphs do not pack, then the bound below holds. Equality holds if and only if $`s=m^2`$ for an integer $`m\ge2`$ and each graph is a star on $`n-s+1`$ vertices with disjoint cliques of order $`m+1`$ on the other $`s-1=(m-1)(m+1)`$ vertices.

```math
e(G)+e(H)\ge 2(n-s)+(s-1)\sqrt{s}
```

- `square_equality_iff`: in the same range, a pair fails to pack and attains the bound if and only if it is one of these pairs.
- `not_packs_starCliques`: for $`s=m^2`$ with $`m\ge1`$ and $`2s\le n`$, two graphs of this form do not pack. `exists_starCliques` constructs graphs of this form.
- `first_extension`: a partial packing extends whenever the number of its pairs plus $`e(G)+e(H)+1`$ is less than $`n`$. This contains the first extension fact.
- `second_extension`: fix $`0\lt\gamma\le1`$. There is $`\eta\gt0`$ such that for large $`n`$ the following holds. If both graphs have at most $`3n`$ edges and maximum degree at most $`(1-\gamma)n`$, and $`e(G)\le(1-\gamma)n`$, then they pack while avoiding any prescribed $`Y\times X`$ with at most $`\eta n`$ vertices in $`Y`$ and at most $`(1-\gamma)n`$ in $`X`$.
- `self_packing`: for large $`n`$, a graph $`F`$ with $`e(F)+\Delta(F)\le2n-6`$ fails to pack with itself if and only if it is two disjoint copies of $`K_4`$ and a star on $`n-8`$ vertices.
- `self_packing_suffices`: for large $`n`$, the bound $`e(F)+\Delta(F)\le2n-7`$ suffices.

## Differences from the written proofs

- The written proofs cite the Bollobás–Eldridge size theorem at orders at least ten. The module proves the form that is needed, `bollobas_eldridge_large`: for large $`n`$, the bounds $`M\le n-2`$ and $`e(G)+e(H)\le2n-3`$ suffice.
- The size theorem and the case of self-packing with maximum degree bounded away from the order use limits along an ultrafilter instead of diagonal subsequences. The near-universal case and the square theorem use explicit inequalities instead of sequences. The expected values over random bijections are replaced by averages over completions or by exchange arguments.
- The lower bound on the independence number is proved through its counting form `turan`, with its equality case.

The other background statements about earlier work are not formalized: the constant $`418275`$ and the counterexamples to self-packing at orders eleven and fourteen.
