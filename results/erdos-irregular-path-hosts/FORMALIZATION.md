# Lean formalization of the path irregular host theorems

[Lean source](../../lean/Conjectures/ErdosIrregularPathHosts.lean). The namespace is `ErdosIrregularPathHosts`. The module formalizes the theorems of the written proof (`PROOF.md` in this folder). It checks under Lean 4.35.0 and Mathlib 4.35.0, and the declarations named below depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Attribution

The question is Problem 3 of Alavi, Boals, Chartrand, Oellermann and Erdős, *K-Path Irregular Graphs* (1988). The case $`k=2`$, including the two-row construction formalized here, is Theorem 1 of Alavi, Chartrand, Chung, Erdős, Graham and Oellermann, *Highly Irregular Graphs* (1987). The tree construction for even $`k\ge4`$ and the bounds of Sections 5 and 6 are from the written result by OpenAI Codex and Cinna Davis.

## Definitions

Graphs are Mathlib `SimpleGraph`s and induced embeddings are graph embeddings `G ↪g H`. A path is a walk with no repeated vertex, so chords are allowed. Degrees are counted in the host.

- `EndsDiffer H k`: the two ends of every path of exactly $`k`$ edges have different degrees.
- `IsPathIrregular H k`: $`k\ge1`$, $`H`$ is connected and `EndsDiffer H k`.

A host with no path of $`k`$ edges satisfies `EndsDiffer H k` trivially (`endsDiffer_of_card_le`). The theorems are not made trivial by this: the host contains the arbitrary graph $`G`$, a clique on $`k+1`$ vertices has a bad path (`clique_not_endsDiffer`), and `even_induced_host_nonvacuous` gives even hosts that contain a path of $`k`$ edges.

- `InS t L`: $`L=2t`$, or $`L`$ is odd and $`L\le 3t-2`$.
- `cone G`: the graph $`G`$ with one added vertex joined to all others.
- `host B deg`: the base graph $`B`$ with a rooted tree at each vertex, where `deg` prescribes the degrees. A tree vertex is a base vertex together with the list of child indices leading to it.
- `deg2 t N ord`: the degrees of Section 2. `Fresh t N B ord` says that the other degrees exceed $`2N`$ and are not repeated. The theorems hold for every such choice. The written rule of taking the next unused integer is such a choice, although that rule itself is not defined in Lean; `freshOrd` is an explicit instance.
- `deg6 t N`: the degrees of Section 6.

## Statements

The main theorem, for every even length:

**Lean excerpt**

```lean
theorem even_induced_host (k : ℕ) (hk : 2 ≤ k) (he : Even k) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      Nonempty (SimpleGraph.Embedding G H) ∧ IsPathIrregular H k
```

One host for several lengths, for $`t\ge2`$:

**Lean excerpt**

```lean
theorem simultaneous_induced_host (t : ℕ) (ht : 2 ≤ t) (n : ℕ) (G : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (H : SimpleGraph (Fin m)),
      Nonempty (SimpleGraph.Embedding G H) ∧ IsPathIrregular H (2 * t) ∧
      ∀ k : ℕ, Odd k → k ≤ 3 * t - 2 → IsPathIrregular H k
```

These two have the same statements as the goals in the mission files under `integrations/prove2me/missions/erdos-path-irregular-even-host`.

Sections 2 and 3:

- `tree_endsDiffer`: for $`t\ge2`$, any base graph $`B`$, any admissible `ord` and any $`L\ge1`$ in $`S_t`$, the tree host has `EndsDiffer` at $`L`$. Connectivity is `host_connected`, the prescribed degrees are `ncard_neighborSet`, and the depth bound $`Nt`$ is `depth_lt`.
- `connected_host`: if $`G`$ is connected it can be the base. One host then preserves distances between vertices of $`G`$, every path between two of them stays in $`G`$, every edge with an end outside $`G`$ is a bridge, $`\lvert E(H)\rvert+\lvert V(G)\rvert=\lvert E(G)\rvert+\lvert V(H)\rvert`$, and `EndsDiffer` holds for every $`L\ge1`$ in $`S_t`$. The general forms are `host_structure` and `card_edgeSet_host`.

Section 4:

- `two_row_host`: for $`n\ge2`$ the two-row graph contains $`G`$ as an induced subgraph, is $`2`$-path irregular and has $`4n-4`$ vertices. Its degrees are computed in `twoRow_degree_column` and `twoRow_degree_added`, with columns numbered from $`0`$.
- `two_path_induced_host`: the case $`k=2`$ for every $`n`$. `endsDiffer_two_iff` is the reformulation through distinct neighbor degrees.

Section 5:

- `clique_leaves`: for $`t\ge2`$, $`L\ge1`$ outside $`S_t`$ and a clique base on $`N\ge L+2`$ vertices, two different vertices of degree $`1`$ are joined by a path of length $`L`$.
- `guaranteed_lengths`: for $`t\ge2`$ and $`L\ge1`$, `EndsDiffer` holds at $`L`$ over every `cone G` with every admissible `ord` exactly when $`L\in S_t`$.

Section 6, with $`N=n+1`$, $`D=tN+(N-1)(tN+2t)`$ (`bound6 t N`) and $`t\ge2`$:

- `bounded_host`: there is a host for length $`2t`$ and every odd length at most $`2t-1`$, with all degrees at most $`D`$ and at most $`N\sum_{j\lt Nt}D^j`$ vertices.
- `order_bound_le_pow`: for $`N\ge2`$ that expression is at most $`N^{(t+4)Nt}`$. This makes the written $`N^{O_t(N)}`$ explicit.
- `bounded_host_fails`: for $`t\ge3`$, over `cone` of $`K_2`$ the degrees of Section 6 give two vertices of equal degree joined by a path of length $`2t+1`$, a length in $`S_t`$. This is the example at the end of `REVIEW.md`.

## Differences from the written proof

- Base vertices and columns are numbered from $`0`$.
- In Section 6 the written proof gives integers to the children of $`w`$ that lead to the group. The Lean definition gives the $`c`$-th smallest allowed integer to the $`c`$-th child, whether or not it leads there. The exclusions and the bound $`D`$ are unchanged.
- The path arguments use the lemmas `tree_path` and `cross_path`, obtained by following a path upward from a vertex. The inequalities are the written ones, although the intermediate bounds $`2t+2`$ and $`3t`$ of Section 3 are not stated separately.

## Not covered

Results that the written pages only cite are not formalized: the odd-length results of the 1988 paper, its Proposition 2 on imposing lengths $`2`$ and $`4`$ together, and the related work listed in `REVIEW.md`. Neither are the introductory three-vertex path example, the remarks in `REVIEW.md` on the four-vertex path at $`n=2`$ and on adding leaves, the one-vertex order of the host when $`n\le1`$, or the source and literature checks.
