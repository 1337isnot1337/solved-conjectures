# Lean formalization of the density theorem for augmented graphs

The Lean development proves the Theorem of [PROOF.md](PROOF.md) in full. For all $`n\ge r\ge2`$ it constructs the $`r`$-uniform hypergraph with bipartite links. For every finite graph $`F`$ of chromatic number three and every $`r\ge2`$ it proves

```math
\frac{1}{728r}\le\pi(F^{(r)})\le\frac1r ,
```

where the density $`\pi(F^{(r)})`$ is a limit in the number of vertices, and this limit is shown to exist. No step of the written proof is assumed as a hypothesis. The facts that Section 6 recalls are proved too.

There are two modules.

- [`TuranAugmentedPentagon`](../../lean/Conjectures/TuranAugmentedPentagon.lean) covers Sections 1 to 5: the construction, its links and its number of edges.
- [`TuranAugmentedPentagonDensity`](../../lean/Conjectures/TuranAugmentedPentagonDensity.lean) defines $`F^{(r)}`$ as a hypergraph, deduces the lower bound for the density from the construction, and proves the upper bound of Section 6.

## Main statements

The density theorem is in the second module.

**Lean excerpt**

```lean
theorem TuranAugmentedPentagonDensity.augmented_density_bounds {W : Type*} [Fintype W]
    (F : SimpleGraph W) (hF : F.chromaticNumber = 3) (r : ℕ) (hr : 2 ≤ r) :
    Tendsto (fun n : ℕ => (ex r (augmentation F r) n : ℝ) / (n.choose r : ℝ)) atTop
      (𝓝 (turanDensity r (augmentation F r))) ∧
    1 / (728 * (r : ℝ)) ≤ turanDensity r (augmentation F r) ∧
    turanDensity r (augmentation F r) ≤ 1 / (r : ℝ)
```

The same namespace contains the following theorems.

- `augmented_density_lower` proves the lower bound for every finite $`F`$ that is not 2-colorable.
- `augmented_density_upper` proves the upper bound for every finite 3-colorable $`F`$.
- `augmented_pentagon_density_bounds` is the main statement for the five-cycle, `SimpleGraph.cycleGraph 5`.
- `augmented_density_isTheta` states that for a fixed finite $`F`$ of chromatic number three the density has order $`1/r`$ as $`r\to\infty`$. `augmented_pentagon_density_isTheta` is the case of the five-cycle, the order asked for in [Pikhurko, Yang and Zhu, Open Problem 6.1](https://arxiv.org/pdf/2610.11757v2#page=23).

The construction is in the first module.

**Lean excerpt**

```lean
theorem TuranAugmentedPentagon.exists_bipartite_links (n r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ Hs : Finset (Finset (Fin n)), (∀ E ∈ Hs, E.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r - 2 → (link Hs S).Colorable 2) ∧
      n.choose r ≤ 728 * r * Hs.card

theorem TuranAugmentedPentagon.main_theorem (n r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ Hs : Finset (Finset (Fin n)), (∀ E ∈ Hs, E.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r - 2 → (link Hs S).Colorable 2) ∧
      (∀ (W : Type*) (F : SimpleGraph W), ¬ F.Colorable 2 → ¬ ContainsAugmentation Hs r F) ∧
      (n.choose r : ℚ) / (728 * r) ≤ Hs.card
```

In words, for all $`n\ge r\ge2`$ there is an $`r`$-uniform hypergraph on $`n`$ vertices with at least $`\binom nr/(728r)`$ edges, all of whose links of $`(r-2)`$-sets are bipartite. `main_theorem` adds the remark from Section 5 that the same hypergraph contains no $`F^{(r)}`$ for any non-bipartite $`F`$.

For all the theorems named above, `#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

- A hypergraph is a `Finset` of finite vertex sets, its edges. The $`r`$-uniform hypergraphs on $`n`$ vertices have the vertex set `Fin n`, and each edge has exactly $`r`$ elements.
- `augmentation F r` is the edge set of $`F^{(r)}`$ on the vertex type `W ⊕ Fin (r - 2)`. Each edge of $`F`$ is enlarged by all $`r-2`$ stem vertices. `augmentation_sized` checks that it is $`r`$-uniform for $`r\ge2`$.
- `Contains`, `IsFree`, `ex` and `turanDensity` come from [`TuranGrowingFacets`](../../lean/Conjectures/TuranGrowingFacets.lean). `Contains H Hs` means that an injection of vertices maps every edge of `H` to an edge of `Hs`. `ex r H n` is the largest number of edges of an $`r`$-uniform hypergraph on `Fin n` without a copy of `H`. `turanDensity r H` is the limit of `ex r H n` divided by $`\binom nr`$. That module proves for every `H` that the limit exists, by deleting one vertex and averaging.
- `link Hs S` is the `SimpleGraph` on `Fin n` in which $`x\sim y`$ when $`x\ne y`$, both lie outside $`S`$, and $`S\cup\{x,y\}`$ is an edge of `Hs`. Mathlib's `Colorable 2` is bipartiteness.
- `ContainsAugmentation Hs r F` says that $`F^{(r)}`$ embeds in `Hs`: an injective map sends the vertices of $`F`$ and $`r-2`$ stem vertices into `Fin n`, and each edge of $`F`$ together with the stem goes to an edge of `Hs`. `contains_augmentation_iff` proves that this is the same as `Contains (augmentation F r) Hs`.

## What the development proves

- **Section 2, the ordered-set lemma.** `chain`, `col` and `col_ne` give the coloring $`b_g(x)+u_g`$ in closed form. Positions in an ordered set are ranks (`rk`), and condition (1) is `Alternates`.
- **Section 3, the tests.** `binPart`, `load`, `N`, `testVerts`, `transversals`, `Pass`, `digit` and `G` are the bins, their loads, the levels $`N_j(E)`$, the tested pairs, the transversals in the sums (2), the passing tests, the least passing index $`d_p(E)`$ and $`G(E)=\sum p!\,d_p(E)`$. `fact_digits_lt` proves $`\sum_{1\le p\lt t}p!\,d_p\lt t!`$ for $`0\le d_p\le p`$, the consequence of (3) that the argument uses, and `fact_digits_inj` proves that the digits are unique. `transversal_sum_split` writes the test sum inside one bin as $`B_p(x_{i,p})+B_p(x_{i,p+1})`$.
- **Section 4, the checksum.** `H`, `Bstar`, `R`, `Lft`, `M`, `mid`, `V` and `checksum` are defined as in the written proof. `H_insert` is equation (4), `V_insert_bounds` places each increment in its interval, and `separation` shows that two extensions of an $`(r-1)`$-set that meet the caps and have equal checksum use the same bin.
- **Section 5, the links.** `link_colorable` proves that every residue class `family f β r c` of eligible $`r`$-sets has bipartite links of $`(r-2)`$-sets, for every assignment $`\beta`$ to $`q\le16r`$ bins and every bit table $`f`$. Neighbors of a vertex lie in one bin (`link_nbrs_same_bin`). Edges inside a bin are colored by Section 2 once the digits are shown to be fixed (`link_bin_coloring`).
- **Section 5, the count.** The probabilistic argument is an exact count over the finite space of all bin assignments `Fin n → Fin (4 * r)` and all bit tables. For each $`r`$-set, `caps_count` uses Markov's inequality and a union bound to show that at least $`3/4`$ of the assignments meet the caps, and `tests_count` shows that for each assignment at least $`1/2`$ of the bit tables pass every required test. The second count uses `card_fail_mul`: if $`N_{p+1}(E)`$ is nonempty, exactly a fraction $`2^{-(p+1)}`$ of the tables fail at position $`p`$, because the $`p+1`$ parities there are equidistributed. `M_le` proves $`M\le273r`$. Averaging and the pigeonhole principle over the $`M`$ residues then give $`\binom nr\le 728r\,e`$ for the number $`e`$ of edges in some residue class.
- **Section 5, the lower bound for the density.** `augmented_density_lower` applies the construction at every $`n\ge r`$ and passes to the limit.
- **Section 6, products in dense sets.** `exists_box` proves that for all $`m`$, $`d`$ and $`\delta\gt0`$ and all sufficiently large $`n`$, every set of at least $`\delta n^d`$ points of $`[n]^d`$ contains a product of $`d`$ sets of size $`m`$. The proof is by induction on $`d`$, and `exists_common_coordinates` is the step that removes one coordinate.
- **Section 6, triangles in links.** The box lemma is used for $`d=3`$. `containsAugmentation_of_box` embeds $`F^{(r)}`$ with stem $`S`$, for a 3-colorable $`F`$, when the ordered triangles in the link of $`S`$ contain a product of three sets of $`\lvert V(F)\rvert`$ vertices. So in a hypergraph without $`F^{(r)}`$ on sufficiently many vertices, the link of every $`(r-2)`$-set has fewer than $`\delta n^3`$ ordered triangles (`card_linkTriangles_lt`).
- **Section 6, the count.** `sum_card_completions` and `sum_card_removals` are $`\sum_D d_D=re`$ and $`\sum_U m_U=(n-r)e`$. `sum_card_offDiag` counts the ordered pairs of distinct edges with $`r-1`$ common vertices by their intersection and by their union. `sum_card_distinctTriples` shows that the ordered triples of distinct edges in a common $`(r+1)`$-set are as many as the ordered triangles in the links of all $`(r-2)`$-sets. Call this number $`T`$. With `two_mul_card_offDiag_le` and the Cauchy–Schwarz inequality these facts give `counting_inequality`, which is $`2(re)^2\le\binom n{r-1}(2ne+T)`$.
- **Section 6, the limit.** Fix $`\delta\gt0`$. In a hypergraph without $`F^{(r)}`$ on sufficiently many vertices, `card_linkTriangles_lt` gives $`T\le\binom n{r-2}\delta n^3`$. `density_inequality` divides the inequality of `counting_inequality`, with this bound in place of $`T`$, by $`\binom nr^2`$. `augmented_density_upper` combines these facts, lets $`n\to\infty`$ for fixed $`\delta`$ and then chooses $`\delta`$ small.

## Modeling choices

- The independent bits $`f_{p,I,a}(z)`$ are indexed by $`(p,a,Z)`$, where $`Z\subseteq`$ `Fin n` is the set of vertices that $`z`$ selects. Bins are disjoint, so $`Z`$ determines both $`z`$ and $`I`$. Different entries of one table therefore remain different, independent coordinates. The finite space of bit tables is `Fin r × Fin r × Finset (Fin n) → ZMod 2`.
- The caps are imposed for $`1\le j\le r`$. The level-zero cap $`q\le16r`$ holds automatically and is the hypothesis `hq` of the deterministic part.
- The checksum is the representative of (5) in $`\{0,\ldots,M-1\}`$, computed as an integer remainder.
- $`d_D`$ and $`m_U`$ are counted through vertices. `completions Hs D` is the set of vertices outside $`D`$ that complete $`D`$ to an edge, and `removals Hs U` is the set of vertices of $`U`$ whose removal leaves an edge. The sums over $`D`$, $`U`$ and $`S`$ in the four `sum_card_...` lemmas named above run over all vertex sets. In an $`r`$-uniform hypergraph only the sizes $`r-1`$, $`r+1`$ and $`r-2`$ contribute.
- Pairs, triples and triangles are ordered, so $`m(m-1)(m-2)`$ takes the place of $`6\binom m3`$. The error terms $`o(n^{r+1})`$ are replaced by an explicit $`\delta`$.

The proof of the box lemma differs from the one in Section 6. The written proof chooses a random $`m`$-subset of the last coordinates and looks at the prefixes with many extensions. The Lean proof counts the $`m`$-tuples of last coordinates over all prefixes with the power mean inequality and discards the tuples with a repetition.

## Scope

- The development does not determine the leading constant of the density. The written proof leaves it open as well.
- The [finite checks](verify_checksum.py) and the comparison with earlier results in [REVIEW.md](REVIEW.md) are not part of the Lean development.
