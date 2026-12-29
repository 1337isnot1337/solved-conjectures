# Lean formalization: blowups of graphs of pathwidth four

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3821) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

[Lean source](../../lean/Conjectures/PathwidthFourBlowups.lean)

The three lemmas and the theorem of the [written proof](PROOF.md) are proved in Lean. No published theorem is assumed. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The last step of the theorem uses a different argument from the written proof, as explained below. All names are in the namespace `PathwidthFourBlowups`.

## The theorem

For every proper minor-closed class $`\mathcal G`$ there is a constant $`c`$ such that every $`n`$-vertex graph in $`\mathcal G`$ is contained in $`H\boxtimes K_m`$ for some graph $`H`$ of pathwidth at most four and some integer $`m\le c\sqrt n`$.

**Lean excerpt**

```lean
theorem pathwidth_four_blowups {𝒢 : ∀ n : ℕ, SimpleGraph (Fin n) → Prop}
    (h𝒢 : IsProperMinorClosed 𝒢) :
    ∃ c : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), 𝒢 n G →
      ∃ (q : ℕ) (H : SimpleGraph (Fin q)) (m : ℕ),
        TreePartitionsPathwidth.pathwidth H ≤ 4 ∧ (m : ℝ) ≤ c * √n ∧
          G.IsContained (NearestNeighbourProducts.strongProduct H (⊤ : SimpleGraph (Fin m)))
```

`exists_blowup` is the same statement for all finite graphs without a $`K_h`$ minor, on any vertex type. `pathwidth_four_blowups_nat` is the theorem with natural numbers $`k=4`$ and $`c`$, as in the question.

## Definitions

- `IsProperMinorClosed 𝒢`: the class is given by its members on the vertex sets $`\{0,\dots,n-1\}`$. It contains every minor of its members, and some finite graph is not in it. Isomorphic graphs are minors of each other, so the class is closed under isomorphism. The graphs without a $`K_h`$ minor form such a class (`isProperMinorClosed_noMinor`). Minors are defined by [branch sets](../../lean/Conjectures/KrillMinorClass/Basic.lean): disjoint connected nonempty sets, with an edge between the sets of adjacent vertices.
- `IsContained` is Mathlib's containment of graphs: an injective map that preserves edges.
- `pathwidth` is the least $`k`$ such that some [path decomposition](../../lean/Conjectures/TreePartitionsPathwidth/Defs.lean) has only bags of at most $`k+1`$ vertices.
- `strongProduct` is the usual [strong product](../../lean/Conjectures/NearestNeighbourProducts/Products.lean).
- `Ordered` describes the partition (1) of the written proof, $`P_0,S_1,P_1,\dots,S_T,P_T`$, by a position for each vertex. The position is $`2j`$ on $`P_j`$ and $`2j+1`$ on $`S_{j+1}`$. No vertex before a separator is adjacent to a vertex after it.

## The lemmas

- `lemma_one` is Lemma 1. The interval $`J`$ enters through its left end and its length. The assumptions are needed only for the interior of $`J`$, and the levels $`\theta_j`$ lie in the interior.
- `lemma_two` is Lemma 2 for every proper minor-closed class. `HasSeparators` states parts (a) to (d) with the constants of the written proof.
- `lemma_three` is Lemma 3. Its hypothesis is that $`C\ge1`$ satisfies the conclusion of Lemma 2 for the class. `HasSweep` states the conclusion, with the bounds $`2C\cdot16^t`$, $`(t+1)D`$ and $`16C\sqrt m`$.
- `not_hasSeparators_subdividedComplete` is Remark 3: for every constant, the conclusion of Lemma 2 fails with $`T=3`$ for all large complete graphs whose edges are subdivided once.

## Where the proof differs

**Lemma 2.** The written proof cites the spreading weights of Kelner, Lee, Price and Teng and the padded partitions of Klein, Plotkin and Rao. Both are proved here for graphs without a $`K_h`$ minor, in the form that is needed: see [`exists_spreading`](../../lean/Conjectures/PathwidthFourBlowups/Spread.lean) and [`exists_padded`](../../lean/Conjectures/PathwidthFourBlowups/Padded.lean). The spreading weights come from a weighted form of the Alon–Seymour–Thomas separator theorem, [`exists_separator_half`](../../lean/Conjectures/PathwidthFourBlowups/Separator.lean), and a duality argument. The separate proof for planar graphs by circle packings is not formalized. The general proof covers planar graphs.

**The last step.** The written proof applies the theorem of Distel, Dujmović, Joret, Micek, Morin and Wood on blowups of fans to each slab. The Lean proof does not use that theorem.

1. `exists_sweep` is Lemma 3 with better exponents. It gives slabs of order $`O(n^{7/8})`$, while the deleted set and the boundaries keep the order $`O(\sqrt n)`$.
2. `exists_fragments` deletes $`O(\sqrt n)`$ vertices from each slab so that every component has at most $`n^{3/4}`$ vertices. It then deletes $`O(\sqrt n)`$ vertices from each of these components so that every component has at most $`\sqrt n`$ vertices.
3. `exists_host` builds $`H`$. It has one vertex for the deleted set, one for each slab, one for each component of a slab and one for each of the smaller components. Intervals on a line show that its pathwidth is at most four.

## Not covered

- Remark 1 is not stated separately. The last step above is an argument of that kind.
- Remark 2, which cites a lower bound for blowups of trees, is not formalized.
