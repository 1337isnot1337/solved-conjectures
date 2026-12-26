# Lean formalization: the one-vertex interval (partial)

**Status: partial.** The Lean file covers one component of [Section 1 of the general results](PROOF.md#1-a-one-vertex-interval-for-the-linear-coefficient): the Mycielskian facts and the bound $`h(r-2)\le g(r)\le h(r-2)+1`$. It does not formalize the six-color threshold or anything else on the [landing page](README.md) beyond this.

Source: [`Erdos1011Mycielskian.lean`](../../lean/Conjectures/Erdos1011Mycielskian.lean). All declarations are in the namespace `Erdos1011Mycielskian`.

## Definitions

- `mycielskian G` has vertices `V ⊕ V ⊕ Unit` (originals, shadows, apex). Originals keep the edges of `G`, each shadow is joined to the original neighbours of its original, and the apex is joined exactly to the shadows.
- `tau G` is the least size of a finite vertex set whose removal leaves a 2-colorable induced graph.
- `h k` is the least $`n`$ such that some triangle-free graph on `Fin n` has chromatic number at least $`k`$.
- `g r` is the least value of `tau G` over triangle-free graphs on any `Fin n` with chromatic number at least $`r`$.

Triangle-free is `CliqueFree 3`. The theorems `h_spec`, `g_spec` and `tau_spec` show that the three minima are attained (`tau_spec` for finite vertex types). The theorems `h_le_card` and `g_le_tau` show that restricting to the vertex types `Fin n` loses no finite graph.

## Theorems

**Lean excerpt**

```lean
theorem mycielskian_cliqueFree_three (G : SimpleGraph V) (hG : G.CliqueFree 3) :
    (mycielskian G).CliqueFree 3

theorem mycielskian_colorable_succ_iff (G : SimpleGraph V) (k : ℕ) :
    (mycielskian G).Colorable (k + 1) ↔ G.Colorable k

theorem mycielskian_chromaticNumber (G : SimpleGraph V) :
    (mycielskian G).chromaticNumber = G.chromaticNumber + 1

theorem g_mem_interval (r : ℕ) (hr : 3 ≤ r) : h (r - 2) ≤ g r ∧ g r ≤ h (r - 2) + 1
```

The three Mycielskian theorems hold for every vertex type, with the chromatic number taken in `ℕ∞`.

Supporting statements:

- `colorable_add_two`: if `G[S]` is $`k`$-colorable and the graph on the complement of `S` is bipartite, then `G` is $`(k+2)`$-colorable.
- `h_le_card_of_colorable`: for $`r\ge3`$, every bipartizing deletion set of a triangle-free graph with chromatic number at least $`r`$ has at least $`h(r-2)`$ vertices.
- `exists_deletion_mycielskian_twice`: in $`\mu(\mu(H))`$ with $`H`$ finite, deleting the original vertices of $`H`$ and the first apex, $`\lvert V(H)\rvert+1`$ vertices in all, leaves a bipartite graph.
- `g_le_h_add_one`: the upper bound, valid already for $`r\ge2`$.
- `h_le_two_pow_sub_one`: $`h(k)\le 2^k-1`$, by iterating the Mycielskian from the empty graph.

## Not covered

- The edge-count bound $`M_r(n)\ge T(n-d)+9e(H)-2h^2+2h\ge T(n-d)-2h^2`$ for $`n\ge5d`$, also stated in Section 1.
- The part sizes $`h+1`$ and $`2h+1`$ of the bipartite remainder are not stated as a theorem.
- Sections 2 onward of the general results, and all other notes and computations for this problem.
- No numerical value of $`h`$ or $`g`$ is proved here. In particular $`g(6)=12`$ is not formalized.

## Prior formalizations

The Mycielskian facts are classical, and a public Lean formalization of them exists in [jtraverso/mycielski](https://github.com/jtraverso/mycielski). The file here is written independently on Mathlib's `SimpleGraph` and does not use that code. The pinned Mathlib has no Mycielskian. A search found no public Lean statement of the interval for $`g(r)`$.

## Build

From `lean/`:

```bash
lake build Conjectures.Erdos1011Mycielskian
```

The main theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
