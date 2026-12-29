# Lean formalization: planar graphs need fan blowups of order larger than √n

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3799) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

The [written theorem](PROOF.md) is proved in Lean in all three of its forms, without hypotheses from the literature.

## Main theorems

All names are in the namespace `PlanarFanBlowups`, in the [main module](../../lean/Conjectures/PlanarFanBlowups.lean).

- `planar_fan_blowups`: for every real $`c`$ there is $`n_0`$ such that for every $`n\ge n_0`$ some planar graph with $`n`$ vertices is not contained in the $`b`$-blowup of any fan, for any integer $`b\le c\sqrt n`$.
- `planar_bandwidth`: for every real $`c`$ and all large $`n`$ there is a planar graph $`G`$ with $`n`$ vertices such that $`G-X`$ has bandwidth larger than $`c\sqrt n`$ for every set $`X`$ of at most $`c\sqrt n`$ vertices.
- `tendsto_fanNumber`: $`\beta(n)/\sqrt n\to\infty`$, where $`\beta(n)`$ is the least $`b`$ such that every planar graph with $`n`$ vertices is contained in the $`b`$-blowup of a fan. The lemma `fanNumber_spec` shows that such a $`b`$ exists.
- `planar_boundedly_many_centres`: Remark 2 of the written proof. For all $`s`$ and $`c`$ and all large $`n`$ some planar graph with $`n`$ vertices is not contained in the $`b`$-blowup, with $`b\le c\sqrt n`$, of any finite graph that becomes a union of disjoint paths after the deletion of at most $`s`$ vertices.
- `k5_minor_free_fans`: no constant $`c`$ is such that every graph without a $`K_5`$ minor, on any number $`n\ge1`$ of vertices, is contained in the $`b`$-blowup of a fan for some $`b\le c\sqrt n`$.

**Lean excerpt**

```lean
theorem planar_fan_blowups (c : ℝ) : ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ G : SimpleGraph (Fin n),
    IsPlanar G ∧ ¬ KrillMinorClass.IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧
      ¬ KrillMinorClass.IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G ∧
      ∀ p b : ℕ, (b : ℝ) ≤ c * √n → ¬ G.IsContained (blowup (fan p) b)
```

## Definitions

- **Planarity.** `IsPlanar G` says that $`G`$ has a straight-line drawing without crossings: different vertices are different points of the plane, no vertex lies on an edge other than its ends, and two different edges meet at most in a common end. The first two theorems also state that the graph has no $`K_5`$ minor and no $`K_{3,3}`$ minor. So they hold for the definition by excluded minors as well. Both properties are proved for the constructed graphs. The general theorems of Fáry and Wagner are neither used nor proved. The number $`\beta(n)`$ is defined with straight-line drawings.
- **Minors.** `KrillMinorClass.IsMinor` is an existing definition of this repository, with disjoint connected branch sets.
- **Fans and blowups.** `fan p` is the path on $`p`$ vertices with a centre joined to all of them. `blowup H b` replaces each vertex by a clique on $`b`$ vertices and each edge by all edges between the two cliques. Containment is Mathlib's `SimpleGraph.IsContained`, containment as a subgraph.
- **Bandwidth.** `bandwidth G` is the least $`k`$ such that the vertices can be numbered bijectively so that numbers of adjacent vertices differ by at most $`k`$.
- **Unions of disjoint paths.** In Remark 2 this is expressed as containment in a path.

## How the proof differs from the written one

The written proof takes a compact plane set of Vituškin, Ivanov and Mel’nikov from the literature. It then uses Frostman’s lemma and a compactness argument (Lemma 1). The Lean proof uses none of these. It proves a finite statement instead, `exists_small_image`.

For every $`c\ge1`$ and $`\kappa\gt0`$ there is $`L\ge1`$ such that for every $`m\ge1`$ there is a set $`E`$ of $`Lm^2`$ points in an integer square of side $`Lm`$ with two properties. Every square of side $`\rho`$ contains at most $`240\rho m`$ points of $`E`$. Every function to the integers that is $`c`$-Lipschitz for the maximum norm takes at most $`\kappa Lm`$ values on $`E`$.

The set is built in two steps.

1. A pattern of $`N`$ cells in an $`N\times N`$ square contains a tree of long rows and columns. The next tree joins three copies of the previous one by long arms. Take a function that changes little between touching cells. The copy with the middle value is avoided by a connected set that joins the other two copies, and the function comes close to this value there too. So after $`k`$ steps there are $`k+1`$ cells with almost the same value, while a square of side $`\rho`$ still contains at most $`20\rho`$ cells.
2. The pattern is iterated: every cell is replaced by a smaller copy of the whole pattern. In each round the images of $`k`$ cells overlap, so the relative size of the image drops by a fixed factor until it is of order $`c/k`$.

The rest follows the written proof, with other constants. The grid extends beyond the square that contains $`E`$, so the boxes in Lemma 2 are never cut off by the border. The copies of the grid lie in one larger set of grid points, where neighbouring copies may be joined by edges. The pendant vertices are spread evenly over $`E`$.

The proof that there is no $`K_5`$ or $`K_{3,3}`$ minor is not part of the written proof. It uses that every closed walk in the square grid is, modulo two, the boundary of a set of unit squares, and then counts as in Euler’s formula.

## Source files

- [Trees of cells](../../lean/Conjectures/PlanarFanBlowups/Tree.lean): `tree_box`, `tree_multiplicity`, `exists_pattern`.
- [The iterated set](../../lean/Conjectures/PlanarFanBlowups/Cantor.lean): `exists_small_image`.
- [Lemma 2](../../lean/Conjectures/PlanarFanBlowups/Good.lean): `good_lipschitz` for part (a), `card_bad_le` for part (b) with the bound on the bad vertices.
- [Planarity](../../lean/Conjectures/PlanarFanBlowups/Planar.lean): `isPlanar_pendantGrid`.
- [Excluded minors](../../lean/Conjectures/PlanarFanBlowups/Minors.lean): `not_isMinor_completeGraph`, `not_isMinor_completeBipartiteGraph`.
- [Blowups and counting](../../lean/Conjectures/PlanarFanBlowups/Cover.lean): `fanCover_blowup`, `fanCover_bandwidth`, `exists_hard_grid`.

## Scope

- The theorem of Vituškin, Ivanov and Mel’nikov and Lemma 1 are not formalized. They are not needed for the results above.
- The fan and bandwidth forms are each proved directly. For a single graph they are related by `isContained_of_bandwidth` and `exists_bandwidth_le`. If deleting at most $`b`$ vertices leaves bandwidth at most $`b`$, for $`b\ge1`$, then the graph lies in a $`b`$-blowup of a fan. A graph in a $`b`$-blowup of a fan has bandwidth at most $`2b-1`$ after the deletion of at most $`b`$ vertices.
- The upper bound $`\beta(n)=O(\sqrt n\log^2n)`$ from the literature and Remark 1 on pathwidth four are not formalized. No explicit growth rate is stated.
- The question about blowups of outerplanar graphs stays open.

The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
