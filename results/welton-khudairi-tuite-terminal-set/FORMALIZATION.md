# Lean formalization of the terminal-set counterexample

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3859) contributed the Lean formalization with Claude Opus 5.6. The written proof is by OpenAI Codex and Cinna Davis.

The module `Conjectures.WeltonKhudairiTuiteTerminalSet` proves the results of the [metric](METRICS.md), [graph](GRAPH.md) and [positive-fraction](ROBUST.md) texts, the consequence for Cartesian squares and the minimality of diameter four stated in the [overview](README.md). No published theorem is taken as a hypothesis. All declarations live in the namespace `WeltonKhudairiTuiteTerminalSet`.

## Definitions

For a distance function `d` and a set `S`:

- `GeneralPosition d S`: no three distinct members $`x,y,z`$ of $`S`$ satisfy $`d(x,z)=d(x,y)+d(y,z)`$.
- `Witnesses d S x`: two distinct members $`y,z`$ of $`S`$ satisfy $`d(x,z)=d(x,y)+d(y,z)`$.
- `IsTerminal d S`: `S` is in general position and witnesses every point outside it.

For graphs `d` is Mathlib's `SimpleGraph.dist`, and for metric spaces it is `dist`. In a connected graph `generalPosition_iff` and `witnesses_iff` identify the first two notions with the descriptions by shortest paths. The theorem `isTerminal_iff` shows that `IsTerminal` is the definition in the source: a maximal set in general position such that each vertex outside it is the first vertex of a shortest path containing two members of the set.

## Main theorems

- `exists_metric_no_terminal`: some finite metric space with distances $`2,3,4`$ between distinct points has no terminal set.
- `transfer_metric`: for every finite metric space $`M`$ with these distances there is a finite connected graph with all distances at most four. Every set $`S`$ in general position in it admits an isometric copy of $`M`$ such that all witnesses from $`S`$ for points of the copy outside $`S`$ lie in the copy. If $`S`$ is terminal, its restriction to the copy is terminal in $`M`$.
- `exists_graph_no_terminal`: some finite connected graph of diameter four has no terminal set.
- `exists_graph_no_terminal_of_large`: such a graph exists for every sufficiently large number of vertices.
- `terminal_set_conjecture_false`: the negation of the conjecture for connected graphs, hence for all graphs, in terms of maximal sets and shortest paths.
- `positive_fraction_unwitnessed`: there is $`\varepsilon\gt 0`$ such that for every sufficiently large $`N`$ some connected graph with $`N`$ vertices and diameter four has the following property. Every set in general position leaves at least $`\varepsilon N`$ vertices outside it unwitnessed. `positive_fraction_no_shortest_path` states this in terms of shortest paths.
- `exists_isTerminal_of_diam_le_three`: every finite connected graph of diameter at most three has a terminal set. The written text cites Theorems 4 and 5 of the source for diameters two and three. Here they are proved. `isTerminal_univ_top` is the remark on complete graphs. Hence a finite connected graph without a terminal set has diameter at least four (`four_le_diam_of_no_terminal`).
- `exists_square_no_layer`: for some finite connected graph $`G`$ of diameter four, no maximal set in general position of the Cartesian square of $`G`$ lies in a single layer of either kind. The general statement `no_maximal_in_layer` applies to every connected $`G`$ with at least two vertices and no terminal set.
- `maximal_layer_iff`: for connected graphs $`G,H`$ with at least two vertices each, the copy of $`S`$ in a layer $`G\times\{b\}`$ is a maximal set in general position of the product exactly when $`S`$ is terminal in $`G`$.

**Lean excerpt**

```lean
theorem exists_metric_no_terminal : ∃ (M : Type) (_ : Fintype M) (_ : MetricSpace M),
    (∀ x y : M, x ≠ y → dist x y = 2 ∨ dist x y = 3 ∨ dist x y = 4) ∧
      ∀ S : Set M, ¬ IsTerminal (dist : M → M → ℝ) S

theorem exists_graph_no_terminal : ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.Connected ∧ G.diam = 4 ∧
    ∀ S : Set (Fin N), ¬ IsTerminal G.dist S

theorem positive_fraction_unwitnessed : ∃ ε : ℝ, 0 < ε ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∃ G : SimpleGraph (Fin N), G.Connected ∧ G.diam = 4 ∧
      ∀ S : Set (Fin N), GeneralPosition G.dist S →
        ε * N ≤ ({x | x ∉ S ∧ ¬ Witnesses G.dist S x} : Set (Fin N)).ncard

theorem exists_square_no_layer : ∃ (N : ℕ) (G : SimpleGraph (Fin N)), G.Connected ∧ G.diam = 4 ∧
    ∀ S : Set (Fin N × Fin N), Maximal (GeneralPosition (G □ G).dist) S →
      ∀ a, ¬ (∀ x ∈ S, x.2 = a) ∧ ¬ (∀ x ∈ S, x.1 = a)
```

## Differences from the written proof

**No extension theorem.** The written metric argument uses the theorem of Siniora and Solecki on extending partial automorphisms. The formal proof does not state or use it. It keeps the small configurations (`exists_pattern`) and replaces the closing step by two explicit finite structures.

1. A point of `base` is an index among eighteen together with a residue modulo three for every index. Points with the same index have no colour. The colour of any other pair is the sum of two residues, each taken from one point at the index of the other. Every colouring of a complete set with at most seventeen points is realized by a further point (`base_extend`).
2. Call a finite set good if all its subsets in general position are admissible. A point of `lift` is a point of `base` with one of $`|I|-1`$ possible numbers for every finite set $`I`$ of at least two base points. Two points lose their colour if they have the same number at some set that contains both base points and is not good. By the pigeonhole principle every complete set in `lift` lies over a good set. The additional point of an admissible set still exists, since at most $`|I|-2`$ numbers are excluded at each $`I`$ (`lift_unwitnessed`).

The forest condition is stated by counting: every nonempty subset with $`k`$ points has at most $`k-1`$ red pairs. Uncoloured pairs are closed as in the text, with one additional point for each ordered pair rather than each unordered pair.

**The auxiliary graph.** The written proof takes a random graph on the unordered index pairs. Here the vertices are ordered index pairs, with equal entries allowed, in five layers. The graph is the lexicographic product of a five-cycle with a graph that has no large clique or independent set. The five-cycle gives diameter two and the incidence property. The only further ingredient is the counting bound of Erdős, which is proved here (`exists_ramsey`, `exists_small_clusters`).

**Supports.** A copy is described by an injection from a fixed type of slots into the block indices. Slots for meeting the given supports are reserved in advance, the supports need not have equal size, and some neighbour vertices are allocated without being used. The constants in the order formula therefore differ from those in the text. As there, $`\varepsilon=1/(2A)`$, where $`A`$ is the number of vertices added by one further copy for every choice.

The finite checks in `check_transfer.py` are not part of the formalization. No bound on the least order of a counterexample is claimed.

## Files

| File | Content |
| --- | --- |
| [Main module](../../lean/Conjectures/WeltonKhudairiTuiteTerminalSet.lean) | Final theorems |
| [Basic](../../lean/Conjectures/WeltonKhudairiTuiteTerminalSet/Basic.lean) | Definitions, shortest paths, diameter at most three, Cartesian products |
| [Metrics](../../lean/Conjectures/WeltonKhudairiTuiteTerminalSet/Metrics.lean) | The metric without a terminal set |
| [Ramsey](../../lean/Conjectures/WeltonKhudairiTuiteTerminalSet/Ramsey.lean) | The graph with small unions of cliques |
| [Graph](../../lean/Conjectures/WeltonKhudairiTuiteTerminalSet/Graph.lean) | The construction and its distances |
| [Transfer](../../lean/Conjectures/WeltonKhudairiTuiteTerminalSet/Transfer.lean) | Choice of a copy and exclusion of outside witnesses |

The theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
