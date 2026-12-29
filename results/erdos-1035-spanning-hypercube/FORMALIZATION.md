# Lean proof of the spanning hypercube theorem

The positive answer to [Erdős 1035](https://www.erdosproblems.com/1035) is proved in full, for every dimension and with no assumed external theorem.

- `spanning_hypercube`: there is one constant $`c\gt 0`$ such that, for every $`d`$, every graph on $`2^d`$ vertices with minimum degree greater than $`(1-c)2^d`$ contains the $`d`$-dimensional hypercube. The two graphs have the same number of vertices, so the copy is spanning.
- `large_placements`: there are $`N`$ and $`\eta\gt 0`$ such that, for $`n\ge N`$, the bipartite form holds for every relation between two sets of $`2^n`$ points in which each point misses at most $`\eta 2^n`$ points on the other side.

**Lean excerpt**

```lean
def cube (d : ℕ) : SimpleGraph (Fin d → Bool) where
  Adj x y := hammingDist x y = 1

theorem spanning_hypercube : ∃ c : ℝ, 0 < c ∧ ∀ (d : ℕ) (V : Type*) [Fintype V],
    Fintype.card V = 2 ^ d → ∀ G : SimpleGraph V, (1 - c) * 2 ^ d < (G.minDegree : ℝ) →
      (cube d).IsContained G
```

The excerpt leaves out the proofs that `cube` is symmetric and loopless. `IsContained` is Mathlib’s relation for an injective map that preserves edges.

## Credit

The argument is the one in [Howe, Huffman, Kohlmeyer and Kruer’s paper](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/paper/Spanning_Hypercubes.pdf). It uses uniform completions and joint moments, not the weighted permutation and pair measures of the [written proof](proof.md) here. These modules were written from the paper. They contain nothing from the authors’ own [Lean proof](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/Erdos1035.lean), which has separate terms.

[Section 1 of the paper](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/paper/Spanning_Hypercubes.tex#L65) credits [OpenAI’s hypercube Ramsey argument](https://github.com/openai/math/tree/231fff3d84657fd4e36282e32c099d048bbe6b68/preprints/The-hypercube-Ramsey-number-has-linear-order-September-23-2026) for the shared samples, heights and hidden sequence. The authors also [credit](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/paper/Spanning_Hypercubes.tex#L339) [Coulson and Perarnau](https://arxiv.org/abs/1711.02916) for the switching method. The [Lean implementation commit](https://github.com/1337isnot1337/solved-conjectures/commit/82e4184c22e57817d5ef993345beed9723a7cbdc) lists Claude Opus 5.6 as a co-author.

## Scope

The constants are not optimized. The proof takes $`\eta=1/(8\cdot 10^{288})`$ and does not compute $`N`$ or $`c`$. The written proof states the bipartite form with a missing fraction of $`10^{-200}`$, and that value is not checked in Lean.

## Modules

| Module | Content |
|---|---|
| [`SpanningCubeLaw`](../../lean/Conjectures/SpanningCubeLaw.lean) | Finite probability, product laws and the tail bound for separated events |
| [`SpanningCubeHall`](../../lean/Conjectures/SpanningCubeHall.lean) | Hall’s condition tested on unions of few lists |
| [`SpanningCubeClocks`](../../lean/Conjectures/SpanningCubeClocks.lean), [`SpanningCubeDesign`](../../lean/Conjectures/SpanningCubeDesign.lean) | Shared sample indices with controlled overlaps |
| [`SpanningCubeColumns`](../../lean/Conjectures/SpanningCubeColumns.lean) | Nested column sets from a hidden sequence |
| [`SpanningCubeHeights`](../../lean/Conjectures/SpanningCubeHeights.lean) | The level of each word |
| [`SpanningCubePlacement`](../../lean/Conjectures/SpanningCubePlacement.lean) | The random permutation, its joint bound and the switching inequality |
| [`SpanningCubeScores`](../../lean/Conjectures/SpanningCubeScores.lean), [`SpanningCubeSelect`](../../lean/Conjectures/SpanningCubeSelect.lean), [`SpanningCubeLevels`](../../lean/Conjectures/SpanningCubeLevels.lean) | Comparison with independent labels and the choice of samples |
| [`SpanningCubeLists`](../../lean/Conjectures/SpanningCubeLists.lean), [`SpanningCubeMatch`](../../lean/Conjectures/SpanningCubeMatch.lean) | The two permutations |
| [`SpanningCubeLarge`](../../lean/Conjectures/SpanningCubeLarge.lean) | The numerical conditions in large dimensions |
| [`SpanningCubeBridge`](../../lean/Conjectures/SpanningCubeBridge.lean), [`SpanningCubeMain`](../../lean/Conjectures/SpanningCubeMain.lean) | The spanning cube and the final theorem |

The earlier module [`Erdos1035Spanning`](../../lean/Conjectures/Erdos1035Spanning.lean) passes from large dimensions to all dimensions.

## Check

```bash
(cd lean && lake exe cache get)
out=$(mktemp -d)
python3 scripts/verify_lean_target.py --root Conjectures.SpanningCubeMain --out "$out/SpanningCubeMain" --require SpanningCube.spanning_hypercube --require SpanningCube.large_placements
```

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
