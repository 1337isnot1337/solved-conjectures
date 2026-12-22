# Lean proof that no uniform width gives four colors

The [theorem](README.md#theorem) and the negative answer to the question of Hutchinson, Richter and Seymour are proved in full, with no assumed external theorem.

- `prescribed_width_and_chromatic_number`: let $`k\ge5`$, $`r\ge3`$ and $`d=\lceil16k\log(2ek)\rceil`$. For every $`g\ge9d^r`$ there is a finite triangulation of genus $`g`$, of width exactly $`r`$ and chromatic number exactly $`k`$, in which every degree is divisible by six and at most $`24d+84`$.
- `no_uniform_width`: there is no $`w`$ such that every finite Eulerian triangulation of width at least $`w`$, in any genus, is four-colorable.

**Lean excerpt**

```lean
theorem prescribed_width_and_chromatic_number {k r g d : ℕ} (hk : 5 ≤ k) (hr : 3 ≤ r)
    (hd : d = ⌈16 * (k : ℝ) * Real.log (2 * Real.exp 1 * k)⌉₊) (hg : 9 * d ^ r ≤ g) :
    ∃ (V : Type) (_ : Finite V) (T : Triangulation V), T.HasGenus g ∧ T.HasWidth r ∧
      T.graph.chromaticNumber = k ∧ ∀ v, 6 ∣ Nat.card (T.graph.neighborSet v) ∧
        Nat.card (T.graph.neighborSet v) ≤ 24 * d + 84
```

## Definitions

All definitions are combinatorial and are in [`WidthSurfaceBasic`](../../lean/Conjectures/WidthSurfaceBasic.lean).

- A `Triangulation` is a connected simple graph with a set of oriented triangles. Each directed edge lies in exactly one of them, and the triangles around each vertex form a single cycle. These are the triangulations of closed oriented surfaces.
- `HasGenus g` is Euler’s formula $`V-E+F=2-2g`$.
- A closed walk is `Contractible` if it can be reduced to one vertex by removing or inserting backtracks and by replacing two sides of a triangle with the third, or the reverse.
- `HasWidth r` says that every closed walk shorter than $`r`$ is contractible and that some cycle of length $`r`$ is not. The [written page](README.md) explains why this is the representativity of a triangulation. That explanation and the topology of surfaces are not formalized.

## Differences from the written proof

- The one-face embedding is a cyclic word of directed edges. It starts from two loops at one vertex, the first of which runs through all vertices of the graph. Each edge of the graph is then added together with a long parallel path. A pair of loops or a pair of parallel paths raises the genus by one.
- The coloring of the hexagon does not use Thomassen’s theorem. Almost all of the perimeter has colors 0 and 1, and the next layer is colored greedily with the other colors. The remaining layers alternate between the pairs 0, 1 and 2, 3.
- Disjoint edges added to the graph raise the genus to the prescribed value, in place of the chain of torus graphs.
- The width bound uses labels in an arbitrary group. A closed walk is contractible if its label is trivial for every labeling that is trivial around each edge and triangle.

## Reused Lean

[`WidthSurfaceBernoulli`](../../lean/Conjectures/WidthSurfaceBernoulli.lean) adapts lemmas on random subsets and random graphs from PaperLib, [BernoulliGraph](https://github.com/google-deepmind/formal-papers/blob/1ca1e239307f2d2978b05c00ad3006539ebf7748/PaperLib/Combinatorics/GirthRamseyTheory/BernoulliGraph.lean) and [CycleGirth](https://github.com/google-deepmind/formal-papers/blob/1ca1e239307f2d2978b05c00ad3006539ebf7748/PaperLib/Combinatorics/GirthRamseyTheory/CycleGirth.lean), under the [Apache 2.0 license](../../lean/LICENSE-formal-papers).

## Not covered

The [upper bounds](UPPER.md) on a sufficient width, the [lattice estimates](PERIODS.md) and the [growth estimates](GROWTH.md) are written proofs only.

## Modules

| Module | Content |
|---|---|
| [`WidthSurfaceBasic`](../../lean/Conjectures/WidthSurfaceBasic.lean) | Triangulations, genus, contractible walks and width |
| [`WidthSurfaceHex`](../../lean/Conjectures/WidthSurfaceHex.lean), [`WidthSurfaceDisk`](../../lean/Conjectures/WidthSurfaceDisk.lean) | The hexagon and its perimeter |
| [`WidthSurfaceFill`](../../lean/Conjectures/WidthSurfaceFill.lean), [`WidthSurfaceGlue`](../../lean/Conjectures/WidthSurfaceGlue.lean), [`WidthSurfaceCount`](../../lean/Conjectures/WidthSurfaceCount.lean) | Gluing the hexagon to a closed boundary walk, degrees and genus |
| [`WidthSurfaceTrail`](../../lean/Conjectures/WidthSurfaceTrail.lean), [`WidthSurfaceCycle`](../../lean/Conjectures/WidthSurfaceCycle.lean) | The lower and upper bounds for the width |
| [`WidthSurfaceColor`](../../lean/Conjectures/WidthSurfaceColor.lean) | Extending a boundary coloring |
| [`WidthSurfaceWord`](../../lean/Conjectures/WidthSurfaceWord.lean), [`WidthSurfaceEar`](../../lean/Conjectures/WidthSurfaceEar.lean), [`WidthSurfaceTorus`](../../lean/Conjectures/WidthSurfaceTorus.lean), [`WidthSurfaceRing`](../../lean/Conjectures/WidthSurfaceRing.lean) | Boundary walks as cyclic words |
| [`WidthSurfaceChain`](../../lean/Conjectures/WidthSurfaceChain.lean), [`WidthSurfaceNet`](../../lean/Conjectures/WidthSurfaceNet.lean), [`WidthSurfaceBase`](../../lean/Conjectures/WidthSurfaceBase.lean), [`WidthSurfaceBuild`](../../lean/Conjectures/WidthSurfaceBuild.lean) | The boundary walk of a given graph |
| [`WidthSurfaceGood`](../../lean/Conjectures/WidthSurfaceGood.lean), [`WidthSurfaceMain`](../../lean/Conjectures/WidthSurfaceMain.lean) | Its coloring and the triangulation |
| [`WidthSurfaceBernoulli`](../../lean/Conjectures/WidthSurfaceBernoulli.lean), [`WidthSurfaceRandom`](../../lean/Conjectures/WidthSurfaceRandom.lean), [`WidthSurfaceGirth`](../../lean/Conjectures/WidthSurfaceGirth.lean), [`WidthSurfacePad`](../../lean/Conjectures/WidthSurfacePad.lean) | A graph with large girth, prescribed chromatic number and prescribed number of edges |
| [`HutchinsonRichterSeymour`](../../lean/Conjectures/HutchinsonRichterSeymour.lean) | The two theorems |

## Check

```bash
(cd lean && lake exe cache get)
out=$(mktemp -d)
python3 scripts/verify_lean_target.py --root Conjectures.HutchinsonRichterSeymour --out "$out/HutchinsonRichterSeymour" --require WidthSurface.prescribed_width_and_chromatic_number --require WidthSurface.no_uniform_width
```

The proof uses only the axioms `propext`, `Classical.choice` and `Quot.sound`.
