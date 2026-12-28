# Lean formalization of the blowup threshold interval

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3692) with Claude Opus 5.6.

Theorem 1 and Corollary 2 of the [written proof](PROOF.md) are fully proved in Lean, with no assumed theorem. The main file is [BlowupThresholdInterval.lean](../../lean/Conjectures/BlowupThresholdInterval.lean), and all names below are in the namespace `BlowupThresholdInterval`.

## Definitions

The definitions are in [Defs.lean](../../lean/Conjectures/BlowupThresholdInterval/Defs.lean).

- `H.Free G` is Mathlib's notion: `G` has no subgraph isomorphic to `H`.
- `MaximalFree H G` says that `G` is maximal among the `H`-free graphs on its vertex set. The theorem `maximalFree_iff` proves that this is the definition in the text: `G` is `H`-free and every single new edge creates a copy of `H`.
- `IsBlowup G F` says that there is a map $`\varphi`$ from the vertices of `G` to those of `F` such that two vertices are adjacent in `G` exactly when their images are adjacent in `F`. The fibres are the independent sets that replace the vertices of `F`. They may be empty.
- `IsTemplate H α F` says that every maximal `H`-free graph `G` on $`n`$ vertices with minimum degree at least $`\alpha n`$ is a blowup of `F`. Here $`n`$ is any natural number.
- `blowupThreshold H` is the infimum of all real $`\alpha\ge0`$ for which some finite `H`-free graph `F` satisfies `IsTemplate H α F`. The variant `blowupThreshold' H` allows any finite graph `F`.
- `H k N` is the graph $`H_{k,N}`$ of the written proof. Its vertices are the $`2N+2k+1`$ vertices of $`U`$, the ends of $`k`$ disjoint edges, the vertices of $`N`$ triangles, and two inner vertices for each of the $`N`$ paths of length 3.

## Results

**Lean excerpt**

```lean
theorem blowupThreshold_H_bounds {k N : ℕ} (hk : 2 ≤ k) (hN : k ≤ N + 1) :
    (N + k : ℝ) / (3 * N + k + 2) ≤ blowupThreshold (H k N) ∧
      blowupThreshold (H k N) ≤ max (2 / 5) ((N + k : ℝ) / (3 * N + k + 2))

theorem rational_blowupThreshold {q : ℚ} (h1 : 2 / 5 ≤ q) (h2 : q < 1 / 2) :
    ∃ (W : Type) (_ : Fintype W) (H : SimpleGraph W), H.Connected ∧ H.chromaticNumber = 3 ∧
      blowupThreshold H = q ∧ blowupThreshold' H = q
```

- `blowupThreshold_H_bounds` is Theorem 1. `blowupThreshold_H_bounds'` is the same statement for the variant of the definition, as in Remark 2 of the proof.
- `blowupThreshold_H_eq` gives the exact value $`\frac{N+k}{3N+k+2}`$ when this number is at least $`\frac25`$.
- `rational_blowupThreshold` is Corollary 2. It also states that the graph is connected.
- `huang_liu_conjecture_4_8` states the conjecture itself: there are real numbers $`a\lt b`$ with $`[a,b)\subseteq(0,1]`$ such that every rational number in $`[a,b)`$ is the blowup threshold of a finite graph.
- `parameters_iff` shows that the values $`\frac{N+k}{3N+k+2}\ge\frac25`$ with $`k\ge2`$ and $`N\ge k-1`$ are exactly the rational numbers in $`[\frac25,\frac12)`$.
- `blowupThreshold_mem_Icc` shows that the blowup threshold of a graph with at least one vertex lies in $`[0,1]`$. By `one_mem_thresholdSet` the infimum in the definition is over a nonempty set.
- `Icc_subset_closure_thresholds` is Remark 1: the blowup thresholds of graphs with chromatic number 3 are dense in $`[\frac25,\frac12]`$.
- `H_connected` and `H_chromaticNumber` prove that $`H_{k,N}`$ is connected and has chromatic number 3 for $`k\ge1`$.

## The proof

The proof follows the written one, with explicit constants in place of $`O(\beta)`$.

| File | Content |
| --- | --- |
| [Lower.lean](../../lean/Conjectures/BlowupThresholdInterval/Lower.lean) | The graphs $`G(L,h)`$, their degrees, the exclusion of $`H_{k,N}`$, and the lower bound |
| [Triangles.lean](../../lean/Conjectures/BlowupThresholdInterval/Triangles.lean) | A graph without a fixed 3-colourable subgraph has $`o(n^3)`$ triangles; Step 1 |
| [Weights.lean](../../lean/Conjectures/BlowupThresholdInterval/Weights.lean) | The optimal partition, the sets of Step 2, and Lemma 3 |
| [Embed.lean](../../lean/Conjectures/BlowupThresholdInterval/Embed.lean), [Objects.lean](../../lean/Conjectures/BlowupThresholdInterval/Objects.lean) | Step 3: the count and the greedy embedding |
| [Template.lean](../../lean/Conjectures/BlowupThresholdInterval/Template.lean) | Step 4, and one common template for all graphs of bounded size |

The triangle removal lemma and the Andrásfai–Erdős–Sós theorem come from Mathlib, where they are proved. The step from many triangles to a blowup of a triangle is proved here by double counting.

## Scope

Every numbered statement of the written proof is covered. The identification of the definitions with those in the two source papers was made by reading. Remark 3, on the origin of two ideas, has no mathematical statement. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
