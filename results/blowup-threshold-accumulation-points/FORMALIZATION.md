# Lean formalization of the accumulation points of blowup thresholds

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3760) with Claude Opus 5.6.

Theorem 1 and Corollary 2 of the [written proof](PROOF.md) are fully proved in Lean, with no assumed theorem. Corollary 2 is Conjecture 4.7 of Huang and Liu. The main file is [BlowupThresholdAccumulationPoints.lean](../../lean/Conjectures/BlowupThresholdAccumulationPoints.lean), and all names below are in the namespace `BlowupThresholdAccumulationPoints` unless another one is given.

## Definitions

The blowup threshold is the one from the [formalization of the companion result](../blowup-threshold-interval/FORMALIZATION.md), in the namespace `BlowupThresholdInterval` and the file [Defs.lean](../../lean/Conjectures/BlowupThresholdInterval/Defs.lean).

- `H.Free G` is Mathlib's notion: `G` has no subgraph isomorphic to `H`.
- `MaximalFree H G` says that `G` is maximal among the `H`-free graphs on its vertex set. The theorem `maximalFree_iff` proves that this is the definition in the text: `G` is `H`-free and every single new edge creates a copy of `H`.
- `IsBlowup G F` says that there is a map from the vertices of `G` to those of `F` such that two vertices are adjacent in `G` exactly when their images are adjacent in `F`. The fibres are the independent sets that replace the vertices of `F`. They may be empty.
- `IsTemplate H α F` says that every maximal `H`-free graph `G` on $`n`$ vertices with minimum degree at least $`\alpha n`$ is a blowup of `F`. Here $`n`$ is any natural number.
- `blowupThreshold H` is the infimum of all real $`\alpha\ge0`$ for which some finite `H`-free graph `F` satisfies `IsTemplate H α F`. The variant `blowupThreshold' H` allows any finite graph `F`.

The graphs are defined in [this module's Defs.lean](../../lean/Conjectures/BlowupThresholdAccumulationPoints/Defs.lean).

- `H m k` is the graph $`H_{m,k}`$ of the written proof. With $`K=(m-1)(k-1)+k`$, its vertices are the $`2K+1`$ vertices of each of the $`m-1`$ sets $`U_i`$, the ends of $`k`$ disjoint edges, and the vertices of $`(m-1)(k-1)`$ complete graphs on $`m+1`$ vertices. The first vertex of the first set $`U_i`$ is the vertex $`w`$, and it is joined to the first vertex of each of these complete graphs.
- `thresholds` is the set $`\Delta_B`$ of the blowup thresholds of all finite graphs with chromatic number at least 3. The graphs are taken on the vertex sets `Fin n`. By `blowupThreshold_congr`, isomorphic graphs have the same threshold.
- `thresholds'` is the same set for the variant `blowupThreshold'`.

## Results

**Lean excerpt**

```lean
theorem blowupThreshold_H_bounds {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (m - 1 : ℝ) / m - 1 / (m * (2 * k - 1)) ≤ blowupThreshold (H m k) ∧
      blowupThreshold (H m k) < (m - 1 : ℝ) / m

theorem huang_liu_conjecture_4_7 {m : ℕ} (hm : 2 ≤ m) :
    ∃ y : ℕ → ℝ, Function.Injective y ∧ (∀ i, y i ∈ thresholds) ∧
      Filter.Tendsto y Filter.atTop (nhds ((m - 1 : ℝ) / m))
```

- `blowupThreshold_H_bounds` is Theorem 1.
- `huang_liu_conjecture_4_7` is Corollary 2. For every integer $`m\ge2`$ there is a sequence of pairwise distinct elements of $`\Delta_B`$ with limit $`\frac{m-1}m`$.
- `tendsto_blowupThreshold_H` states that the thresholds of $`H_{m,k}`$ tend to $`\frac{m-1}m`$ as $`k\to\infty`$. By `exists_injective_seq_chromaticNumber_eq` the sequence in Corollary 2 can be taken from graphs with chromatic number exactly $`m+1`$.
- `accPt_thresholds` states Corollary 2 with Mathlib's notion of an accumulation point of a set.
- `blowupThreshold_H_bounds'` and `huang_liu_conjecture_4_7'` are the same statements for the variant of the definition, as in Remark 2 of the proof.
- `H_connected` proves that $`H_{m,k}`$ is connected for $`m\ge2`$ and $`k\ge1`$, and `H_chromaticNumber` that it has chromatic number $`m+1`$ for $`m,k\ge2`$.

## The proof

| File | Content |
| --- | --- |
| [Lower.lean](../../lean/Conjectures/BlowupThresholdAccumulationPoints/Lower.lean) | The graphs $`G(L,h)`$, their degrees, the exclusion of $`H_{m,k}`$, and the lower bound |
| [Stability.lean](../../lean/Conjectures/BlowupThresholdAccumulationPoints/Stability.lean) | The stability theorem for graphs of large minimum degree |
| [Partition.lean](../../lean/Conjectures/BlowupThresholdAccumulationPoints/Partition.lean) | Step 1: the optimal partition and its properties |
| [Objects.lean](../../lean/Conjectures/BlowupThresholdAccumulationPoints/Objects.lean) | Step 2: among $`K`$ disjoint objects, $`k`$ have many common neighbours |
| [Embed.lean](../../lean/Conjectures/BlowupThresholdAccumulationPoints/Embed.lean) | Step 2: the copy of $`H_{m,k}`$ |
| [Template.lean](../../lean/Conjectures/BlowupThresholdAccumulationPoints/Template.lean) | Step 3: a maximal graph is a blowup of a graph of bounded size |

The proof follows the written one, with these differences.

- The written proof quotes the Erdős–Simonovits stability theorem. The theorem `stability` proves the case that is needed, for graphs with minimum degree at least $`(\frac{m-1}m-\varepsilon)n`$. It starts from the minimum-degree version of the Erdős–Stone theorem, which Mathlib proves. That theorem gives a large complete $`m`$-partite subgraph. Almost every vertex is adjacent to almost all of this subgraph outside one class, and this class determines its part.
- In Step 2 the written proof chooses one random vertex in each part. The Lean proof averages over each part separately and adds the averages. The count of the sets $`D(o)`$ is the same.
- All new vertices of the copy of $`H_{m,k}`$ are chosen by one application of a greedy lemma.

The common template for all graphs of bounded size comes from the companion formalization.

## Scope

Both numbered statements of the written proof are covered. The definitions were compared by reading with Section 4 of the [survey of Huang and Liu](https://arxiv.org/pdf/2610.39759#page=16). Remark 1 is about the companion result, and Remark 3, on the origin of two ideas, has no mathematical statement to prove. The proofs use only the axioms `propext`, `Classical.choice` and `Quot.sound`.
