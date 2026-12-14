# Exact irregular-block budgets for flag-adapted Rota instances

14 December 2026. Follow-up to #298 and [the equal-block transfer](https://github.com/1337isnot1337/solved-conjectures/blob/34ce7edffc07a584c6061e89c0a34f2ea6c26317/research/rota-flag-prescribed-block-tilings.md). Direct written self-audit; no independent review, Lean, or priority claim. This is not a resolution of unrestricted Rota or a new unrestricted tiling threshold.

## Exact criterion for a fixed row partition

Let an n-by-n bipartite graph miss at most K_L adjacencies at each row and at most K_R at each column. Partition its rows into specified blocks with arbitrary positive sizes s_i summing to n; the goal is to give each block s_i distinct columns adjacent to all its rows, with no reuse between blocks. This is universally possible under the two missing-degree promises if and only if every nonempty set I of at most K_R blocks satisfies

```math
\sum_{i\in I}s_i+\min\bigl(n,K_L\min_{i\in I}s_i\bigr)\le n.
```

If there are no such I, the condition is vacuous. This is exact worst-case feasibility for the prescribed block sizes, not a necessary condition on the particular graph when actual adjacencies are known.

For sufficiency, use the block-column incidence graph of common neighbors. For any I of more than K_R blocks every column is adjacent to at least one such block, since otherwise it has a missing edge to a row in each of more than K_R disjoint blocks. For a smaller nonempty I, the smallest block alone misses at most K_L times its size columns. Therefore its common-neighbor count is at least the capacity demand of all I under the displayed inequality. Capacitated Hall applies.

For necessity in the universal sense, use any I violating the inequality, and choose U of size min(n,K_L min_I s_i). For every block in I, assign each column of U to miss one of that block's rows, distributing them so each row is assigned at most K_L times. This is possible independently in each block because |U|≤s_i K_L. Do not remove any other edges. All columns in U miss |I| rows and satisfy their budget. They are precisely the columns outside the common-neighbor union of I. Hall fails because |I|'s total required number of columns exceeds n−|U|. This works also for K_L or K_R zero, when no violation exists.

## Ragged splitting without a divisibility condition

For a common-flag layer of rank d, partition the n input rows into blocks of sizes s_i≥d, not necessarily equal and not necessarily divisors of n. Suppose for every prescribed block the actual s_i quotient bases admit a rectangular arrangement in s_i output columns into bases of size d, each meeting any input row at most once, and using every occurrence. Apply the matching condition above in the unused grid. Then within each allocated s_i-by-s_i square use the rectangular arrangement, retaining exactly its d edges incident with each row and with each column. Earlier layers and this layer are edge-disjoint by construction, and the unused grid loses exactly d in degree at every vertex. Thus subsequent layers can again use their own arbitrary partitions and test the exact universal condition independently. Fill any last rank-one layers by perfect matchings. Finally lift each column's quotient bases through the original flag as in the equal-block transfer.

The equal-size square case requires the local square Rota instance. Some rectangular cases follow from a higher-rank square result by adding common coloops to all input bases, then deleting them from the output. This observation does not assert those higher-rank cases generally. The new allowance here is that layers may use a mixture of locally solvable block sizes, rather than requiring their quotient rank to divide n. Unlike a proof for a fixed order, the criterion applies to arbitrary ranks and prescribed row groups subject to the explicit resource test.

Background: [Montgomery–Sauermann](https://arxiv.org/abs/2508.05601) on the exact target and asymptotic progress; [Ercan](https://arxiv.org/html/2612.11136v1) on flag and coset blocks; [Zhao](https://doi.org/10.1137/060665397) and [Bush–Zhao](https://arxiv.org/abs/1410.4585) on unprescribed bipartite tilings. No identical worst-case irregular prescribed-block criterion was found in this bounded comparison.
