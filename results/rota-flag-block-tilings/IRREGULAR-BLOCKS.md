# Exact irregular-block budgets for flag-adapted Rota instances

14 December 2026. Follow-up to #298 and [the equal-block transfer](PROOF.md). Direct written self-audit; no independent review, Lean, or priority claim. This is not a resolution of unrestricted Rota or a new unrestricted tiling threshold.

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

## Characteristic-zero application with even ambient rank

For a grade of dimension d over characteristic zero choose an odd prime p with p−1≥d. The characteristic-zero square Rota theorems at p+1 ([Drisko](https://doi.org/10.1006/aima.1997.1629), with Huang–Rota's implication) and p−1 ([Glynn](https://doi.org/10.1137/090773751)) give rectangular d-rank rearrangements of respectively p+1 and p−1 bases by padding each with common independent auxiliary coordinates and deleting them in the output. Write a=(p−1)/2. Every integer m≥a(a−1) is a nonnegative combination of a,a+1: dividing m by a gives m=ua+v, 0≤v<a, with u≥a−1≥v, hence m=(u−v)a+v(a+1). Thus for every even n≥2a(a−1) there is a prescribed row partition of the n inputs into blocks of sizes p−1 and p+1 (provided n is positive; the representation itself supplies the blocks).

For several nonunit grades choose primes p_j as above and process the grades in an order such that n≥2(p_j+1)K_j, where K_j is the sum of ranks processed earlier. Each grade's chosen block sizes are at most p_j+1; for any at most K_j blocks their demand plus the missing-neighbor budget in the exact criterion is at most 2(p_j+1)K_j. This gives a flag-adapted one-copy result with no condition d_j dividing n and no assumption that the actual quotient has known Rota at rank d_j. Unit grades can be filled last as before. The rectangular prime-padding ingredient is classical in spirit, and [Ercan's recent rectangular and partial-grade results](https://arxiv.org/abs/2612.11180) cover related rank ranges. The role here is an explicit application of the irregular prescribed-block criterion, not a claimed new unrestricted rectangular theorem.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/667a79aa5f6df66aa8581e129d5d9c770e076a12/research/rota-irregular-prescribed-blocks.md).
