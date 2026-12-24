# Sharp path lengths for conditional occupancy

Fix an induced path $`v_1,\ldots,v_N`$ with $`N\ge 2`$ in a finite simple graph. Every internal vertex has degree two in the graph. Choose a maximal independent set uniformly. Its **trace** is its intersection with the vertices outside this path.

Choose an adjacent pair **before** seeing the trace. We want the bound to hold for each vertex in the pair, conditional on every trace with at least one completion. The following thresholds are exact, even for bipartite hosts.

| Required conditional bound | Least number of path vertices | Pair at the threshold |
| --- | ---: | --- |
| At most $`1/2`$ | 11 | $`v_4,v_5`$ |
| Strictly below $`1/2`$ | 14 | $`v_7,v_8`$ |

For every longer path the pair $`v_{N-7},v_{N-6}`$ works. From 14 vertices onward the upper bound is $`16/37`$. It is best possible for each of the orders 14, 15 and 16. Neither upper bound needs bipartiteness.

At $`N=16`$ this recovers $`v_9,v_{10}`$ in [the original statement](../frankl-conditional-path-occupancy.md). The scope is uniform conditioning on the exterior. For example, a shorter path can still have an adjacent pair that works after averaging over traces.

## Counting extensions

Write one bit at each vertex. A set is maximal independent exactly when every bit is one if and only if all neighboring bits are zero. [PathFibres.lean](PathFibres.lean) proves this for Mathlib’s `Maximal G.IsIndepSet`. The host is labelled by a disjoint sum of path positions and an arbitrary exterior. The path edges and the restriction on attachments are explicit in `Corridor`.

Fix the exterior bits. Add a sentinel at each end telling whether that endpoint has a selected exterior neighbor. The rule at each path vertex now depends only on its two neighbors in the augmented string. The remaining exterior test $`E(x,y)`$ on the two endpoint bits checks independence within the exterior and domination of its unselected vertices. This test is increasing in both bits. It can require at least one endpoint when an outside vertex sees both. Conflicts with selected exterior vertices are already excluded by the sentinels.

[PathWords.lean](PathWords.lean) counts all completions, or just those selecting a specified position. After fixing a first bit $`x`$, continue with either next bit $`y`$ subject to the local rule at $`x`$. At the final vertex use the right sentinel and check $`E`$. Splitting the sum over all words by their first bit proves the recurrence. There are four possible pairs of sentinels and six increasing Boolean tests. Kernel reduction checks the inequalities for these finite data at 11 and 14 vertices. The inequalities use counts, so an empty trace causes no division by zero.

The induction in `remove_first` and `propagate` conditions on the leftmost bit. With left sentinel $`a`$ and final bit $`z`$, the shortened path has left sentinel $`x`$. For $`x=1`$ the new exterior test on $`y,z`$ is $`(\neg a)\land E(1,z)`$. For $`x=0`$ it is $`(a\lor y)\land E(0,z)`$.

When $`x=1`$ the new sentinel already forces $`y=0`$. Both tests are increasing, so summing the two shorter inequalities proves the claim at the next order.

## Why shorter paths fail

[PathExamples.lean](PathExamples.lean) uses one host for every proposed pair at a given order. Extend the path by three vertices at each end. In order outwards from either end the exterior bits can be

* `101`, which externally dominates the endpoint,
* `010`, which leaves the endpoint free, or
* `001`, which forces the endpoint to dominate the first exterior vertex.

The two ends can be set independently. Lean proves the host is bipartite, derives the count for these traces and checks the nine choices for every adjacent pair at each order from 2 through 16. For each proposed pair a nonempty trace makes the larger probability exceed $`1/2`$ through order 10, reach at least $`1/2`$ through order 13, and reach at least $`16/37`$ through order 16. At order 14, `010` on the left and `101` on the right give 16 selections of vertex 7 among 37 completions. Reversing the trace does the same for vertex 8.

The theorems `half_iff` and `strict_iff` combine these examples with the universal upper bounds. In Lean, `n` counts path edges, so the two thresholds are `10 ≤ n` and `13 ≤ n`. The pair can depend on the host in the lower-bound problem. A different trace may be needed for each proposed pair.

## Attribution and verification

The [two original finite estimates](https://github.com/1337isnot1337/solved-conjectures/blob/881379f2e434ec64d831e08d3cca420ffdb59c87/results/frankl-conditional-path-occupancy/PROOF.md) and endpoint analysis are from [#2362](https://github.com/1337isnot1337/solved-conjectures/pull/2362) in the [collection](https://github.com/1337isnot1337/solved-conjectures) by OpenAI Codex and [Cinna Davis](https://itsdavis.com/). [Bruhn, Charbit, Schaudt and Telle](https://arxiv.org/abs/1212.4175) give the graph formulation and, in Lemma 10 and Section 4, unconditioned rare vertices in this class. [Bisdorff and Marichal](https://arxiv.org/abs/math/0701647) discuss the classical gap enumeration. The additions here are the sharp thresholds with a pair fixed across traces, the arbitrary-host finite bounds and Lean proofs. Searches for conditional occupancy on degree-two paths and the constant $`16/37`$ found the repository result. Searches for maximal independent sets and path counts led to [Mathlib’s independence definitions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Combinatorics/SimpleGraph/Clique.lean). No priority claim. Independent review is pending.

This leaves the weighted convergence assertion outside the Lean proof. The unrestricted union-closed sets conjecture remains open.

Run from the repository root with the pinned dependencies installed.

```sh
python3 research/frankl-conditional-path-occupancy/check_occupancy.py
cd lean
lake env python3 ../research/frankl-conditional-path-occupancy/verify_occupancy.py
```

The [independent enumeration](check_occupancy.py) tests subsets directly on the longer paths and checks 5,169 nonempty traces from all 1,536 ways to add a three-vertex exterior at orders 11, 14 and 16. The [verifier](verify_occupancy.py) rebuilds all three Lean files with warnings as errors, checks the axioms of the 38 theorems and replays the modules with `leanchecker`.
