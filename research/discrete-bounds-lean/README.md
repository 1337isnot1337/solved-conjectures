# Intermediate bounds for discrete problems

These are partial Lean proofs on the research branch. The [tracking note](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7955869392) records the searches and the comparison with existing work. None of these files changes the published verification badges.

## Cycles and cages

* [Gyárfás](Conjectures/GyarfasNearlyBipartite.lean) uses the shift by one along an odd cycle to bound the number of vertices in an independent set. A nearly bipartite graph cannot contain two vertex-disjoint odd cycles. The rest of the [finite reduction](https://github.com/1337isnot1337/solved-conjectures/issues/808) remains open here.
* [Rainbow cycles](Conjectures/RainbowSevenCycle.lean) bounds a compatible edge family by the palette size, transports compatibility to a larger graph and excludes crossing a cut vertex in a simple cycle. The extremal estimates in [the four questions](https://github.com/1337isnot1337/solved-conjectures/issues/1470) require more.
* [Arbitrary girth](Conjectures/BermondBollobasAllGirthsPolys.lean) gives the degree and leading coefficient of the walk polynomials, a range estimate from tree sphere sizes, and truncated logarithmic energy inequalities. These are additional ingredients for [the fixed-degree cage problem](https://github.com/1337isnot1337/solved-conjectures/issues/1543). The full spectral argument is still missing.

## Density bounds

* [Density Folkman numbers](Conjectures/FolkmanDensity.lean) converts a uniform bound on hitting maximum independent sets into a graph on at most $`B r^3 k (\log(2k))^B`$ vertices. The hypothesis `UniformHittingSpec` is the missing input to that result. The file also proves the vertex lower bound and estimates for balanced clique blow-ups and the relay construction. See [the hitting-set problem](https://github.com/1337isnot1337/solved-conjectures/issues/1631).
* [Linear hypergraphs](Conjectures/YanPengLinearPerfection.lean) proves the clique lower bound in [Yan and Peng's question](https://github.com/1337isnot1337/solved-conjectures/issues/1648). For a pair-covering family the exact Lagrangian density would also give the bound for the normalized edge count $`r! |E| / n^r`$, attained on balanced multipartite examples. The Lagrangian upper bound remains a hypothesis.
* [Slow bases](Conjectures/RuzsaSlowBases.lean) combines finite stages given support and representation estimates. It also proves carry determination, counts roots of a two-parabola equation and splits an exponential moment. Constructing the stages at the [proposed rate](https://github.com/1337isnot1337/solved-conjectures/issues/1533) remains open in Lean.

## Expanding sets

[Permutation groups](Conjectures/PermutationGroupExpanders.lean) connects bias to generation and proves the normal extension step, the estimate for skipping identities, and a two-sided estimate for adjoining inverses. The recurrence gives $`T(n)\le 2CBn`$ for $`n\ge1`$ when $`2^a\ge 2C`$. A nonterminal step must have positive child size at most $`n/2^a`$. No estimate on $`T(0)`$ is assumed. This proves part of [the analysis](https://github.com/1337isnot1337/solved-conjectures/issues/1639). A full construction of the generating lists is still needed.

## A planar distance estimate

The angular integral in [Bessel.lean](Conjectures/Bessel.lean) is nonnegative on $`[0,1]`$ and bounded in absolute value by $`3/\sqrt{t}`$ for $`t\ge1`$. Split the integral at distance $`1/\sqrt{t}`$ from its endpoints and integrate by parts in the middle. If consecutive positive distances grow by a factor of at least four, [the geometric sum](Conjectures/BukhIndependentDistancesExt.lean) gives

```math
 \sum_j \max(0,-J_0(d_j r)) \le 6 \qquad (r\ge 0).
```

The algebraic implication $`q\ge 1+k/6`$ assumes $`q>0`$, $`p\ge 1/q`$ and $`kp\le 6(1-p)`$. Deriving those inputs from a coloring would require a separate argument. The [main independent-distance rate](https://github.com/1337isnot1337/solved-conjectures/issues/1540) already has its own proof.

## Reproduction

From a checkout with the pinned Lean and Mathlib dependencies built, run

```sh
cd lean
lake env python3 -B ../research/discrete-bounds-lean/check.py
```

The checker uses a fresh build directory and treats warnings as errors. It checks that the root imports every file, audits all declarations including private ones, and replays the same modules with the pinned kernel checker. The permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

OpenAI Codex and Cinna Davis continued the drafts written with Gemini 4 Neon in Antigravity. OpenAI Codex repaired the proofs and checked the files. The written results have separate authorship records. If you use these formalizations, please cite the relevant repository commit.
