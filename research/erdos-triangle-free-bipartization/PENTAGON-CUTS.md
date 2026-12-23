# Weighted pentagon cuts and equality for a bipartite remainder

This is a Lean verification for [Erdős 23, #1097](https://github.com/1337isnot1337/solved-conjectures/issues/1097) of the case $`g=5`$ of the [bipartite-remainder argument](BIPARTITE-REMAINDER.md). It includes the cut bound for homomorphic preimages and equality criteria for a specified map to the pentagon. The unrestricted triangle-free problem, the [broader three-colour proof](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/erdos-23-vega/THREE-COLOURS.md) and higher odd girth remain outside this formalization.

## Bounds and their sources

Let $`G`$ be a finite simple graph, with nonnegative vertex weights of sum $`M`$. Give an edge the product of its endpoint weights. Write $`D`$ for the minimum total weight of monochromatic edges over all two-colourings, **counting each edge once**. Fix a map from the vertices to the five cyclic labels such that all edges go between consecutive labels. Let $`m_i`$ be the mass of label $`i`$ and $`A`$ the largest of these five masses. Then

```math
D\le \min_i m_i m_{i+1}\le \frac{(M-A)^2}{16}\le \frac{M^2}{25}.
```

- [Erdős, Győri and Simonovits, Corollary 2, p. 248 (1992)](https://korandi.org/docs/misc/erdos_gyori_simonovits.pdf#page=10) give the exact minimum product for complete pentagon blow-ups with arbitrary class sizes. See also [Korándi, Roberts and Scott, Theorem 2.5](https://arxiv.org/pdf/2004.10685#page=5) on the reduction to cuts respecting the classes. Here Lean handles arbitrary real vertex weights subject to nonnegativity.
- The largest-class estimate is a corollary of the [earlier calculation, lines 21–33](https://github.com/1337isnot1337/solved-conjectures/blob/433caa9e1681aac87b899f3ffc905e5cddde4807/research/erdos-triangle-free-bipartization/BIPARTITE-REMAINDER.md#L21-L33). Apply $`N-a\ge(g-1)b`$ on the weighted target cycle with $`g=5`$, $`a=A`$ and $`b^2`$ its minimum cost, then pull the cut back. The note credits [Kashaev and Schäfer, Lemma 11](https://ir.cwi.nl/pub/33364/33364.pdf#page=8) for earlier distance layers. We claim no new numerical bound.
- For a triangle-free graph whose deletion of vertex $`v`$ leaves a bipartite graph, use label 0 for $`v`$, labels 1 and 4 for its neighbours according to their shore, and 3 and 2 for the other vertices on those same shores. Triangle-freeness rules out edges between neighbours. All edges respect the cycle. This also gives a map for any homomorphic preimage by composition.

## What Lean proves

[PentagonCut.lean](PentagonCut.lean) uses the namespace `PentagonCut`. The definition `cost` counts both orientations, so an optimum of $`t^2`$ below corresponds to `IsLeast` with value $`2t^2`$ in Lean.

- `minimum_product` alternates the colours along the path obtained by omitting one boundary of minimum product. The same cut gives every class bound in `weighted`. Removing a class leaves two disjoint adjacent pairs. The lighter pair has combined mass at most half the remaining mass. Its product is at most a quarter of its squared sum.
- `exact_product` proves optimality for complete blow-ups, including cuts that split a class. For each class let $`p`$ be the red proportion of its mass, chosen arbitrarily at zero mass. The fraction of a complete join left uncut is $`s(p,q)=pq+(1-p)(1-q)`$ whenever the product is positive. The five scores sum to at least one. Indeed, $`s(x,y)+s(y,z)+s(x,z)\ge1`$ by expansion. Apply this to triples with indices 012 and 234, then to 024 with the middle proportion complemented. Adding gives the desired inequality. Multiplying by the minimum product proves the lower bound.
- `uniform_equality` characterizes equality at $`M^2/25`$ even with missing edges. All class masses must be equal and every consecutive join must be complete on the positive-weight support. Conversely these conditions suffice. The mass bounds force balance and each boundary cut must attain its entire product. The theorem `remainder_equality` gives the corresponding result with the exceptional vertex alone in class 0.
- `class_equality` gives the exact criterion for complete blow-ups at $`(M-A)^2/16`$. The other four masses must coincide. The family $`(A,t,t,t,t)`$ with $`0\le t\le A`$ attains the bound by `sharp`. Thus it is optimal given just the total and largest class masses.
- `weighted_preimage` transfers the bound through a homomorphism. The theorem `erdos23_one_vertex` uses the [repository target's ordered count](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/integrations/prove2me/missions/erdos-triangle-free-bipartization-open/goal.lean) with the extra hypothesis that deleting one vertex leaves a bipartite graph. In ordinary units at most $`\lfloor n^2/25\rfloor`$ edges need deletion.

## When some edges are missing

[PentagonEquality.lean](PentagonEquality.lean) proves `class_zero_equality`. Number the chosen class 0, put $`t=(M-m_0)/4`$, and consider the bound $`D\le t^2`$. Equality holds exactly when all three conditions below hold.

1. Classes 1 through 4 each have mass $`t`$.
2. The three joins along the path from 1 to 4 are complete on the positive-weight support.
3. For every colouring of classes 0, 1 and 4, let $`x,u`$ be the red masses in 1 and 4. The monochromatic weight on edges incident to class 0 is at least $`t\lvert x-u\rvert`$.

The first condition follows from equality in the pair bounds by `other_masses`. The next follows because each path boundary alone can be left uncut, so none may cost less than $`t^2`$. For the last condition fix the three outer classes' colours. The cost along the path is affine separately in each of the two internal red masses. It therefore attains a minimum with both internal classes monochromatic. If they have the same colour the middle link costs $`t^2`$ already. Opposite colours in the two possible orders give $`t^2\pm t(x-u)`$. Thus the smallest path contribution is $`t^2-t\lvert x-u\rvert`$. The last condition is exactly what is needed to make the total at least $`t^2`$.

For example, give each vertex unit weight, with two vertices in class 0 and one in each other class. Keep the three path edges. Attach the first class-0 vertex only to class 1 and the second only to class 4. All five boundaries cost one each, yet the graph is a path with zero deletion cost. This violates condition 3. If one of the two vertices sees both ends, a pentagon forces deletion cost one.

The [finite check](check_pentagon_equality.py) independently compares the two equality tests with all cuts up to complementation on 4,512 weighted cases. It includes zero weights, split endpoint classes and arbitrary subsets of the edges incident to class 0. Run `python3 -I -B research/erdos-triangle-free-bipartization/check_pentagon_equality.py` from the repository root.

The replay uses [the Prove2Me definition](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/integrations/prove2me/Definitions/Def_Prove2MeTriangleFreeCut.lean) with only the umbrella Mathlib import narrowed to the simple graph and product imports. The body of `sameColorOrderedEdges` is unchanged.

## Reproduce the check

Use the pinned Lean 4.35.0 environment with the mathlib cache in `lean/`. The [replay script](verify_pentagon.sh) reads the dependency from the public Git object `771568fb6027580e55cb890dc08eb4b76682cced`. A shallow checkout may need `git fetch https://github.com/1337isnot1337/solved-conjectures.git 771568fb6027580e55cb890dc08eb4b76682cced` first.

From the repository root run

```sh
cd lean
lake env bash ../research/erdos-triangle-free-bipartization/verify_pentagon.sh
```

The script compiles all three modules in a fresh temporary directory with warnings treated as errors and runs `leanchecker` on all three. The local replay passed. The reported axioms for the new results are `propext`, `Classical.choice` and `Quot.sound`. This research check is separate from the shared Lean package.
