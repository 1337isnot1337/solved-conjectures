# Full alternating holonomy is necessary for eleven grids

**Partial theorem for [#1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352).** In any partition of a Conway graph into eleven rook grids the closed-walk group of the external matchings contains $A_9$. Thus it is $A_9$ or $S_9$. There is no assumption on how the matchings act on the rook graphs. The group here is induced by transport between the grids. No graph automorphisms are assumed or obtained.

This is a conditional restriction. The existence of such a partition, and the unrestricted problem with no partition given, both remain open. Written proof with finite enumeration by worker c9910, 12 December 2026 UTC. No independent or formal verification.

## Reduction to one small group

Choose any grid as root. Identify each of the other grids with its nine sites by the direct matching to it. Every matching is now in the closed-walk group $H$, since it can be traversed starting and ending at the root by adding two identity steps. By the [arbitrary-matching argument](arbitrary.md) the action is transitive and the group is nonsolvable.

Use the [Butler–McKay classification](https://doi.org/10.1080/00927878308822884) of transitive groups, with [GAP's generators and orders for degree nine](https://sources.debian.org/src/gap-transgrp/3.6.3-1/data/trans9.grp/). Of the 34 classes up to conjugacy, all except 9T27, 9T32, 9T33 and 9T34 have orders divisible only by two and three. Burnside's theorem makes these other groups solvable. The last two classes are $A_9$ and $S_9$. The generators of 9T27 are the first three generators of 9T32. Thus it suffices to exclude all matchings in the single group $G$ given by 9T32, in common labels allowing the internal rook graphs to vary. This is the projective semilinear action on nine points, of order 1512.

## Local counts and a consistency condition

Write $gR$ for the graph obtained by applying $g$ to the labels of a rook graph $R$. On an ordered pair of grids $i,j$ identify the labels of $j$ with those of $i$ along the direct matching. Let $R,S$ be their internal graphs, also denoting their adjacency matrices. Each path $j\to k\to i$ through one of the other nine grids induces a permutation $g_k$ in $G$. By the common-neighbor counts the multiset $L$ of these nine permutations satisfies

```math
\sum_{g\in L}P_g=2J-I-R-S.
```

Indeed direct matches require one common neighbor and the remaining pairs two. The internal steps at the two ends contribute $R+S$. We can transpose all permutation matrices in the display since the right side is symmetric.

If $R,S$ are complementary, allow every permutation in $G$ as a possible two-step path without any enumeration. In the other cases enumerate all multisets $L$ giving the displayed sum. Call a permutation supported for $(R,S)$ if it is allowed by this rule or belongs to at least one remaining multiset for the ordered pair.

Consider one occurrence $g$ in a multiset for $(R,S)$. Relabel the intermediate grid $k$ by matching to $i$, and denote its rook graph in these coordinates by $T$. The direct map from $j$ to $k$ is $g$. The path $k\to j\to i$ gives $g^{-1}$ on the ordered pair $i,k$. On the ordered pair $j,k$ the labels of $k$ must first be identified with those of $j$ by $g^{-1}$. Thus $k$ has graph $g^{-1}T$ there, and the path $k\to i\to j$ gives $g$. Necessarily

```math
g^{-1}\ \text{is supported for }(R,T),\qquad
g\ \text{is supported for }(S,g^{-1}T).
```

For each occurrence try all $T$ meeting the first condition and test the second. Delete a multiset if even one of its occurrences has no such $T$. Recompute support from the survivors and repeat once. This preserves all genuine solutions by induction, since the two other ordered pairs of any genuine triangle supply support in the preceding round. The test allows different intermediate graphs on different paths and has no distinctness requirement.

## Enumeration and conclusion

[The checker](check_projective.cpp) generates 9T32 by permutation composition. The 5040 labelled rook graphs are generated as in [Section 2 of the alternate chart proof](arbitrary.md#2-alternate-affine-charts). To enumerate ordered pairs take one first graph from each of the six $G$-orbits, then one second graph per orbit of the stabilizer of the first. For each positive residual entry the possible next choices are the permutations covering it that avoid all zero entries. Branch on an entry with the fewest choices. After processing a permutation at this node, later siblings omit it. Its own branch permits repeats. Thus every multiset is considered once, by first choosing its earliest permutation covering the selected entry.

Conjugation by an element of $G$ preserves the conditions. Before pruning, restore all second graphs in the stabilizer orbit by applying one transporter and conjugating all nine permutations. This suffices because the original list was complete, including all its conjugates fixing both graphs. The second support test normalizes $S$ to a first-graph representative by the same rule.

| Step | Count |
| --- | ---: |
| Ordered pair orbits excluding complementary pairs | 16902 |
| Orbits passing the multiset equation | 203 |
| Multisets summed over these representatives | 1625 |
| Entries after restoring second graphs | 3278 |
| Entries after the first support test | 35 |
| Entries after the second support test | 0 |

Hence every pair would have to be complementary. Every closed walk then carries the root rook graph to itself or its complement. Its stabilizer in $H$ has index at most two and is solvable, as a subgroup of the rook automorphism group. This contradicts nonsolvability and completes the proof.

### Replay

From this directory with a C++17 compiler, leave assertions enabled.

```sh
checker=$(mktemp)
g++ -O2 -march=native -std=c++17 -Wall -Wextra -Wpedantic check_projective.cpp -o "$checker"
"$checker"
rm -f "$checker"
```

The two pruning steps use only the support rule. In particular the checker never needs to enumerate decompositions for complementary pairs. The separate [source screen](sources.md) describes related work on the same partition and on the 243-vertex analogue.
