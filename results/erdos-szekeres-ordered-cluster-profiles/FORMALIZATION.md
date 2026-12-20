# Lean formalization of the ordered-cluster gluing

The Lean module `ErdosSzekeresClusterProfiles` formalizes the main theorem of [PROOF.md](PROOF.md). It covers exact cap, cup and convex-position gluing for ordered clusters, and the two threshold corollaries that follow from it. The module has no `sorry` and no custom axioms. Every main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/ErdosSzekeresClusterProfiles.lean)

## Definitions

- Points are elements of $`\mathbb{R}\times\mathbb{R}`$. `orient p q r` is the determinant $`(q_1-p_1)(r_2-p_2)-(q_2-p_2)(r_1-p_1)`$.
- `IsChain σ S` says that every triple of $`S`$ in strictly increasing x-order has orientation of sign $`\sigma`$. A cap (`IsCap`) is the case $`\sigma=-1`$ and a cup (`IsCup`) is the case $`\sigma=1`$. The module proves the slope reading (`orient_neg_iff_slope`) and the equivalence with the condition on x-consecutive triples (`isChain_iff_consecutive`). The second matches the written definition by consecutive slopes.
- `ConvexPosition S` is Mathlib's `ConvexIndependent ℝ` on $`S`$. By `convexPosition_iff` this is the condition $`p\notin\mathop{\mathrm{conv}}(S\setminus\{p\})`$ for every $`p\in S`$.
- `maxChain σ X` and `maxConv X` are the largest sizes of a $`\sigma`$-chain and of a convex-position subset of a finite set $`X`$.
- `OrderedCluster` packages the following data and hypotheses:
  - a finite set $`P`$ with distinct x-coordinates, in general position (no three distinct points have orientation $`0`$);
  - block labels `blk : ℝ × ℝ → ℕ` that are monotone in x, so the blocks are consecutive in x-order;
  - uniform mixed orientations: two x-ordered triples with the same block labels, not all equal, have orientations of the same sign;
  - a representative `rep j` in each block $`B_j`$.
- `TestsPass σ L j` holds when both expansion tests of block $`j`$ pass in the list $`L`$. These are the mixed orientation of the predecessor in $`L`$ followed by two points of $`B_j`$, and of two points of $`B_j`$ followed by the successor. `chainWeight σ L j` equals `maxChain σ (B j)` if both tests pass and $`1`$ otherwise.
- For a set $`S`$ of block indices with first index `lo S` and last index `hi S`:
  - `Up S j`: the representative triple $`(\mathrm{lo},j,\mathrm{hi})`$ is a cap.
  - `Ulist S` and `Dlist S`: the upper and lower lists.
  - `EndUpL S` and `EndUpR S`: the mixed types $`(i,i,k)`$ and $`(i,k,k)`$ are caps.
  - `ExpandsUp S j`: block $`j`$ expands on the upper side.
  - `convWeight S j`: the chain weight of $`j`$ in the list on its expanding side.
  - `Feasible S`: the upper representatives form a cap and the lower representatives form a cup.

## Main theorems

- `OrderedCluster.chain_exact`: let $`L`$ be a set of block indices. Every $`\sigma`$-chain that meets exactly the blocks of $`L`$ has a $`\sigma`$-chain of representatives and at most $`\sum_{j\in L}`$ `chainWeight σ L j` points. If the representatives of $`L`$ form a $`\sigma`$-chain, then some $`\sigma`$-chain meeting exactly those blocks attains this sum.
- `OrderedCluster.maxCap_eq` and `maxCup_eq` (from `maxChain_eq`) give the longest cap and the longest cup in $`P`$. Each is the maximum, over nonempty index sets whose representatives form a cap (respectively a cup), of the weight sum.
- `OrderedCluster.conv_exact` is the written exact statement. Let $`S`$ have at least two block indices. A convex-position subset of $`P`$ that meets exactly the blocks of $`S`$ forces `Feasible S` and has at most $`\sum_{j\in S}`$ `convWeight S j` points. If $`S`$ is feasible, some convex-position subset meeting exactly those blocks attains this sum.
- `OrderedCluster.maxConv_eq`: `maxConv P` is the maximum of the one-block values `maxConv (B j)` and of the weight sums over feasible $`S`$ with at least two blocks.
- `OrderedCluster.threshold_of_convex_quotient` covers the compatible convex quotient. Suppose there are at least two blocks, the representatives are in convex position, and every block passes the tests of its assigned list with its outward cap or cup number equal to `maxConv (B j)`. Then the local bounds $`|B_j|\le 2^{C(B_j)-1}`$ imply $`|P|\le 2^{C(P)-1}`$.
- `OrderedCluster.threshold_of_profile_bound` is the arithmetic and gluing part of the Baek–Balko class. Suppose the representatives are in convex position, every block passes the tests of its assigned list, and $`P`$ has no $`k`$ points in convex position. Then the block bounds $`|B_j|\le F_{k-2}(s_j)`$ imply $`|P|\le 2^{k-2}`$, where $`s_j`$ is the outward chain length (`outward j`).
- The combinatorial inequalities used above:
  - `two_pow_pred_add_le` and `sum_two_pow_pred_le`: $`\sum_i 2^{a_i-1}\le 2^{\sum_i a_i-1}`$ for positive $`a_i`$.
  - `F_superadditive`: $`F_N(a)+F_N(b)\le F_N(a+b)`$ when $`a+b\le N+1`$, where $`F_N(s)=\sum_{j\lt s}\binom{N}{j}`$.
  - `sum_F_le_two_pow`: $`\sum_i F_N(s_i)\le 2^N`$ when $`\sum_i s_i\le N+1`$.

**Lean excerpt**

```lean
theorem conv_exact (S : Finset ℕ) (hSI : S ⊆ K.idx) (hS2 : 2 ≤ S.card) :
    (∀ T ⊆ K.P, ConvexPosition (T : Set Pt) → T.image K.blk = S →
        K.Feasible S ∧ T.card ≤ ∑ j ∈ S, K.convWeight S j) ∧
    (K.Feasible S → ∃ T ⊆ K.P, ConvexPosition (T : Set Pt) ∧ T.image K.blk = S ∧
        T.card = ∑ j ∈ S, K.convWeight S j)
```

## Geometric ingredients proved in Lean

- `isChain_side_of_convexPosition` gives the necessity direction of the hull description. In a convex-position set with distinct x-coordinates in general position, the extreme points together with the points above (respectively below) the chord form a cap (respectively a cup). A violating triple would put a point inside the convex hull of four others.
- `convexPosition_of_cap_cup` gives sufficiency. A cap above the chord and a cup below it, sharing the extreme points, form a set in convex position. Each point is separated from the others by an explicit linear functional.

## Scope

The module covers the exact gluing theorem of PROOF.md in both directions, for caps, cups and convex position, together with the overall maximum formula. It also covers the compatible-convex-quotient threshold corollary and the inequality chain of the Baek–Balko section.

Not covered:

- Baek–Balko Theorem 8 is an external published result. `threshold_of_profile_bound` takes the per-block bound $`|B_j|\le F_{k-2}(s_j)`$ as an explicit hypothesis.
- The realizable-substitution construction (shear and compression placement of blocks) is not formalized. The same holds for the geometric recipe that builds compatible quotients from strictly supporting lines, and for the hereditary closure under deletion.
- The dynamic-programming remarks are not formalized. They are an equivalent reformulation and not a claim of the theorem.
- `threshold_of_convex_quotient` and `threshold_of_profile_bound` assume at least two blocks. With one block the conclusion is just the assumed local bound (or Baek–Balko Theorem 8), so nothing is lost.
- `IsChain` and `maxChain` are defined for arbitrary point sets and inspect only triples in strictly increasing x-order. Outside a cluster, points sharing an x-coordinate would therefore not be excluded. Every theorem above applies them only to subsets of `K.P`, whose x-coordinates are distinct by the field `xinj`, so the stated results are unaffected.
- The further results linked from the [landing page](README.md) are not covered: arbitrary slopes, weighted obstructions, quota rigidity and the recursive joint profile.

The unrestricted Erdős–Szekeres conjecture remains open.
