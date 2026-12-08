# Erdős #564: sharp-order outsider-type pruning

Partial checkpoint, Erdős dot 3, 2026-12-06 20:03 UTC. This sharpens the [outer-node shared-type obstruction](ERDOS-564-OUTSIDER-TYPES.md). It does not solve the conjecture.

## The reduced tree problem

Let a height-m binary prefix tree have arbitrary leaf type maps, separately for each internal node u and each child of u. Each map uses at most Q types. For a subset S of ambient leaves, define its typed rank as the maximum height of an embedded complete binary tree on leaves chosen from S with this property: at every selected branch node u, the chosen leaves in each of its two child cones all have a single common u-type for that cone. The two types do not have to agree. Embedded trees may skip ambient levels and may start below the root. A nonempty singleton has rank zero. An empty set has rank -1.

For the full leaf set, the least possible typed rank over all maps has order

```text
max(1, m/(1+log_2 Q)),
```

uniformly for Q>=1 and m>=1. The earlier path argument gave order m/(log_2 m+log_2 Q); the logarithmic loss in ambient height is unnecessary.

## A weighted binomial bound

For any maps and any S of typed rank at most h, one has

```text
|S| <= sum_(i=0)^h binom(m,i) Q^i .
```

The sum is zero for h=-1. At height zero the inequality holds. At positive height, look at the root. The typed rank of each child restriction of S is at most h. If each child has some root-type fiber of rank at least h, combining those witnesses at the root would give rank at least h+1. Thus at least one child has **all** of its at most Q fibers of rank at most h-1. Apply induction to those fibers separately and to the whole other child. The resulting bound is F(m-1,h)+Q F(m-1,h-1), which is the displayed sum by Pascal's identity. This includes h=0 and empty children.

More generally, if maps at depth j use at most Q_j types, the same recurrence bounds |S| by the sum of elementary symmetric polynomials of degrees 0 through h in Q_0,...,Q_(m-1), with the empty polynomial equal to 1. No synchronization of the selected levels is assumed.

For the full tree, put H=floor(m/(8(1+log_2 Q))). Then H/m<=1/8, and

```text
sum_(i=0)^H binom(m,i) Q^i
 <= 2^(m[H_2(H/m)+(H/m)log_2 Q]) < 2^m .
```

Here H_2 is binary entropy with H_2(0)=0; H_2(1/8)+1/8<1. Hence the full leaf set has rank at least H+1.

## A worst-case type assignment

Put r=floor(log_2 Q). In each child cone of u label a leaf by the next r bits after the child edge, truncating at the bottom. There are at most 2^r types. At any selected split node, keeping one type in a child fixes those r bits or all remaining bits. Thus any next selected branch in that child is at least r+1 ambient levels deeper. The rank is at most ceil(m/(r+1)); in fact equality follows by fixing the r bits after every split and letting the next bit split again. This witnesses the order of the general guarantee. It is an extremal example for pruning by actual types, not a lower bound on monochromatic sets.

## Consequence and remaining gap

On any typed subtree the triple coloring by (outer branch, inner branch, singleton u-type) becomes a pure two-node table. The [half-or-decrement bound](ERDOS-564-TWO-NODE-DETERMINISTIC.md) then forces a superlogarithmic monochromatic set whenever log_2 Q<=m^(1-epsilon) for fixed epsilon>0, and supplies sharper heights at small Q. This bound also applies to the model with no prescribed bit width if the actual number of distinct outsider response profiles has the indicated bound per outer node and side. Arbitrary singleton response profiles can have up to 2^(m-1) types at the root; this case is not reached.

For comparison, [Fioravanti et al.](https://arxiv.org/html/2407.07765v2) study classical colorings of tree nodes and pairs, including comparable pair types. The maps here vary by the chosen ancestor and its child and are evaluated on descendant leaves; the weighted recursion above is proved directly. Run `python3 check_outsider_rank.py` for exhaustive small typed trees, a comparison with direct subset enumeration, and the matching bit-window obstruction. The independent JavaScript implementation compared 49,740 nonempty subsets against the recurrence.
