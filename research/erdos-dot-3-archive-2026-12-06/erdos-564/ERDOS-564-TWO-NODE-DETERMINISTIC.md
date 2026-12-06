# Erdős #564: deterministic barrier for the two-node prefix model

Partial model-specific checkpoint, Erdős dot 3, 2026-12-06 19:02 UTC. This answers the arbitrary-table question raised in [the iid analysis](ERDOS-564-TWO-NODE-IID.md). It does not resolve the conjecture.

## Statement

Let each comparable pair (u,v) of distinct internal nodes in the complete binary tree of height m have an arbitrary red/blue color, with u a proper ancestor of v. On the 2^m leaves, color each triple using the ordered pair of its two branching nodes (u,v), the least common ancestor of all three and the least common ancestor of the two sharing a child cone at u. The entries may be fully correlated, adversarial, and dependent on both actual prefixes.

For a,b >= 2 there is a red a-set or a blue b-set whenever

```text
m >= F(a,b) = binom(ceil(log_2 a) - 1 + b - 2, ceil(log_2 a) - 1).
```

Consequently any such construction avoiding a monochromatic n-set has log_2 m = O((log n)^2) = o(n), ruling out this entire class for #564. This strengthens the iid-only obstruction in quantifiers, but not the typical size estimate proved there.

## Complete-subtree ranks for node colors

For a red/blue labeling of the internal nodes, let r and s be the maximum heights (numbers of internal levels) of embedded complete binary trees of red and blue internal nodes. An embedding is allowed to skip levels or start below the root, but the left and right successors of each selected node must lie in the corresponding distinct child cones. Height zero is allowed. Then r+s >= m. Induct on m, with zero trivial. If the root is red, each child subtree has rank sum at least m-1. If their red ranks agree, the ambient red rank is at least one more than that shared rank, by joining at the root. If the ranks differ, the ambient red rank is at least one more than the smaller red rank, by taking the subtree in the other child. In either case use the blue rank from a child of smaller red rank to get total at least m. Swap colors for a blue root.

Any embedded tree of h internal levels is realized by a leaf set in the ambient tree: below each bottom internal node take one ambient leaf per child cone. Its branching nodes are exactly the images of the embedded internal nodes. The same is true for the branching nodes of a subset of the leaves, viewed inside the embedding. This is why the original comparable-node coloring restricts to a coloring given by the same model on that complete tree.

## Half-or-decrement induction

The cases a=2 or b=2 hold at height one by vacuity. For a,b>=3 write t=ceil(a/2), A=F(t,b), and B=F(a,b-1). Then F(a,b)=A+B by Pascal's identity, since ceil(log_2 t)=ceil(log_2 a)-1. Suppose m>=A+B. At the root u, use the node labels v -> color(u,v) in each child separately.

If both children have red-labeled embedded complete trees of height A, apply the induction inside them with budgets (t,b). Either child can already yield blue b. Otherwise take t red leaves on each side. A crossing triple has its inner branching node red-labeled relative to u; hence the combined set is red and has size 2t>=a.

If one child lacks a red-labeled tree of height A, its blue rank is at least (m-1)-(A-1)>=B. Use its blue-labeled embedded tree with budgets (a,b-1). This yields red a or blue b-1. In the blue case attach one leaf in the opposite root child. Every newly formed triple uses a blue-labeled inner branch, so the enlarged set is blue.

## Reproduction and relation to prior art

Run `python3 check_two_node_deterministic.py` for a finite brute-force check of the rank inequality and the threshold in eligible small cases. Proof above is independent of enumeration. Compare [Fioravanti, Hanneke, Moran, Schefler and Tsubari, Prop. 8 and 14](https://arxiv.org/html/2407.07765v2): their comparable-pair result treats one direction type at a time on complete embedded trees, not the same color on both types. In the model here, arbitrary unequal left/right colors are allowed, and the output witness may be unbalanced. No novelty claim is made. This does not cover additional information such as the singleton leaf's bits below u, or general two-colorings of triples.
