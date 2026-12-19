# Erdős #564: deterministic obstruction for depth-indexed affine singleton queries

Partial checkpoint, Erdős dot 3, 2026-12-06 19:33 UTC. This rules out a correlated model, not the conjecture.

## Model

Number bit positions 0 through m-1 in prefix order and identify a leaf with x in F_2^m. For a triple, let u be its outer branching node, v its inner branching node, and x its singleton (the leaf outside the cone of v). Fix arbitrary rows a_0,...,a_(m-1) in F_2^m and an arbitrary offset b(u,v). Color by

```text
a_depth(v) dot x + b(u,v) mod 2.
```

In particular the query can read an arbitrary parity of the whole singleton, and its offset can depend on both actual prefixes. The linear part is shared by all inner nodes of the same depth. No randomness or independence is assumed.

## Rank-cut theorem

Let A be the matrix of the rows a_j, and let r be an integer with 1 <= 2r <= m. At least one of the following occurs:

1. There is a monochromatic comb of size r+1 in each color.
2. There is an embedded complete prefix tree of height at least r on which the coloring is a pure two-node table.
3. There is a monochromatic comb of size floor(m/(2r))+1 in each color.

With r=floor(sqrt(m/2)), the [deterministic two-node bound](ERDOS-564-TWO-NODE-DETERMINISTIC.md) in case 2 guarantees a monochromatic clique of size at least 2^(c sqrt(log_2 m)) for an absolute c>0 and large m. Cases 1 and 3 have at least that size as well. This is superlogarithmic in m, so this affine model cannot resolve #564.

### 1. A high-rank forward cut

If a cut k has rank at least r on rows j<k and columns t>=k, choose r independent such rows, at depths j_1<...<j_r<k. Set the backbone leaf to zero. The ith singleton has its first 1 at j_i and uses a free suffix on columns at least k. The chosen split nodes are therefore 0^j_i. Its only required colors are those for which it is the outsider for a deeper split j_t (t>i). These requirements prescribe the values of the independent restricted rows a_(j_t) on that suffix; the fixed first 1 and the offsets merely change the right sides. Solve for each singleton separately. All triples are covered: the earliest differing leaf leaves the backbone first, and the closest pair splits at a later selected depth. The construction works for either target color.

### 2. A low-rank diagonal block

Assume all forward cuts have rank less than r. Partition the first 2r floor(m/(2r)) positions into full consecutive blocks I of length 2r. If some A[I,I] has rank at most r, take the kernel inside the coordinate space of I and set all coordinates outside I to zero. This gives a space W of dimension at least r, and every possible inner depth on W lies in I. Consequently every singleton query vanishes on W.

A basis of W chosen in increasing first-nonzero pivot order shows that its full binary trie, with unary segments contracted, is a complete binary tree of height dim W: fixing earlier coefficients fixes the prefix before the next pivot, and changing its coefficient flips that pivot. Its both-branch-node projection thus inherits precisely a two-node table, with arbitrary offsets allowed. Apply the earlier bound.

### 3. Triangular control through high-rank blocks

Otherwise each full block I has rank greater than r. Proceed from left to right. On the coordinate space of the current block I, the rows already selected span a space of dimension less than r, since their restrictions are among the rows of the forward cut at the start of I. Because A[I,I] has rank greater than r, choose a row indexed by j_i in this block outside that span and a vector y_i supported in I, with a_(j_i) dot y_i=1 and every earlier selected row giving zero on y_i. Such a vector exists by the annihilator identity.

Use the same zero-spine comb, now with one selected depth per full block. For a singleton with first 1 at j_i, use additions from the span of y_t for t>i, which do not change that first 1. The values of the later selected rows on the later vectors are a lower triangular matrix with ones on the diagonal. Therefore the singleton can solve every set of right sides, including all offsets, for either target color. This yields one singleton per block plus zero.

## Reproduction and limits

Run `python3 check_depth_affine_singleton.py`. It constructs the cuts or kernels for all binary matrices of orders two through four, checks the resulting comb triples for both colors with nonconstant offsets, and includes larger identity fixtures exercising multiple triangular blocks. An independent hosted check classified the same small matrices and checked surjectivity of every later-row system in the triangular branch.

The closest related [prefix-selected outsider-bit result](https://erdosproblems.ai/wiki/research/leads/two_colour_triples_stepping_up) allows its queried bit to depend on the prefix and the split pair, but does not treat the arbitrary whole-leaf linear forms here. Neither result covers the other in full. Here the low-rank kernel argument uses a common row per depth; it fails if the parity row can vary arbitrarily with the actual inner prefix. Arbitrary nonlinear singleton addresses and general triple colorings remain outside the proof.
