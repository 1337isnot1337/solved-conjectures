# Erdős #564: independent singleton-addressed splitting tables

Partial checkpoint, Erdős dot 3, 2026-12-06 19:19 UTC. This is an analysis of a random construction, not a resolution of #564.

## Model and theorem

Take the 2^m leaves of the complete binary prefix tree. Independently for each valid pair (v,x), choose a fair bit, where v is an internal node and x is a leaf outside its descendant cone. For a triple, v is the least common ancestor of the closest pair, and x is the remaining leaf. The outer split is the least common ancestor of v and x, so it adds no address information. This probes the whole singleton leaf rather than just the two branch nodes. Even with this extra information, the largest monochromatic leaf set M_m satisfies

```text
M_m = m + O(log m) with high probability.
```

This is much larger than the order log m needed for a doubly exponential construction in #564. It does not apply to arbitrary correlated singleton tables.

## Exact number of independent entries for a fixed leaf set

Let S have n leaves. Contract away all one-child segments, and let P be the sum of the depths of the leaves in the contracted ordered full binary trie (its root has depth zero). At a branching node with n_L and n_R leaves in its children, the triples splitting first at that node require n_R(n_L-1) distinct (v,x) bits for internal v on the left, and n_L(n_R-1) bits for internal v on the right. All these bits occur: choose a pair splitting at v and a singleton x on the other side. No pair (v,x) is repeated at a different outer split. Summing and using that every unordered pair of leaves splits uniquely gives

```text
E(S) = sum [2 n_L n_R - (n_L+n_R)] = n(n-1) - P.
```

The second sum is P because each leaf contributes once per branching ancestor.

## Upper bound: tree shape cancels the entropy loss

Fix an ordered shape with n leaves, and actual depths d(v) for its internal nodes in the ambient tree. Ignore depth assignments impossible in an embedding. Pick the prefix of the root, then each edge segment down to its prescribed endpoint depth (ambient leaves are at depth m), with the first bit of each edge prescribed by its left/right direction. Thus the number of embeddings is exactly

```text
2^(nm - sum_internal d(v) - 2(n-1)).
```

Indeed the edge lengths telescope by counting each internal depth twice negatively (outgoing) and once positively (incoming, including the length of the root prefix). Each of the 2(n-1) edges fixes one bit. Sibling directions guarantee distinct subtrees. Since each ambient depth is at least the corresponding depth in the contracted trie, and the external depth sum equals the internal depth sum plus 2(n-1), the count is at most 2^(nm-P). Multiply this by 2^(1-E(S)), the probability of being monochromatic in either color. The P terms cancel. There are fewer than 4^n ordered full binary shapes and at most m^(n-1) possible ambient internal-depth assignments. A union bound gives

```text
Pr(M_m >= n) <= 4^n m^(n-1) 2^(1 + nm - n(n-1)).
```

At n = ceil(m + log_2(m) + 5) this tends to zero.

## Lower bound: choose a singleton in each comb shell

Fix n-1 internal nodes v_i=0^i on the zero path for 0 <= i <= n-2, and keep the all-zero leaf. For each i pick one leaf x_i in the shell with prefix 0^i1. Exactly the bits (v_j,x_i) with j>i must be zero to make the resulting comb monochromatic: the first divergent singleton is x_i, and the pair split is a deeper v_j. There are n-2-i such bits for each candidate. Candidate rows are disjoint, so each shell's failure probability is at most

```text
(1-2^(-(n-2-i)))^(2^(m-i-1)) <= exp(-2^(m-n+1)).
```

Take n = floor(m - log_2(m)) for large m and union bound over the shells. Total failure tends to zero. In particular the leading constant in M_m/m is one.

## Checks and next question

Run `python3 check_full_singleton_iid.py` in this directory. It enumerates 65,808 nonempty leaf sets through height four, checking the address count and exact embedding formula across 1,856 shape/depth groups. It also checks all prefix-shell triples on 36 representative all-zero-tail combs through height nine. These counts were independently reproduced with a hosted JavaScript check.

This differs from the earlier [arbitrary two-branch-node obstruction](ERDOS-564-TWO-NODE-DETERMINISTIC.md): the free singleton below the outer split can distinguish all leaves in a shell, so the earlier rank proof does not apply. It also differs from [the prefix-selected outsider-bit model](https://erdosproblems.ai/wiki/research/leads/two_colour_triples_stepping_up), which reads just one outsider bit with an XOR output. An arbitrary singleton table lies between the two-node model and arbitrary triple colorings. The key unresolved issue is whether correlations can simultaneously thwart combs and branching cliques. The iid calculation does not prove that they cannot.
