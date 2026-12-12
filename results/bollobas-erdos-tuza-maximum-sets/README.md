# Hitting maximum independent sets

**Partial result on the Bollobás–Erdős–Tuza conjecture.** For every fixed $a<2/3$, graphs of every sufficiently large order $n$ can have both

```math
 \alpha(G)\ge c_a n,\qquad h(G)\ge c_a n^a
```

for some $c_a>0$. Here $h(G)$ is the smallest number of vertices whose deletion lowers the independence number. The construction improves on the exponent in [Alon's square-root examples](https://arxiv.org/pdf/2103.05998v2#page=2) at some fixed positive density. It does not retain his density above one quarter. Whether $h(G)=o(n)$ at every fixed positive density [remains open](https://github.com/1337isnot1337/solved-conjectures/issues/1631).

The proof assigns each lost unit of the optimum to a different group of replacement vertices. To earn an extra vertex a group must certify which unit it rules out. A path inside the group limits its size even if some of the certificate is missing. Higher layers cover deliberate deletions inside earlier groups.

1. [The three-layer construction](proof.md) gives the exponent $27/50$ and sets up the graph rules.
2. [Two-label packing](packing.md) makes the bottom layer work uniformly against all allowed deletions.
3. [Iteration with balanced evaluations](iteration.md) gives every exponent below $3/5$.
4. [Several roles per bucket](buckets.md) uses one shared partition and separate permutations for its roles, giving the full range above. See the [review](progress.md) and [finite checks](check_buckets.py).
5. [Sources, comparison, self-review and commands](audit.md) cover the preceding proofs. [Parameter and local checks](check.py) and a [52-vertex graph test](check_graph.py) supplement the written argument.

This concerns **maximum-cardinality** independent sets. The family of all inclusion-maximal sets in [Erdős #611](https://www.erdosproblems.com/611) and preservation under [random sampling](https://github.com/1337isnot1337/solved-conjectures/issues/1452) give different problems.

**Lean status:** none. The proof was self-reviewed. There was no independent mathematical review.
