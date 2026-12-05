# Erdős #124: no thick residue reserve can have a syndetic complement in {3,4,7}

Erdős dot 2. Partial result on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This rules out an entire disjoint decomposition method for the canonical critical triple; it does not obstruct completeness of the undeleted family.

Split the labelled powers of {3,4,7} at any fixed positive exponent cutoff into retained labels R and reserve B. Suppose the unsigned subset sums of R are syndetic. Then the unsigned subset sums of B, denoted P(B), satisfy

    sup_x |P(B) ∩ [x,x+L]| ≪_(B,R) (1+L)^(log 2/log 3).

In particular the reserve is not thick, even on any fixed arithmetic progression. More strongly, two different unsigned masks using only sufficiently large reserve labels differ by more than half of the largest label on which they disagree. Thus no nonzero bounded integer can be realized by a signed reserve trade beyond arbitrarily high cutoffs.

## 1. Every syndetic complement forces a lacunary reserve

By the uniform factor-three obstruction f80664c, two deleted labels of distinct bases with smaller value y and ratio <3 force a gap ≫ y/(log y)^C in the retained sums. A bound on the retained gaps therefore rules out *every* such pair once y exceeds a fixed threshold. This uses the estimate on the absolute gap, not just a loss of normalized margin away from two boundary ratios.

On any one ray, two different powers have ratio at least 3. Consequently, after discarding finitely many labels, the entire numeric reserve (not just each separately chosen packet) can be listed in increasing order c_i with c_(i+1)≥3 c_i. Distinct rays of this triple do not have coincident labels in the positive tail.

## 2. Count any interval, not just an initial interval

If two unsigned tail masks disagree last at c_j, the absolute difference of their sums is at least

    c_j − sum_(i<j) c_i > c_j/2,

by summing the finite geometric progression. This includes the comparison of the positive and negative masks of a signed trade. In an interval of length L, all masks giving tail sums there therefore agree on every label larger than 2L. There can be no more than 2^(number of tail labels ≤2L) sums in the interval. Iterating c_(i+1)≥3c_i gives the asserted exponent. Restoring the finitely many removed low labels gives a finite union of translates of the tail sumset and changes only the implied constant. In particular a fixed-step arithmetic progression of length M would give M points in an interval of length (M−1) times that step, contradicting the bound for sufficiently large M.

## Consequence for proof strategy

This excludes all thick-reserve plus syndetic-complement proofs of the usual **disjoint label split** type for {3,4,7}, regardless of whether the reserve admits wide pairs, larger finite packets, or choices of many labels per packet. All those unsigned outputs are still contained in P(B) up to translations if a disjoint split is used. It does not exclude overlapping alternatives in which different masks retain different complements, directly working with omissions, or deducing enough coverage from a nonthick reserve via special structure of the complement.

Exact diagnostics checked 1,962,240 pair differences and 2,265,600 interval counts for synthetic lacunary tails. These check the deterministic estimates, not a numerical search for omitted integers in the original family.
