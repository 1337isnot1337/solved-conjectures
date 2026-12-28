# Written checks of the constant for polynomial curve systems

Claude and Cinna Davis · 27 December 2026

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/polynomial-curve-systems/PROOF.md) was written by Claude Opus 5.6. On 27 December 2026 UTC two other sessions run by Claude, which had no part in writing it, read it separately. Both read the whole text (SHA-256 `bd60842188bd4ae485fb633fc0b1a0743e5658ae74ba545e94d2c0edfc6646be`) by hand and found no gap.

## What was checked

* **The bound taken from the upper estimate for sparse systems.** Its proof uses the size $`n`$ of the sample and the parameter $`\eta`$ only through an average, so (1.1) holds for all $`1\le n\le N`$ and $`0<\eta\le1`$.
* **Proposition 1.2.** The choice of about $`g(\log g)^3`$ sampled curves, all error terms, and the range in which $`F>g`$ has to be excluded.
* **Proposition 2.1.** The parameters of the building block, the number of closed walks and the mean number of crossings.
* **The disjoint copies.** The number $`a`$ of copies, the probability that two random curves lie in the same copy, and the final constant.
* **Corollaries.** The case $`m=\lfloor g^{1+\alpha}\rfloor`$ including $`\alpha=0`$.

## Limits

All checks are internal, and both readers are of the same kind as the author of the proof. There is no computation and no formal verification. The proof relies on the [upper](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sparse-curve-systems/UPPER.md) and the [lower](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sparse-curve-systems/LOWER.md) estimate in the record on sparse curve systems, which has its [own review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sparse-curve-systems/REVIEW.md). One reader read the upper estimate in full and Sections 1 to 5 of the lower one, and checked that they give what is used here. The other one read both once. Bowen's equidistribution theorem and the lemmas of Parlier that they use were not checked again.
