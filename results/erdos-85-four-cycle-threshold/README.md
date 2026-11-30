# Erdős’s four-cycle threshold conjecture

**Related earlier work (note added 29 November 2026).** Walters and collaborators' Erdős 85 Lean development, [release `erdos85-paper-v1`](https://github.com/rjwalters/lean-genius/blob/erdos85-paper-v1/proofs/Proofs/Erdos85BinarySquareRegularParity.lean) of 12 October 2026, already proves without `sorry` that in a regular candidate every component of the leave, their second-order defect graph, has order divisible by $`q`$ and contains exactly $`|C|/q`$ neighbors of every vertex. Cite that work for these component-balance identities. The affine-polarity deletion bound is not in it.

**Lean status:** none.

For an even integer $`q`$, each leave component of a $`q`$-regular four-cycle-free graph on $`q^2`$ vertices has at least $`2q`$ vertices. For powers of two $`q\ge1024`$, any such graph requires more than $`q^{3/2}/100`$ edge deletions from the standard affine polarity graph. The same distance bound applies to the stated affine truncations in even-order planes. The eventual monotonicity of the Erdős threshold and the existence of such regular graphs at infinitely many powers of two remain open. [Original question](https://www.erdosproblems.com/85)

[Polarity deletion bound](PROOF.md) · [Leave-component theorem](LEAVE.md) · [Independent review](AUDIT.md) · [Path-count verifier](check_affine_paths.py) · [Research issue #835](https://github.com/1337isnot1337/solved-conjectures/issues/835)

If you use this result, please credit the problem authors and Cinna Davis’s proof, and cite [the project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-85-four-cycle-threshold/PROOF.md).
