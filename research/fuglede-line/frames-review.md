# Written checks on prime-power zeros from dense Fourier frames

27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037>

An independent OpenAI Codex session read the combined proof at SHA-256 `95203287dc2c4a018e63e231dcbf00aaf6aa27f016a2a519a299a69243c9ad55` with the stated odd-prime decomposition as input. The reader checked the trace of the compressed form in a nonorthogonal basis, the equality conditions, the reduction modulo two and the preserving of $`h/s`$ in both steps of the induction. No gap was reported.

Five other OpenAI Codex sessions had read the three constituent arguments separately.

* Two checked the argument for an odd prime and the frame lemma. In particular the span of the full column orbits and its orthogonal complement both reduce the row and column digit selectors. The Fourier copies on the remaining space are therefore subject to the same norm test. One reader suggested specifying the family to which the missing column is appended. The integrated proof does so.
* Two checked the binary proof, including the first frame lemma used in the last step. They verified that equality of the trace bounds gives the full-weight support, the vector identity on $`W`$ and the inclusion $`SW\subseteq F`$. They checked that swapping the two colours is permitted for each translated pair separately. At the endpoint only full-weight terms enter $`2Px`$, making its coefficient $`3/h`$ compatible with reduction modulo two. Both readers also checked the positive diagonal metric obtained by summing over the joint eigenspaces.
* One checked the induction given the two first-layer results, including the case $`v>n`$, projection of full orbits and the numerical statement for reciprocal density $`12`$.

The check covers the counts of pure zeros under the stated inequalities. Mixed zeros and the general common-complement problem remain outside that conclusion. The checks do not establish priority or a formal verification.
