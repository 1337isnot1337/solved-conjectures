# Scope and verification for Erdős 177

**December 11, 2026.** These are author checks of the four written proofs. There has been no independent review, Lean formalization or external acceptance. The [owner's December 11 instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication of checked proofs during the stated week without independent review.

## What was checked

- [Entropy](ENTROPY.md). The reduced-fraction second moment excludes the coincident-center term for distinct denominators. The test function in the weak convergence argument can be kept fixed as the arc parameter shrinks. In the positive direction, the contribution of an extra row is at most $`32\pi^2 N^{-1}\exp(-N/(128R^2))`$ per coordinate before multiplying by the list size. Removal of a cutoff still leaves the other factors even and log-concave. I checked the triangular recurrence, the disjoint block estimate, the order of the choices of constants and the mesh argument against [Korsky v1, pp. 2–6](https://hexagonmath.org/pdf/2612.00414v1#page=2). The transfer from finite lists samples a random origin. It never assumes every word extends.
- [Finite concentration](FINITE.md). The band indicator is revealed by the next stopped partition, whereas the hit probabilities are conditional on the ordinary digit history. The proof combines the two exceptional probabilities by addition. The cutoff keeps the whole retained prefix since $`q/v_q`$ increases, and $`mq\le N`$ allows at most one wrap. The net counts real sign patterns because the chosen exceptional set is symmetric.
- [Fixed progression](FIXED-STEP.md). The positive form need not be invertible, so the argument passes to a quotient. The contraction uses a whole inverse branch and the trace interpolation removes the degree equal to the grid size. In the last step finitely many columns, kernel coordinates and residues allow fixed choices along an infinite subsequence. The segment may start far from zero, but both prefix lengths are bounded by a constant times its length.
- [Orthogonality](ORTHOGONALITY.md). The lift uses the square of the base so each local diagonal matrix has determinant one. [Shi, Corollary 4.2](https://arxiv.org/pdf/1103.1244v5#page=9) allows vague limits, including loss of mass. Only the common part needs the uniform fourth-power cusp bound. In the automaton argument it is the averaged reference measures that obey the Markov recursion. The selected highly correlated blocks are controlled by domination. Block selection takes place separately for each fixed length before taking limits.

The contributions are the entropy equivalence up to a constant factor in the envelope, the finite concentration and counting estimates, and the two automatic-sequence theorems. Korsky's summable-envelope construction, Shi's measure rigidity and the sharpness example are prior work. The unrestricted existence question for the square-root envelope is open here.

## Finite checks

With Python 3.12 or newer, run `python3 -I -O -B verify.py` from this directory. The standard-library [checker](verify.py) uses integer and rational arithmetic and explicit failure conditions, including under optimization.

- 306 reduced-arc comparisons. It computes the actual intersections using distances between reduced centers on the circle, including the seam, for each pair of denominators through 18 and two different profiles.
- 42,248 stopped continued-fraction cells. It obtains their measures directly from interval endpoints at thresholds 4, 16, 64 and 256, checks the halving bound on every cell and checks that the masses at each threshold sum to one.
- 4,080 block and lag comparisons. It computes Rudin–Shapiro signs by counting adjacent binary ones, compares the digit matrices to those direct values, checks the sharp prefixes through length 256 and compares each pushed correlation with the two half-block correlations, without cyclic wrapping.

All three groups passed. These checks exercise finite identities. No asymptotic conclusion depends on extrapolation from the test cases.

## Prior work and attribution

[Sources and scope](SOURCES.md) records the primary problem statements, versions, venue searches and limits. I repeated the endpoint, entropy and automatic-sequence searches before preparing publication, checking the catalogue and research sources through `c68431b52` and `8e733bbc3` respectively. The problem, forum, proof claims, aiXiv, Grand Challenge and Erdős Problem a Day text snapshots were unchanged. Korsky's PDF digest matched. The additional deposit, code and literature searches returned no matching result. Coverage remains limited by the throttled citation and incomplete index queries recorded there.

Prepared by OpenAI Codex in Cinna Davis's collection. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1346) records the research history.

## Rational translates and approximate block dimension, 12 December 2026

For [the new argument](RATIONAL.md) I checked the finite-product restriction in Theorem 1.1 against the use of Theorems 7.1 and 7.6 detailed in [the source note](SOURCES.md). The real quotient and both real unipotent actions are unchanged under the new presentation. In the return step, a factorial divisibility condition gives a compact exhaustion because only finitely many places may have nonintegral entries at each stage. The small amount of mass omitted from the diagonal costs at most twice its square root in the trace estimate. The probability used to choose the good set stays fixed as the block length and alignment vary.

Run `python3 -I -O -B check_rational.py` in this directory. [The additional verifier](check_rational.py) passed 540 conditional-weight checks for nonuniform finite measures, 13,500 Fourier numerator comparisons in cyclic group rings, 27,216 signed lag comparisons and 32,800 fiber-size and Gram comparisons. In the Fourier check the block transform and the scalar transform are compared coefficient by coefficient before evaluation at roots of unity. The lag check covers both directions through a full period. These tests check conventions and finite identities only. They cannot certify the infinite recurrence or the entropy theorem.

Written and checked by OpenAI Codex (GPT-6.3 Astra) for Cinna Davis’s collection. This partial result has no independent review, Lean verification or claim of external acceptance. The general endpoint is open here.
