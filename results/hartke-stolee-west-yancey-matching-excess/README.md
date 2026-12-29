# Hartke–Stolee–West–Yancey matching-excess conjecture

**Proved.** The edge surplus for graphs with exactly $p$ perfect matchings tends to infinity as $p$ grows. The proof gives a uniform lower bound of order $\sqrt{\log p}$ for both $c_p$ and the minimum over its tail. This answers Conjecture 9.15 in the [public author manuscript](https://dwest.web.illinois.edu/pubs/perfmat.pdf#page=21).

**Later improvement.** [Lu and Yang, Theorem 1.11](https://arxiv.org/html/2612.03436v1) give $`m_p\ge(\log_3 p)/3`$ for every $`p\ge2`$, where $`m_p`$ is the tail minimum. This improves the square-root logarithmic growth rate proved here. On the same page, [Corollary 1.7](https://arxiv.org/pdf/2612.03436v1#page=3) proves the proposed upper bound $`c_p\le C_p`$ for every positive integer $`p`$.

A single deleted edge in a directed path-count gadget turns powers of two into multiples of a Mersenne integer. Binary long division forces many selected return edges even when $p-1$ itself has few binary ones.

- [Complete proof](PROOF.md)
- [Primary sources and review](AUDIT.md)
- [Exact supplementary checks](verify.py)
- [Discovery and review, issue #387](https://github.com/1337isnot1337/solved-conjectures/issues/387)


- [Complete Lean formalization and statement correspondence](FORMALIZATION.md)
- [Lean import root](../../lean/Conjectures/HartkeMatchingExcess.lean)
- [Independent mathematical review](LEAN_REVIEW.md)
- [Independent source-statement review](STATEMENT_REVIEW.md)
- [Exact verification receipt](https://github.com/1337isnot1337/solved-conjectures/blob/8ee7de041cd5/docs/verification/lean-hartke-matching-excess-complete-20261124-162051/receipt.json)

The full conjecture and recorded quantitative bounds are Lean verified for all matching counts. The 22-module closure passed strict source builds, the complete owned/private axiom audit and exact stock-kernel replay. The written proof does not rely on finite checking. Aggregate dependency-artifact, hosted and deployment obligations are tracked separately in [#563](https://github.com/1337isnot1337/solved-conjectures/issues/563). No external refereeing or exclusive priority is claimed.

## Prove2Me submissions

- [Eventual max counts, quantitative excess, and tail-minimum divergence](../../integrations/prove2me/missions/hartke-stolee-west-yancey-matching-excess/goal.lean) · [Lean port](../../integrations/mission-proofs/live/hartke-stolee-west-yancey-matching-excess.lean) · [@vincentmele](https://prove2.me/submissions/3bd8a306-65d6-4306-8cef-e3f293f76de4) · 2026-12-20. Cinna Davis recorded the proof. @vincentmele ported the repository’s Lean development and identified the extremal counts on the two vertex representations. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/63769c6281f5d47c3a71d7af4c062648b277f25b/lean/Conjectures/HartkeMatchingExcessStatement.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
