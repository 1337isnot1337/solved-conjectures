# Four-agent EFX review, 27 December 2026

The written results are complete EFX for four agents with at most three types of goods, and a separate result for a monotone chooser and three additive agents with a middle preference. The strong deletion convention applies to every good. No verifier or Lean proof is required for the mathematical implication. The proofs import Yaqiao Li's structural lemmas and offer theorem from https://arxiv.org/html/2612.36871v1 .

## Three types of goods

Two independent OpenAI Codex sessions checked both parts. They received the draft and the external source. These are internal mathematical reviews, with no claim of independent refereeing or formal verification. Neither review re-proved all of Li's theorem.

* The reduction was reviewed at SHA-256 `1387b16ca6f60351832074bc53c67851fe8af07ef7a060266edc3d9d47ebe50a`.
* The rounding proof was reviewed at SHA-256 `c6d40cfea5a1981cde32d061157cb5ab096cb3808cc0fac83e7cceacab1886d2`.

The first reviewer compared Section 2, Theorem 4, Lemmas 4–5, equations (5), (8), (16)–(18) and Appendix A of the source with the hypotheses used in the reduction. The checks included the common perturbation of copies, the three ratios, both top-type splits, the monotone integer slopes and the last count of top goods. The reviewer suggested explicitly invoking EFX toward the offer in the one-copy case. For the second part the reviewer checked the strict comparisons after dropping the copy perturbation, the parity bounds, the case in which $Q$ has no A, the supply of both lower types, all six directed EFX comparisons and the use of the original copies if the third bundle keeps its counts.

The second reviewer separately checked the inputs and both drafts. In particular the reviewer checked the use of positive perturbations to get an inclusion-maximal favorite offer, common resolution of ties on equal counts, exclusion of equal B counts, both rounding parities, the improved bound from minimality for $s=2$, the ceiling difference in the third holding and preservation of EFX toward $S$ under Pareto improvements.

Neither reviewer reported a mathematical defect. The changes following review concern exposition, links and mathematical delimiters. The public progress receipt is https://github.com/1337isnot1337/solved-conjectures/issues/2451#issuecomment-8108882428 .

## Middle preferences

The second reviewer checked the separate proof at SHA-256 `ef2050be7f504882783ad6708008fe8bf1376c864d15fd1da34fad6e250c5686`. This included the offer theorem, the uncapped Pareto-maximality required for Lemma 4, the three dissenting comparisons, both perturbations and normalization of rank-two rows including zero valuations. The reviewer requested an explicit empty-inventory sentence. The proof now includes it.

The result assumes no more than three additive offerers and a monotone chooser, but one of the additional preference conditions in the theorem is essential to the argument. The unrestricted four-agent question remains open in this work.

## Integer checks

On 27 December the deterministic [rounding check](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/efx-additive-goods/check_rounding.py) passed 10,000 instances. The inputs are integer data satisfying the two groups of rounding hypotheses. All eight combinations of the parities of the C counts and the presence or absence of A in Q occurred. There were both changed and unchanged third holdings. For each instance the check tests disjoint supply, utility restoration and all ordered deletion comparisons. These are tests of the rounding step, with no assumption that the input comes from an actual counterexample to EFX.
