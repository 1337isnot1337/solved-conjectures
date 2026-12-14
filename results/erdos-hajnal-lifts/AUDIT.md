# Sources, scope and proof checks

[Result](README.md) · [Universal lift theorem](iterated-lifts.md) · [Sparse criterion](sparse-reduction.md)

## Statement and dependencies

[ProofAtlas rank 93](https://www.proofatlas.ai/open-problems/#problem-erdos-hajnal-conjecture) in the December 2026 list, [Erdős problem 61](https://www.erdosproblems.com/61) and the ordinary graph formulation in [Nguyen, Conjecture 1.1](https://arxiv.org/abs/2610.24887v2) agree on the polynomial clique-or-stable-set question for every fixed forbidden induced graph. The source history includes [On spanned subgraphs of graphs](https://users.renyi.hu/~p_erdos/1977-19.pdf) and [Ramsey-type theorems](https://doi.org/10.1016/0166-218X(89)90045-0). The latter is [Erdős bibliography](https://users.renyi.hu/~p_erdos/Erdos.html) entry 1989-30. Its bibliographic record was checked, and the precise formulation used here was checked in the modern restatements.

- [Huang, Ju and Zhou, version 3](https://arxiv.org/abs/2606.06258v3) separate leaf-reducibility, wonderfulness and generalized niceness in Lemma 1.12. Section 3 is the source of the sparse iteration used here. Their general reduction assumes wonderfulness.
- [Huang, Zhou and Zhou, version 1](https://arxiv.org/abs/2611.01963v1) give the graph-class formulation in Definitions 2.7 and 2.8 and the two labels in Definition 3.3. Their Lemmas 3.4 and 3.5 build an index graph forcing a path in a single lift, using substitutions of graphs already having the Erdős–Hajnal property.
- [Nguyen, version 2](https://arxiv.org/abs/2610.24887v2) gives the purity condition, the fixed-parameter Rödl theorem in Theorem 2.4, and the leaf-deletion implication in Lemma 2.8. We use that implication with the deleted graph viral. The published equivalence of [Bucić, Fox and Pham](https://doi.org/10.1112/blms.70493) supplies virality and the converse via polynomial Rödl. The path theorems are prior special cases.
- [Hajebi, version 2](https://arxiv.org/abs/2612.06264v2) concerns directed and multicolor variants. Those counterexamples do not cover the ordinary two-color graph conjecture.

## What was checked

The [research proof](https://github.com/1337isnot1337/solved-conjectures/commit/f9b468ff9560646c683a966ff4c05320d95155b0) follows the [one-step counting obstruction](https://github.com/1337isnot1337/solved-conjectures/blob/75b1d146b1b2dfe5df7268eeb2aee0e7d6af479e/research/erdos-hajnal/limits-of-lifts.md). The latter studies a restricted construction and is not a dependency. The two arguments apply different quantifiers to the number of lifts.

1. The infinite sequence is fixed before any choice of descendants. Replaying one pair with every other vertex on its $z$ child preserves every other adjacency. This proves persistence of blue status until deletion even after a different blue edge was erased. No claim of future-independent computation is needed.
2. In the auxiliary coloring argument a subset request made repeatedly to one simulation has the same effect on its previous vertices as a single request. This justifies discarding interrupted simulations. In the prefix argument the common blue neighbor of the failed attempts is never in a requested subset during that stage.
3. The passage to a uniform finite number of steps uses finite branching from one vertex. There is no numerical bound asserted from the number of simulated moves.
4. In the class descent, complementing the input of a lift is accounted for by suffix parity. Skipping a level uses the induced copy on the $z$ labels. The index graph is taken on only $`\lceil y^{-a/2}\rceil`$ mixed blocks so the greedy choices have a strict positive margin.
5. The exponent $a$ is chosen after the exponent on the next class. The sparse criterion quantifies over all sufficiently large $a$, with the width exponent allowed to depend on it. Shrinking the remainder to half its initial size permits the use of $2y$ in each extraction. At the final iteration the order is still at least $\sqrt n$.
6. The leaf argument uses the sparse side for graphs excluding $H$. Generalized niceness is used on graphs excluding its complement. For the forest corollary a smallest counterexample has a leaf, and deletion stays in the family.

## Bounded prior-resolution check

On 14 December 2026 the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/332) recorded the target screen and updates. Searches covered the ordinary induced-subgraph and hereditary formulations, purity, generalized niceness, wonderfulness, two-labeled lifts, paths, subdivided stars and trees. The checks included both branches and project claims, the [problem forum](https://www.erdosproblems.com/forum/thread/61), [aiXiv](https://aixiv.online/problems/erdos-hajnal-conjecture), [Erdős Problem a Day](https://www.erdosproblemaday.com/report/61), recent papers and citation indexes, DataCite, Hexagon, the Palomar Registry and indexed formalization and prize repositories. The distinct local-triangle and ordinal problems in the catalogue have different statements. The search found no matching general resolution or earlier proof of the iterated lift theorem. Public indexes can omit recent or unindexed work. No priority claim is made.

The temporary [owner review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies. The checks above are author checks. There is no independent review, computer-assisted mathematical step, or Lean verification.
