# Lean proofs on conformal sewing, infinite trees, rational approximation and topological groups

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed these five formalizations with Claude Opus 5.6. Each scope note links the Lean statements to the written proof in the [catalogue](https://github.com/1337isnot1337/solved-conjectures/blob/main/README.md).

## Constantinescu’s question

[Conformal sewing](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/constantinescu-sewing-stability/FORMALIZATION.md) ([#4000](https://github.com/1337isnot1337/solved-conjectures/pull/4000)). Given a sewing function, a positive continuous tolerance and any outer radius greater than one, including infinity, `dense_sewing` constructs an approximation with that radius. It preserves the starting value and determines a unique conformal structure. The approximating function is real analytic with positive derivative outside a locally finite set. Neither hyperbolic nor parabolic sewings are stable. The proof does not require a classification of all sewings.

## Krill’s questions on trees

[Infinite trees and the Erdős–Pósa property](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/krill-tree-erdos-posa/FORMALIZATION.md) ([#4001](https://github.com/1337isnot1337/solved-conjectures/pull/4001)). For infinite cardinals, the counterexamples, trees without proper self-embeddings and antichains of trees in Problems 1.13, 1.16 and 1.17 exist exactly below the first ω-Erdős cardinal, or at every infinite cardinal if there is no such cardinal. Requiring rayless trees changes the threshold for proper self-embedding. If the first ω-Erdős cardinal exists, this threshold is a smaller strongly inaccessible cardinal.

For [Problem 1.21](https://arxiv.org/pdf/2411.02561v1#page=5), OpenAI Codex and Cinna Davis added `exists_kappaEPP_not_EPP` and `problem_1_21_not_equivalent_le`. These corollaries use Hossain’s witnesses to include equal cardinals. Whether the finite property implies the countable one remains open in this result. The Lean statements work in one universe and leave the metamathematical claims about ZFC to the written proof.

## Erdős and Reddy’s Problem 9

[Rational approximation on a ray](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-reddy-monotone-rational-approximation/FORMALIZATION.md) ([#4002](https://github.com/1337isnot1337/solved-conjectures/pull/4002)). At any positive type there is a real entire function of order one half that increases from 1 towards 2 and whose reciprocal has arbitrarily slow rational approximation. One function defeats the proposed estimate for every positive error parameter. Both polynomials may have complex coefficients, and the denominator must be nonzero on the ray. Under the additional power decay and derivative sign assumptions, Theorem 2 gives matching rates for all sufficiently large degrees.

## Barnea, Ershov and Weigel’s Question 3

[Infinite sticky subgroups](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/sticky-subgroups-not-open/FORMALIZATION.md) ([#4003](https://github.com/1337isnot1337/solved-conjectures/pull/4003)). For each prime $`p`$, a compact open subgroup $`W`$ of a compactly generated topologically simple group contains an infinite closed normal subgroup $`W_0`$ that is sticky. Its quotient $`W/W_0`$ is topologically isomorphic to the additive group of $`p`$-adic integers, so $`W_0`$ is not open. This answers [Question 3](https://arxiv.org/pdf/0810.2060#page=16).

The construction also gives examples for [Problems 5.3 and 5.4 of Caprace and Monod](https://arxiv.org/pdf/1801.05187#page=3). The ambient group has a proper dense normal subgroup that is abstractly simple. With a topology in which $`W_0`$ is compact and open, this subgroup has a group of inner automorphisms that is not closed in the Braconnier topology.

## Caprace and Monod’s Problem 5.4

[Nonclosed inner automorphisms](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/inner-automorphisms-not-closed/FORMALIZATION.md) ([#4004](https://github.com/1337isnot1337/solved-conjectures/pull/4004)) gives a second construction for [Problem 5.4](https://arxiv.org/pdf/1801.05187#page=3). For each odd prime, the construction gives a second countable, compactly generated, topologically simple group and a sequence with no convergent subsequence. Conjugation by its terms converges to the identity in the Braconnier topology. The group of inner automorphisms is not closed.

Hossain proves the required results for free pro-$`p`$ groups of finite rank and uses a free group argument in place of Serre’s theorem. OpenAI Codex and Cinna Davis made the homomorphism explicit in the Kurosh proof during integration.

If you use these proofs, please cite the linked results and credit the authors of the written proofs and Lean formalizations.
