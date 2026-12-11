# Scope, sources and verification

## Statement and credit

This is a partial result on the real-set version of [Erdős Problem 963(ii)](https://www.erdosproblems.com/963). It gives a deficit of at most six in the integer lower bound, uniformly in the cardinality. The maximum possible size of an already dissociated set in an initial interval is the subject of a separate problem. Nor does an asymptotic equivalent for the optimal guarantee give the additive estimate here.

Paul Erdős posed the question in [*Extremal problems in number theory*, 1965, p. 188](https://users.renyi.hu/~p_erdos/1965-02.pdf#page=8). The [formal problem statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/963.lean) distinguishes the sharp real-set claim, its asymptotic counterpart and a weaker variant for positive numbers. We use the convention that a set of size one may consist of zero.

The new argument was developed with OpenAI Codex in Cinna Davis's [research campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1101). The [first version](https://github.com/1337isnot1337/solved-conjectures/blob/e4bf4f396c24155a55bf80bd119b327e59751cf3/research/erdos-dissociated-subsets/two-place.md) gave a deficit of seven. The [revised argument](https://github.com/1337isnot1337/solved-conjectures/blob/61126fe69e7ab8d6c7396baba3c493f9fd560ec7/research/erdos-dissociated-subsets/two-place.md) handles all positive integers at once.

The binary tree proof for small sets follows [L22 and the December synthesis](https://erdosproblems.ai/wiki/research/erdos_963/proof_sketch). The idea of keeping a total error budget appears in [Plasma AI's weighted folding notes](https://erdosproblems.ai/wiki/research/sharp_dissociated_subset/weighted_folding). Its [L213 argument](https://erdosproblems.ai/wiki/theory/number_theory/L213_triple_log_dissociated_subset/_proof) obtains a triple-logarithmic loss, and [Gap 1](https://erdosproblems.ai/wiki/research/sharp_dissociated_subset/proof_sketch) asks for a uniform constant. Our proof uses three rounded coordinates and a random linear combination modulo powers of two. It does not depend on the proposed weighted packing assertion.

## Checks on the argument

* The reduction preserves the direction required for lifting. Any original relation would also be a relation in the integer image. Sign choices for nonzero absolute values cannot create a relation.
* For each pair the common factor is removed before solving a congruence. Uniformity of the new coefficient uses the integer part of the first dilation, whose coefficient is one. The old coefficient multiplied by an even number would not suffice.
* With opposite reduced parities the target after elimination is half the modulus. If the common dyadic divisor exceeds twice the error window, both auxiliary determinants are zero. The first determinant is then too small to realize the target. This is where the restriction of the cubic contribution to odd ratios enters.
* The only use of independence among real coordinates is within the pair estimate. Summing the costs and empty-class penalties uses linearity of expectation. No independence of the levels is required.
* The [checker](checks.py) uses rational arithmetic for the totient sum, geometric tail bounds and final comparison. It partitions the real circle at every error-window endpoint for coprime pairs with larger entry at most 21 and four window widths. The resulting 18,904 interval tests include nonzero residue classes. It checks the absorption of the common factor and enumerates 1,752 modular counts. The upper estimate for the penalty sum is $4110361/2060000\lt2$.

The [proof](PROOF.md) is self-contained apart from elementary facts such as the integral of a rational function. The tests cross-check particular calculations. There has been no independent mathematical review, external refereeing or Lean verification. The [dated owner exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits submission without independent review.

## Energy bound

The [companion proof](ENERGY.md) bounds the sixteenth moment of a random restriction by summing short relations. In a tuple of length 32, the original signed relation is in the span of the short vectors. Thus every free coordinate must enter the dependent forms. This permits energy savings already at rank 17, even if some entries coincide. Here the rank counts free coordinates. The independent dilations are used to make the sum of weights of all relation lists converge. The constant in the final additive term is absolute and ineffective for small examples.

The [companion checks](lattice-checks.py) cover the exponent inequalities for all 31 possible ranks, the entropy comparison and 360 finite lattice cases. They do not replace the proof. Both arguments were developed with OpenAI Codex in Cinna Davis’s campaign. Neither has had independent mathematical review, external refereeing or Lean verification.

## Earlier work

The [screening record](https://github.com/1337isnot1337/solved-conjectures/blob/61126fe69e7ab8d6c7396baba3c493f9fd560ec7/research/erdos-dissociated-subsets/screening.md) gives the search scope and access limits. We rechecked the branch catalogues, issues, forum, available research notes, DOI records, preprint and proof registries on 11 December 2026. The [asymptotic estimate](https://github.com/jmanuellb/erdos-963-lean), [finite work](https://github.com/rsvaultpudgy-create/erdos-963-small-cases) and [Yi Yu's box estimates](https://doi.org/10.5281/zenodo.24740084) have different scope. No prior unrestricted constant-loss result was located in that bounded search. Some citation and registry requests were rate-limited. The search is not a guarantee of priority.

For the [energy argument](https://github.com/1337isnot1337/solved-conjectures/blob/3bdd82c2589ee537cab0f404ca86bfa1768b3f5c/research/erdos-dissociated-subsets/energy.md), we repeated the numbered and keyword searches with additive energy and additive dimension. [Schoen and Shkredov](https://doi.org/10.1017/S1446788715000324) give upper bounds on the dimension of structured sets or subsets under their hypotheses. The new estimate here is a lower bound in terms of normalized energy. The [earlier short-relation argument](https://erdosproblems.ai/wiki/research/erdos_963/algebraic_observations) uses an absence hypothesis. The repeated searches found no prior statement implying this estimate. OpenAlex queries were rate-limited and social-media coverage was incomplete.
