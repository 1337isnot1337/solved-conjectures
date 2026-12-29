# Mathematical review and scope

OpenAI Codex and Cinna Davis · 27 December 2026

[Issue 3312](https://github.com/1337isnot1337/solved-conjectures/issues/3312) concerns [Bugeaud, Problem 10.38](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=238). The finite-degree result already gives an affirmative answer. The second theorem prescribes infinitely many exponents at once.

OpenAI Codex developed and wrote the arguments. Three other Codex sessions contributed four independent internal readings. Two readers checked each mathematical document, with one reader common to the two pairs. The readers of the all-degree proof used the elementary lemmas of the finite-degree proof as inputs. They found no blocking mathematical gap. The first pair included a check against the source definitions. The source and prior-work search was separate from these readings. There is no external referee report. A [Lean formalization](FORMALIZATION.md) was added later.

| Reviewed document | SHA-256 at the linked revision |
| --- | --- |
| [Finite degrees](https://github.com/1337isnot1337/solved-conjectures/blob/13f37892cc9d12932eb48605bf116eaaacfb5b85/research/cantor-mahler-koksma/README.md) | `fc52a86659cfe0677d9925989b90e2c588b509258ef8ed174f6199f0918ac694` |
| [All degrees](https://github.com/1337isnot1337/solved-conjectures/blob/1b6ae6a933402e5541b009e7c0f599badb5747f1/research/cantor-mahler-koksma/ALLDEGREES.md) | `99322210b44237cfe4ff667888224ff45aed2eefcbc7727bb51e0df26dc2670f` |

## Points checked in the finite construction

* The two congruences for the binomial parameter are compatible. The coefficients are integral even at primes dividing the degree. At primes dividing the base the content is bounded by the constant coefficient. In the reciprocal case, evaluating at the rational prefix controls the other primes.
* At gap zero, subtraction of the leading rational term leaves a correction of order $`X^{-k}`$, while the other conjugates remain at distance comparable to one. Distinct position forms can be separated modulo a common period even if their limiting slopes coincide. The rounding errors and the tails of the absolutely convergent expansions were checked with this distinction in mind.
* The last forced digit preserves the full power of the base in the next reduced denominator. Leaving the second digit at the first marker unchanged bounds the entire subsequent cancellation by $`b^{-1}`$ times the unit at that marker. This includes base two.
* The preceding free interval suffices for the dimension bound, and endpoints cause only bounded cylinder multiplicity. The height intervals meet exactly. The upper limit makes the perturbation in the resultant estimate negligible. The exception for the marked minimal polynomial includes both signs. Taking products of irreducible factors gives the polynomial exponent for degree at most $`n`$.
* In the example the threshold is 97 and the dimension lower bound is $`(\log 2/\log 3)/1224`$.

## Points checked in the passage to all degrees

* Distinct exponents in the Vandermonde matrix force the full diagonal degrees. Column replacement proves the exact determinant order and gives the factor $`q^{-N}`$ in the error in (3). The auxiliary order is bounded for each fixed pair of degrees before the diagonal choice.
* The extra multiplier is a unit at every base prime. Its powers introduce distinct three-variable position forms with the stated minimum slopes. Each background switch preserves the denominator congruence, and the guard still bounds all later changes.
* The resultant with the derivative gives the root neighborhoods used in (11)–(12). Both terms in (12) decay uniformly in the stage index, including the case where the test degree greatly exceeds the stage degree. The counting range can be empty without leaving a gap.
* The slow degree schedule controls both adjacent stages and revisits each fixed degree infinitely often. The conditional mass bound applies to every retained prefix. Positive outer measure suffices in the disjoint-ball argument for packing dimension.

## Version record

For the [prepared research versions](https://github.com/1337isnot1337/solved-conjectures/tree/64850d6ebe3781c9363e3837a0c0ab47b26a93ac/research/cantor-mahler-koksma), I moved six display row separators in each proof to the beginning of the continuation line, changed the typesetting of the resultant symbol once, and added the attribution of the binomial determinant argument to Anand and Long. Reversing those edits reproduced the two texts above. The prepared digests are `38ab24d07dd4529af66ed958fda426e344d624b6de9b138c83b416dbde1d309f` for the finite proof and `c38a9ec2ebfb4724fb70d5d0dd02f197f9649bbe1b00ec40c98e55e1f480c181` for the all-degree proof. For GitHub display math, the final texts replace a less-than sign before a letter with `\lt` in one height range in the finite proof and two height ranges in the all-degree proof. Reversing the three replacements recovers the prepared texts exactly. In publication the second proof links to the published finite proof.

## Limits

The results prescribe sufficiently large finite values. The gap intervals have an open right endpoint. The first construction gives a positive lower bound for Hausdorff dimension, without an exact spectrum of dimensions. The infinite construction has zero Hausdorff dimension and full packing dimension in the digit set. The proof resolves the existence question in Problem 10.38. It leaves the general two-sequence problem and the existence of algebraic irrationals in the middle-third set undecided.
