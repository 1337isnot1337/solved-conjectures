# Sources and proof audit

12 December 2026 · [Issue #1491](https://github.com/1337isnot1337/solved-conjectures/issues/1491) · [Theorem](README.md)

## Statement and status

[Ben Green, *100 open problems*, Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.28) asks about independent, finitely supported integer random variables whose sum is uniform on its range. See also [Emmanuel Amiot’s question](https://math.stackexchange.com/questions/3325163), [MathOverflow 339137](https://mathoverflow.net/questions/339137) and [Luca Ghidelli, §1](https://arxiv.org/abs/2209.09843) for the history and polynomial form.

This proof adds the assumption that each total is attained by at most two ordered pairs of labels, one from each support. It imposes no bound on support size, the number of distinct probabilities or their algebraic degrees. All occupied totals are counted, even when there are gaps. The assumption concerns sums. Differences may have three representations, and these triples are crucial to the proof.

The proof is written and self-reviewed. Cinna Davis directed the research. OpenAI Codex developed the return-path argument, the missing-image count and its iteration from the earlier results identified below. There has been no independent review, external refereeing or Lean verification of this proof. No part of the theorem depends on the auxiliary computation.

## Preceding work

- [twinheterodox, Theorem 3 and §5, Hexagon 2612.00755v1](https://hexagonmath.org/2612.00755v1) establishes the partner maps, the bound of three for difference multiplicities, the forced collision and the equations at a triple. It restricts the numbers of probability values possible in a counterexample with at most two pairs per sum.
- [C. D. Long, §§4–5](https://github.com/octonion/unfair_dice/blob/30e4820264521cabf5d4cfea66468ea2688d92fb/research/arithmetic/coefficient_fields.md) proves the indicator-polynomial rigidity lemma, the common fractional maximum and the associated class counts. We use all three. The [comparison note](https://github.com/octonion/unfair_dice/blob/30e4820264521cabf5d4cfea66468ea2688d92fb/research/arithmetic/two_papers.md) excludes up to two fractional **values** on either die and gives a lower bound of nine fractional **labels** in total under the two-representation hypothesis.
- [twinheterodox, Hexagon 2612.00827v1](https://hexagonmath.org/2612.00827v1) proves the totally real case without the multiplicity assumption. [The 10 December paper](https://hexagonmath.org/2612.01146v1) allows up to three representations with additional bounds on the numbers of probabilities. The present proof does not handle three representations.
- Our [earlier degree and signature results](https://github.com/1337isnot1337/solved-conjectures/blob/89b80561e9823fb6dc417c8914b3b3a434abc6e7/research/letac-unfair-dice/README.md) used fields of coefficients and positivity at all real embeddings. The new proof needs only that the weights are algebraic integers.

## Prior-resolution search

The [initial screen](https://github.com/1337isnot1337/solved-conjectures/issues/1491) and the [earlier search record](https://github.com/1337isnot1337/solved-conjectures/blob/89b80561e9823fb6dc417c8914b3b3a434abc6e7/research/letac-unfair-dice/review.md) covered Green 28, Letac, Amiot and the spelling Amlot, the unfair 0–1 polynomial conjecture and equivalent uniform convolution questions. [Issue #1493](https://github.com/1337isnot1337/solved-conjectures/issues/1493) was closed as a duplicate.

On 12 December I repeated the search with the two-representation condition and the unrestricted statement. I checked the two project branches and issue history, the [aiXiv problem record](https://aixiv.online/problems/unfair-0-1-polynomial-conjecture), [Open Proof Network](https://openproofnetwork.org/problems/green-28/), MathOverflow and Math Stack Exchange, Hexagon, Palomar, arXiv, DataCite including Zenodo, figshare and ResearchGate, Crossref, indexed web results and GitHub. I checked the Omega tracker, Principia Math, Justin Sun Prize and Open Math Agents records as well as the authors’ repositories. The initials R2 in a proof-library filename can denote a reduction. I compared the mathematical statements.

The [twinheterodox](https://github.com/twinheterodox/combinatorics-and-probability/tree/94889115cee5aa999de13eef64d7a1453e117467), [Long](https://github.com/octonion/unfair_dice/tree/30e4820264521cabf5d4cfea66468ea2688d92fb) and [Green28-Research](https://github.com/mh436/Green28-Research/tree/51c634d264b8337af2914ee9cb5fcb51847a01aa) tips were unchanged. The additional [aiXiv record 2612.03482](https://aixiv.online/abs/2612.03482) concerns separated blocks of coefficients. I found no prior proof of the two-representation case with arbitrary weights and supports. This is a bounded search. Several citation requests to Semantic Scholar and OpenAlex were rate limited. The search cannot establish priority.

## Detailed checks

1. **Rank and integrality.** The diagonal entries in the difference bound are nonzero because a rational algebraic integer cannot be one half. The rank argument also bounds the number of preimages by two since the image pair itself occupies one place at that difference.
2. **Larger first weight.** In the [equality case](paths.md) the two first-die input weights and their two second-die partner weights are each distinct. If an input is a unit, the partner of the other input cannot have second weight one. The equality in the product estimate would force a forbidden product of one half.
3. **Return paths.** Only images outside the unit class require the geometric recursion. Each such image has at most one predecessor. This prevents paths from distinct unit starts from joining before a return. The collision polynomial has leading coefficient two, which must be retained in its measure bound.
4. **Missing images.** In the [first count](count.md), the map is defined on every second-die label. The equality of missing and double counts uses its restriction to high inputs. A low input can share its image with a high one. The proof accounts for this by using a different pair in $`U\times N`$.
5. **Injectivity and equality.** The assigned cross pair determines its partner and two pairs at one difference. The third is unique. A pair counted directly in $`U\times N`$ has first partner weight a, whereas a cross pair has first partner weight at least $`1-a>a`$. No missing image at a unit label occurs in the lower bound. When both bounds coincide, even a unit image already reached by a low input must therefore have a high input.
6. **Second count.** The high set remains the original J. The proof uses that G is the entire complement of J. The first equality case excludes a high input at the nonunit image of a low input in the new rows by strict monotonicity in the new row weight. The last forced weight is strictly below one, so exceeding M is a contradiction.

## Reproducing the cross-checks

Run `python3 -I -B check_r2.py` in this directory with Python 3.12 or later. The [checker](check_r2.py) uses the standard library.

- It checks rational identities on 324 input pairs and the numerical endpoint inequalities by exact arithmetic.
- It expands the path polynomials separately by convolution for all 1,225 pairs of lengths from 1 through 50, including both possible coefficient overlaps.
- It enumerates the 16,384 ordered pairs of subsets of the integers from 0 through 7 containing zero. Of these, 5,284 meet the sum and difference bounds. Their 790 difference triples give 4,740 ordered assignments of the three roles. The checker recovers every assignment from its cross pair and checks that none is counted twice within its support pair.

These finite checks test the algebra and the recovery of a difference triple. The written argument proves the theorem for unbounded supports and path lengths.
