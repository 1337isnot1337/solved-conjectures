# Sources and checks

**Earlier argument.** The [full two-representation proof](README.md) now removes the field conditions in this note. See [its audit](audit.md) for scope and checks.

12 December 2026 · [Tracking issue #1491](https://github.com/1337isnot1337/solved-conjectures/issues/1491)

## Attribution and scope

Cinna Davis directed the research. OpenAI Codex developed the [real positivity and triple tests](embeddings.md), [unit and conjugate restrictions](restrictions.md), [signature estimate](signature.md) and [earlier quartic reduction](quartic.md). These have self-review only. No independent human review, external refereeing or Lean verification has been performed. The current degree and signature theorems are entirely written arguments. The [checker](check_quartics.py) concerns only the superseded numerical reduction.

The original target is [Green, Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.28). The same problem appears in [Amiot's question](https://math.stackexchange.com/questions/3325163) and [MathOverflow 339137](https://mathoverflow.net/questions/339137). [Ghidelli, §1](https://arxiv.org/abs/2209.09843) gives the history and polynomial formulation. Uniformity on the support allows arbitrary gaps. The degree here is the degree of the field of coefficients over the rationals. It is unrelated to a bound on the degree of the product polynomial.

The global conclusion in this note needs a bound of two on the number of representations of each sum. The [later proof](README.md) covers two representations in general. It leaves the unrestricted conjecture open.

## Closest preceding results

- [twinheterodox, §5, Hexagon 2612.00755v1](https://hexagonmath.org/2612.00755v1) gives the partner map, the forced difference triple, its equations and the solution for one set of three weights in terms of the other. We use these results. The step that compares squared moduli at an embedding is the new obstruction.
- [twinheterodox, Theorem 1 and the end of §3, Hexagon 2612.00827v1](https://hexagonmath.org/2612.00827v1) proves the totally real result and identifies the difficulty with the trace of a square in the first complex case, degree three. [C. D. Long, §3](https://github.com/octonion/unfair_dice/blob/30e4820264521cabf5d4cfea66468ea2688d92fb/research/arithmetic/two_papers.md#3-totally-real-coefficient-fields-are-impossible-for-a-counterexample) also gives the totally real argument. The [arithmetic and Galois note, §2](https://github.com/octonion/unfair_dice/blob/30e4820264521cabf5d4cfea66468ea2688d92fb/research/support/arithmetic_and_galois.md) obtains lower bounds for a global energy at the complex place. Our argument uses six individual weights and three cross sums.
- [Long, coefficient-field note, §5](https://github.com/octonion/unfair_dice/blob/30e4820264521cabf5d4cfea66468ea2688d92fb/research/arithmetic/coefficient_fields.md) gives the restriction on common labels and a common maximum for the two lists of fractional weights. [Long, comparison, §5](https://github.com/octonion/unfair_dice/blob/30e4820264521cabf5d4cfea66468ea2688d92fb/research/arithmetic/two_papers.md) already excludes up to two distinct fractional weights on either die under the two-representation assumption.
- [twinheterodox, December 10 manuscript](https://github.com/twinheterodox/combinatorics-and-probability/tree/94889115cee5aa999de13eef64d7a1453e117467/letac-dice-and-representations) treats at most three representations with at most two and four distinct probabilities, respectively. Its finite cubic and quartic analyses have these additional hypotheses. The present proof has no restriction on the number of values.

The [dated initial screen](https://github.com/1337isnot1337/solved-conjectures/issues/1491) records the search across the project, primary sources, theorem libraries, preprint indexes, cited repositories and alternative venues. I rechecked for degree-three fields, difference triples, the two-representation assumption and the unit condition, including the repositories linked above and [Green28-Research](https://github.com/mh436/Green28-Research/tree/51c634d264b8337af2914ee9cb5fcb51847a01aa). [Issue #1493](https://github.com/1337isnot1337/solved-conjectures/issues/1493) was closed as a duplicate. I found no earlier resolution of the cubic case under this multiplicity bound without further restrictions. The search was bounded. Some citation requests, including OpenAlex, were unavailable or rate limited.

On 12 December I repeated the search by real embeddings, positivity, extremal products, signature and two representations. I checked the aiXiv problem list, Hexagon search, DataCite, Palomar, GitHub issues and the current commits of the three repositories just cited. The authors’ repository tips were unchanged from the links above. I found no prior argument for positivity of each real embedding or the one-complex-pair result under this multiplicity bound. This search does not establish priority.

## Proof checks

1. Normalization uses the unique least and greatest sums. Zero coefficients lie outside the support. The norm argument uses only nonzero algebraic integers.
2. Distinct pairs at the same difference have different first coordinates and different second coordinates. At each cross sum the displayed two pairs exhaust the total precisely because the multiplicity there is two. For a third representation the equation would change. In the modulus identity the term subtracted is the squared modulus of the **sum** of the three images. It is positive because the original sum is positive and embeddings are injective.
3. The recursion at a later fractional label uses a second representation with both coordinates positive. An earlier peak in that representation can be handled by complementation. Reducing modulo a maximal ideal uses no division by two. The final equality is impossible in every residue characteristic.
4. The interval restriction orders the two weights by their actual real values. The quartic reduction orders them instead by the sign of the second real embedding. Both real probabilities in the first pair satisfy the interval bound after normalization, so these choices are compatible.
5. The bound at all embeddings controls the trace and the sum of threefold products of roots. There are 21 choices for s and 151 choices for b. The enumeration is allowed to keep reducible polynomials. It can only overestimate the candidate list.
6. The largest signed product is strictly larger in magnitude than the most negative one only after using **both** complementary partners. At the earliest sum carrying either extreme, the two pairs have equal weights in one factor at distinct labels.
7. The [auxiliary polynomial](signature.md) could vanish at two quadratic points inside the probability interval. Each is excluded by positivity at the other real root. The absolute-value bound for a complex embedding uses both disks by reflection, and a complex pair contributes the square of a modulus.

## Reproduction

From this directory run `python3 -I -B check_quartics.py` with standard Python 3.12 or later. The first stage leaves eleven cases. In the last two exclusions the exact certificates close with 16 and 18 representatives, leaving the nine cases in the [earlier table](quartic.md). The current proof excludes them all.

As a second arithmetic check I isolated the two real roots by rational bisection and used the sum and product of the two complex roots to evaluate squared moduli by interval arithmetic. The expanded discriminant formula gave the same eleven cases. The closure tests examined all 136 and 171 unordered products with repetition using the two sets of representatives. These computations also agreed with the included checker. This cross-check was done in the same session.
