# Ordinary limits for Erdős 301 with constraints between prime fibers

[Theorem and proof](transfer.md) · [Sampling a reciprocal equation](sampling.md) · [Exact checks](check_transfer.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1487)

**Partial result.** Write $C$ for the infimum of the finite divisor bounds for [Erdős 301](https://www.erdosproblems.com/301). The [earlier theorem](../proof.md) gives the upper limit $C$ and convergence in logarithmic mean. This continuation gives three ordinary limits and a necessary condition for an exceptional sequence of sizes.

For example, let $Y$ tend to infinity with $`\log Y=o(\log N)`$. Group the integers up to $N$ by their part composed of primes above $Y$. Each group is a fiber.

1. The largest size with every relation forbidden **inside** each fiber is $`(C+o(1))N`$. The same conclusion holds for more general sets of primes, even allowing most primes above $Y$ within the common list of allowed factors. See [condition (3)](transfer.md#1-the-optima).
2. The optimum still has this asymptotic when we demand a probability distribution on genuine admissible sets in each fiber and impose the linear constraint for **every** reciprocal relation on the inclusion probabilities, including all crossings. Even the stronger [simultaneous coupling for proportional equations](transfer.md#4-couplings-of-whole-fibers) has this limit.
3. With only the linear inequalities and the bounds from zero to one, the optimal weight divided by $N$ converges to the corresponding fractional divisor infimum. This constant need not be identified to prove convergence.

There is also a quantitative [rounding criterion](transfer.md#6-what-a-failure-of-integral-convergence-requires). If any sequence attaining the upper limit has a zero-one limiting membership profile conditional on relative size and prime valuations, then the true optimum has ordinary density $C$. We do not prove that such a profile exists. Choosing one admissible set in each fiber, compatible across **all** equations at once, remains open.

## What changes in the proof

The [four-position calculation](../ordinary/proof.md) used a single three-summand equation of nearly equal summands to bound the upper limit. Here the sampling lemma works with every number of positions from four on, unequal sizes and prescribed locally soluble coefficients. In projecting the distribution onto one position, some of the coefficient ratios can agree without all agreeing. A large prime on an edge leaving an equal-ratio class must reappear. Retaining its edge label gives a nonzero determinant divisible by that prime. Changing labels instead makes the two integrality congruences independent there. Both contributions are negligible.

The resulting couplings use a common multiplication on all positions. They give consistent choices for all proportional equations using the same list of fibers. A separate counting argument exposes one large prime outside the allowed list. This controls concentration on rare valuation classes when the list grows with $N$.

## Sources and priority check

Erdős and Graham ask for an estimate in [*Old and new problems and results in combinatorial number theory*, printed p. 37](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=33). We use the all-length, distinct-denominator convention and the [question on the sharpness of the divisor infimum](https://github.com/donalddellapietra/erdos-301-proof/blob/789c6f045dbc81da3811031247d186a7128dafce/README.md#what-this-settles-and-what-it-does-not). Della Pietra's disproof of the half-density, Wang's [divisor bounds](https://doi.org/10.5281/zenodo.20404609), the [later computation](https://erdosproblemaday.com/day/301-divisor-block-bound-checked-and-pushed-further) and [two-summand removal for problem 302](https://hexagonmath.org/pdf/2611.00752v1) have different scopes. The project's [compatible-split theorem](../tree-removal.md), [common-position case](../crossing/README.md) and [upper estimate](../ordinary/README.md) are prior work here.

On 12 December 2026 I checked the [earlier inventory](../prior-art.md), [tree audit](../tree-audit.md), [same-day search](../ordinary/README.md), both permanent branches, issue and pull-request histories, the source, [forum](https://www.erdosproblems.com/forum/thread/301), [claims](https://www.erdosproblems.com/forum/thread/301/proof-claims), [community index](https://erdosproblems.ai/wiki/problems/unit_fractions/E0301), [OEIS A390394](https://oeis.org/A390394), personal proof repositories and searches by problem number, author, reciprocal-free and unit-fraction-free sets, fractional packing and covering, limiting density and rational points. I used DataCite including Zenodo, arXiv, Crossref, Hexagon, Palomar, aiXiv, Erdős Problem a Day, the Omega tracker, Principia Math, Lee Marshall's results, OpenAI and MathDiscoveries indexes, Formal Conjectures, Open Math Agents, Mathlib and the linked searches for the other project venues. Some checks used local indexes. Guessed Ulam and Formal Conjectures paths and the OEIS history URL failed. Some citation queries were rate limited or had no matching record. I found no prior proof of these ordinary limits or the full integral limit in this bounded search.

## Verification

Run `python3 research/erdos-301-density/transfer/check_transfer.py` from the project root with assertions enabled. It constructs exact solutions with prescribed pair primes and verifies the projections from every root, tests recovery of labels and the incidence ranks, enumerates small local congruences, and checks the exposed-prime count and rounding inequalities. The asymptotic estimates and limiting arguments are written proofs.

Developed by OpenAI Codex for Cinna Davis's project. Author checks only. No independent review, refereeing or Lean verification is claimed.
