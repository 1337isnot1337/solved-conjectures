# Sources, scope and proof audit

[Overview](README.md) · [Proof](PROOF.md) · [Checker](check_odd.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1862) · [Initial argument](https://github.com/1337isnot1337/solved-conjectures/issues/1862#issuecomment-7652560027)

## Identification

Dingding Dong, Nitya Mani, Huy Tuan Pham and Jonathan Tidor, *On Monochromatic Solutions to Linear Equations over the Integers*, [Electronic Journal of Combinatorics 33(4) (2026), P4.46](https://doi.org/10.37236/14013). [Section 2, p. 4](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=4) fixes the nonzero coefficients of both signs and defines the normalized weighted count and commonness. [Conjecture 9, p. 13](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=13) asserts uncommonness in all odd lengths at least three. Compare [arXiv:2410.13758v2, Conjecture 5.1](https://arxiv.org/pdf/2410.13758v2). The SHA-256 digests of the two source PDFs checked were

* Journal `4b4ee522b13596ac176960b3ce86a0945fdb87687c745cc285659a5d068808f1`.
* Preprint `0d851ac485f507256afb940bcef1e133d363f0e8c2f5a2ef25d9ad3b1a37b1db`.

With coefficients of one sign there are no positive solutions and the normalization would have zero denominator. We use the standing convention even though the short conjecture statement omits it. The proof beats the baseline by a fixed amount for every sufficiently large interval, including when all absolute coefficients equal one and the sign counts differ by one. It also gives the stronger balanced and simultaneous statements in [Theorem 2](PROOF.md#statement).

Written argument by OpenAI Codex for Cinna Davis's collection, 12 December 2026. This is an author audit. No independent mathematical review or external refereeing. The [Lean proof and reproduction notes](../../docs/verification/shared-lean-20261218.md#oddequationmain) cover both theorems.

## Earlier work and boundary of the claim

* [Costello and Elvin](https://arxiv.org/pdf/2103.03350v2) settled the three-variable case. The new target is the full odd-length classification, with unresolved cases starting at length five. There is no separate claim of priority for previously settled instances.
* The source discusses the transfer of finite-field results, including [Fox, Pham and Zhao](https://arxiv.org/abs/1910.06436), and the limits of this approach. Odd length over finite fields behaves differently. The construction here uses a boundary face of the real interval.
* [Wijaya](https://arxiv.org/pdf/2501.17136) treats odd length with at least three colors and the implication from two-color uncommonness to more colors. Our main target is **two** colors. The simultaneous result asks for a single balanced coloring beating all the individual benchmarks at once.
* The journal article's positive lower bound and its four-term counterexample concern different claims. The even classification in its Question 10 remains separate. The [Costello–Elvin interval limit](https://github.com/1337isnot1337/solved-conjectures/issues/1850) concerns existence of a minimum-density limit. It gives no strict inequality relative to the random benchmark. Neither it nor its analytic machinery is needed here.

## Bounded search for previous resolutions

On 12 December 2026 we compared both source versions, the [indexed MathDB target 365375](https://mathdb.com/p/365375/odd-length-linear-equations-are-uncommon-over-the-integers), citation records and adjacent problems. Searches used the authors together and separately, both conjecture numbers, journal DOI, arXiv identifier, odd-length linear equations, commonness and uncommonness over the integers, interval Ramsey multiplicity, two colors, balanced colorings, simultaneous improvements and the equal-magnitude sum family. We reviewed the two citing papers returned by Semantic Scholar for the journal DOI, Wijaya above and [Frederickson and Yepremyan](https://arxiv.org/abs/2610.02177). No earlier resolution of the general two-color assertion was identified.

We checked the repository's catalogues, proof paths, issues, comments, reservations and PRs. The renewed branch comparison used main `c568ea65d` and research `08d2f609d`. The same-paper matches concerned the limit theorem above. A repeated GitHub issue and PR search returned only that tracking issue and this one. The priority screen included the following venues, using the companion interval-limit search for overlapping material and targeted searches for this conjecture.

* arXiv, the journal, author pages and indexed author searches, Semantic Scholar, Crossref, DataCite including Zenodo and other repository records, and OpenAlex.
* Omega's issues, PRs and research listings, the Principia Math solutions archive, Lee Marshall's release and result listings, personal GitHub projects, Justin Sun Prize PRs, Open Math Agents, Mathlib, formal-conjectures and other formal-library catalogues.
* Hexagon, Palomar, the OpenAI manuscript index, mathdiscoveries, aiXiv, problem lists and indexed forum, web and social searches.

This search was bounded. Direct MathDB and some author pages were inaccessible, OpenAlex was rate-limited, and renewed arXiv API queries timed out or were rate-limited. We used the accessible PDFs, indexed search, citation lists and earlier overlapping results. Catalogue and path searches can miss unpublished or differently indexed work.

## Mathematical checks

1. **Normalization and endpoints.** Solving for the unmarked coordinate contributes a positive reciprocal absolute coefficient. In the convolution formula a signed denominator compensates for reversing an endpoint order. At a degree-zero knot the equality set has zero volume in the independent marked variables, even when several use the same bump.
2. **Coincident knots.** An affine identity in the centers has zero constant and zero grouped coefficient sums. Reflection applies after shifting, in the separate integration variables. The odd length minus the even number of marked slots leaves an odd number of unmarked slots. The degree is one less, hence even. For a nontrivial relation on one face, all centers must occur. There is no lower-degree contribution of this type.
3. **Sign.** Each surviving assignment is a permutation. All see the same oriented cap after division by the omitted coefficient, positive or negative. Both outer pieces have positive height before one bump is negated. The identity assignment ensures a strictly positive cap volume is used.
4. **Several equations.** In a product of faces a nonzero multiplier requires its entire block. Limiting the active blocks by length first rules out unwanted assignments. The integer powers of the small parameter then make every term using a shorter block higher order, even if just one marked coordinate uses that block.
5. **Integer counts.** The lattice index accounts for a common factor of the coefficients. Repeated coordinates are negligible for rounding but are included exactly in the weighted sums. For simultaneous rounding, the overlap count bounds the variance of each normalized count. A single expectation inequality alone would not give simultaneous control.
6. **Quantifiers.** The real slice has an exact identity for all parameters. On finite grids the error can dominate the saving if the parameter goes to zero. The source's local and weakly local problems with thresholds depending on the grid size are outside this conclusion.

## Independent computation of the test integrals

Run `python3 -I -B -O check_odd.py`. The standard-library program evaluates each even-subset integral directly. Extend every step function $`f_i`$ by zero outside $`[0,1]`$ and denote the jump at $`u`$ by $`\Delta f_i(u)`$. Successive interval integration, as in (1) of the proof, gives

```math
 \int\prod_i f_i(x_i)\,d\mu_a
 =
 \frac{\sum_{u_1,\ldots,u_k}
  (-\sum_i a_i u_i)_+^{k-1}\prod_i\Delta f_i(u_i)}
 {(k-1)!\prod_i a_i}.
```

The sum is over all jump locations. The program splits the convolution in two and uses binomial expansion against prefix moments. It uses integer grids and exact fractions, including when the final difference is very small. It compares every value with the predicted zero or signed corner volume. No generic-knot test is used to prune the sums.

The five equations cover equal magnitudes with lengths five and seven, opposite pairs with a leftover coefficient, a translation-invariant equation, and a highly asymmetric equation. The check passed on all 123 nonempty even subsets with 159 compatible assignments in total. These finite checks supplement the proof. They do not certify the infinite family or evaluate the optimum.
