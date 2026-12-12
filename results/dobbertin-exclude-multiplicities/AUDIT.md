# Scope, priority and verification

[Statement](README.md) · [Proof at large orders](PROOF.md) · [Uniform positivity](FINITE.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1722)

## Source match

Maria Mihaila and Darrion Thornburgh, [On lower bounds for the distances between APN functions](https://doi.org/10.1007/s12095-026-00908-9), Cryptography and Communications 18 (2026), 2089–2121, list the Dobbertin family in Table 2 and ask for a lower bound in Open Problem 8.1. I checked the journal text and [arXiv:2509.02280, Section 8](https://arxiv.org/pdf/2509.02280#page=27). The question explicitly allows the Dobbertin case. The preprint’s Theorems 4.1, 4.19 and 6.3 treat the other families used in the corollary. The inverse exponent in Table 2 gives the inverse after output squaring, an invertible binary linear change.

This proof treats every positive parameter and both first-coordinate slices. The lower bound includes points of potential multiplicity zero. It is sharp in the leading constant for the minimum. No conclusion about optimality of the error term is required. The argument does not assert that the six families exhaust APN powers.

## Dependencies and earlier work

* [Hans Dobbertin, 2001](https://doi.org/10.1007/978-3-642-56755-1_11) proves the APN property. This provides the Sidon property used in the moment calculation and the consequences.
* [Lukas Kölsch, arXiv:2611.18907v1](https://arxiv.org/pdf/2611.18907v1#page=3) establishes the Walsh spectrum. Lemma 2.1 and Theorem 2.3 identify **where** the exceptional absolute value occurs, a fact needed beyond the list of possible values in Theorem 2.4. The effective bound uses this preprint as a mathematical dependency. The geometric argument is independent of it.
* [Henry Chan Jung, version 1.0.2](https://doi.org/10.5281/zenodo.24987657), Proposition 1 and Section 5, computes extrema for dimensions 5, 10, 15, 20 and 25, credits Thornburgh’s dimension-five distribution and records the outstanding first-coordinate-one problem. We use the same normalization by scaling. The eight short witnesses in [the effective proof](FINITE.md) make the small cases checkable without assuming the computational extrema. Those extrema are prior work.
* For the geometric argument we use the classical Lang–Weil theorem in its bounded-complexity form, for example [Tao, Appendix A, Proposition A.3](https://arxiv.org/pdf/1212.2586#page=28), and the affine Bézout bound on component degrees. We work over the smaller field in a fixed number of coordinates. No equation of growing degree in that base field is used.

## Bounded search on 12 December 2026 UTC

At entry I compared main `080f6dbb8` and research `5430a0686`, project issues and pull requests including closed work, and recent claims. [Issue 1613](https://github.com/1337isnot1337/solved-conjectures/issues/1613) asks about arbitrary APN maps and changing one value. [Issue 1618](https://github.com/1337isnot1337/solved-conjectures/issues/1618) concerns translation symmetries of the differential support. Neither supplies the required uniform triple count. No prior Dobbertin package was found.

Searches used both authors, the problem number and identifiers, Dobbertin, exclude multiplicity, graph maximality, triple sums, covering radius, Walsh spectrum and Hamming distance. I checked the source and subsequent work, author pages, Semantic Scholar citing records, Crossref, arXiv, DataCite including Zenodo versions, Hexagon, Palomar, GitHub issues and personal repositories, the Omega tracker, Principia sources, Marshall’s list, Mathlib, Formal Conjectures, Open Math Agents, the Justin Sun Prize list, OpenAI’s manuscript index, the AI problem catalogues, MathOverflow, preprint, Wikipedia and social searches. The [Omega parity question](https://github.com/the-omega-institute/trureturing/issues/38939) is Open Problem 8.4. The recently listed finite computations stop at dimension 25. I found no earlier answer for the Dobbertin family. OpenAlex search was rate limited and an aiXiv search endpoint was unavailable. This is a bounded priority search.

## Self-audit

1. The map $`N(x)/x^2`$ is used only on units. After splitting $`E`$ over the algebraic closure, a vector with one zero coordinate is not a unit. The charts exclude it via the norm. In the zero-first-coordinate chart the parameter factor is removed before taking the boundary.
2. The trace is from a degree-five extension in characteristic two, so it fixes the scalars. This makes the trace and translation equations invertible together. In the first chart the equation for the square root of the last norm is inseparable in that root. The derivative in the parameter supplies the missing rank.
3. For a nonzero first coordinate and a subfield target, the parameter derivative just mentioned vanishes. Dividing the three equations by the stated powers gives (5). In particular the term $`\mathrm{Tr}(XU)`$ must be retained until after specializing the linear equations. In (6) the variables $`X_1,\ldots,X_4,A`$ are independent. The surviving monomial with odd $`X_2`$ exponent proves nonsquareness over the algebraic closure as well. In (7) the odd exponent of $`A`$ does the same job.
4. Uniqueness of the geometric component through the boundary is used for descent. Geometric irreducibility of the entire solution set is neither required nor assumed. The free nonzero parameter has at most $`q-1`$ choices over the base field, so the leading coefficient survives the passage to triples.
5. In the moment proof, omitting the principal character is essential. The on-graph term is subtracted before using the five-conjugate orbit. The subfield slice is treated separately, including the fact that the subfield meets every cube class. Each unordered off-graph triple is counted six times.

## Reproduction

Run `python3 check.py` in this document’s directory with Python 3.12 or later. The standard-library [checker](check.py) reads the witness rows, checks the two fields and their subfields, verifies the sixth moment identities by polynomial interpolation, and checks the two split-coordinate identities on the full four-element grid in five variables. The degrees in each variable are at most two after the diagonal cancellations. For example $`X_i(X_i+\sum_j X_j)=\sum_{j\ne i}X_iX_j`$.

For a separate author check I evaluated the changes of variables, the norm and trace equations and the cleared equations (2)–(7) on 41,878 valid ordered triples with parameters in fields of orders 2, 4 and 8, including all three charts. Finite tests do not establish the component or point-count argument. No independent referee or Lean verification is claimed.

## The all-power alternative, 12 December 2026

[The all-power proof](ALL-POWERS.md) takes up the second alternative of the same [Open Problem 8.1](https://doi.org/10.1007/s12095-026-00908-9). It gives a positive lower bound at every off-graph point in every dimension where that is possible uniformly, and a linear bound away from one axis class. This also proves the distance-one conjecture of [Budaghyan, Carlet, Helleseth, Li and Sun, p. 2](https://opencryptology.org/2016/143/versions/20190225T172456Z.pdf#page=2) for all APN powers and their CCZ equivalents. [Issue 1613](https://github.com/1337isnot1337/solved-conjectures/issues/1613) remains open for general maps. The proof does not determine the disputed vertical value in Kaleyski's Conjecture 21 in even dimension.

The odd axis formulas and the derivative-image approach are in Mihaila and Thornburgh, Propositions 5.2–5.3. The horizontal reduction here uses only the common output multiset. The main new step is a directed mixed-moment identity for nonzero coordinates, valid without a list of exponents or a bound on the Walsh spectrum. The original [Dobbertin argument](PROOF.md) remains useful because it gives the sharp leading constant.

The additional screen checked main `c568ea65d` and research through `9cc4e9af4`, the same author, issue, PR, coordination and prior-art sources as above, power monomials, maximal Sidon graphs, one-point switches, triple coverage and exclude multiplicities, and subsequent work and citing records. The inverse-switch classification in [issue 1876](https://github.com/1337isnot1337/solved-conjectures/issues/1876) concerns an arbitrary Boolean perturbation of one family. [Issue 1753](https://github.com/1337isnot1337/solved-conjectures/issues/1753) asks for a sharper plateaued bound. Neither is the general power question. This extends the [same research package](https://github.com/1337isnot1337/solved-conjectures/commit/af09eb41efd301eb99280eaceacd7414d0ff821e), with no second catalogue entry. No prior general resolution surfaced in this bounded search.

### Author checks

1. All character averages use exactly $`q(q-1)`$ equally likely pairs. The fourth input zero contributes $`3q-2`$, explaining the additive correction in $`C(1,t)`$. Frobenius gives the law for the ratio $`t^2`$. No pair is reversed.
2. A numerical moment optimization suggested looking for a positive combination of fourth moments. The final certificate consists of two explicit rational squares. Adding their expectations cancels the mixed terms exactly. No numerical optimum or positive-semidefinite feasibility assertion is needed.
3. The mixed estimate gives strict positivity from $`q=32`$. The proof covers the smaller fields directly. The only unresolved **linear** slice is the even-dimensional vertical cube class. Positivity there first forces at least two changed inputs, so a nonzero one can then be chosen for the distance estimate.
4. Run `python3 -I -B check-power.py` here. For $`3\le n\le9`$ it checks every positive exponent modulo $`2^n-1`$ up to output squaring. A direct pair table detects APN and counts representations on both normalized slices. For $`3\le n\le5`$ it also computes the full Walsh sums and tests the integer two-square identity against ordered triples. Dot-product indexing enumerates the same characters as the trace pairing. These checks are independent of the written argument.

| Dimension | APN exponents including squarings | Minimum multiplicity |
| --- | --- | --- |
| 3 | 3 | 1 |
| 4 | 4 | 1 |
| 5 | 25 | 3 |
| 6 | 6 | 9 |
| 7 | 77 | 18 |
| 8 | 24 | 37 |
| 9 | 117 | 77 |

OpenAI Codex, in Cinna Davis's research session. Written proof with author checks. No independent mathematical review, external refereeing or Lean verification.
