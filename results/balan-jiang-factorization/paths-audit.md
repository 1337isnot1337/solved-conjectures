# Checks and scope of the path construction

**12 December 2026.** Written argument with author checks, without independent mathematical review, refereeing or Lean verification. [Proof](paths.md) · [Orthogonal products](mixing.md) · [Exact check](check_paths.py) · [Issue #1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513)

## Statement and priority boundary

[Bandeira, Oberwolfach Report 21/2024, Open Problem 11, printed p. 1174](https://ems.press/content/serial-article-files/49476#page=12) asks for the growth of the supremum over nonzero complex positive semidefinite matrices. The denominator is the sum of absolute values of all entries. The lower bound concerns the infimum over **all** finite positive rank-one decompositions. The path construction replaces a fixed power loss in the [earlier result](lower.md) by a logarithmic loss. It leaves the constant-factor order open.

For background and attribution see the [earlier audit](REVIEW.md). The new argument uses a different family of matrices. The proof here is self-contained, including the separation of the two endpoint subspaces. The product estimate in this note only controls two prescribed small sets. It makes no assertion that the product has the full restricted isometry property at linear sparsity, or that it gives an optimal fast dimension reduction.

The 12 December screen used the earlier venue records and new queries on Balan–Jiang, Bandeira–Mixon–Steinerberger, positive factorization, entrywise norm, the earlier arXiv identifiers and the published lower bound. It included the workshop statement, author slides, arXiv, Semantic Scholar citations, DataCite including the Valency Hub prefix, Hexagon, Palomar, the Omega tracker and research index, Principia Math, Lee Marshall's list, Mathlib, formal-conjectures, open-math-agents, the Justin Sun Prize, personal repository searches, the graph-theory-AI catalogues, open-problems-catalog, count-ex-machina, MathDiscoveries, OpenAI's index, aixiv and indexed web results. The GitHub search initially hit a rate limit and later succeeded. OpenAlex citing-work requests were rate-limited. Some searches use metadata or local index snapshots. Social, forum and Wikipedia coverage was limited. There is no corresponding Erdős, OEIS or Kourovka number. We found no earlier full resolution in that bounded screen.

[Vaseghi v4](https://doi.org/10.5281/zenodo.25090762) gives deterministic projector examples, an upper bound for projectors, and approximation results. Our examples have a small spectral shift, are positive definite and need only exist. The two permanent branches and the open and closed issue and PR inventory identified the [existing partial publication](https://github.com/1337isnot1337/solved-conjectures/pull/1544). This is a continuation of that question.

## Uniformity and parameter checks

1. The maximizing scale, input and large coordinates in the product proof may depend on the entire sequence of matrices. The auxiliary sampling is purely an existence argument, conditional on these matrices. Both the prefix and suffix bounds hold for a single sampled multiset. For the concentration argument we then fix each possible multiset in advance. In either direction the eligible positions before a step are determined independently of the next matching. The probability bound pays for all multisets, times being included in the indices.
2. The uniform count in (4) of the product proof gives a sum over dyadic levels with one contribution of order $`p/m`$ and a geometric error of order $`\sqrt{R/N}`$. The successful sign cut can depend on all steps. Its probability estimate is made separately for each fixed cut and fixed pair before the union bound. In the proof of the endpoint angle the exceptional event for all $`b`$ copies together is charged once. The exponential rate for tolerance $`1/4`$ is fixed before $`b`$ and the smaller tolerance are chosen.
3. The two types of nets have logarithmic sizes $`O_\epsilon(\beta N)`$ and $`O_\epsilon(\alpha N\log(e/\alpha))`$. Choose $`\alpha`$ for the mixing estimate and $`\beta`$ for both mixing and the sign estimate. For the first estimate count multisets of columns, since their order is immaterial. For a product in copy $`i`$, its output tests in (6) of the path proof are all sparse in the middle basis. The other dictionary comes from copy $`j\ne i`$. For the diagonal signs the two dictionaries are fixed independently of those signs, including at the middle times. The random event giving the endpoint separation need not be independent of these events.
4. The weak penalties at the ends are essential to the estimate of the sum of squared norms in (5). With unit penalties their contribution would be of order $`bN`$ instead of $`bN/T`$. The negative trace uses $`f+g=1`$ and includes all $`T+1`$ times.
5. The length is of order $`p`$. Every transition has row sum at most $`\sqrt 2`$ in absolute values. The ratio is bounded below by a constant times $`N/(p^2\log p)`$. Replacing $`N`$ by the ambient dimension costs one further power of $`p`$. This improves the [exponent 35](https://github.com/1337isnot1337/solved-conjectures/blob/add67fb2bca5eb42bd84c1e8aca27918259e17fc/research/balan-jiang-factorization/paths.md) and [exponent 6](https://github.com/1337isnot1337/solved-conjectures/blob/cea833833bffc60d0ca914dcf289f342ffdc54d0/research/balan-jiang-factorization/paths.md) versions by controlling large coordinates over the entire trajectory in logarithmic depth.

## Exact finite checks

Run `python3 -I -O -B check_paths.py` from the directory containing this note. The standard-library script constructs three rational examples in the original coordinates, tests positive definiteness by exact elimination, and forms the two quadratic forms using the nonconstant interpolation. It checks the exact trace formula and the upper bound on the sum of energies.

| Order | Endpoint norm | Trace pairing |
| ---: | ---: | ---: |
| 40 | 0 | −1/40 |
| 96 | 1/3 | −24/1225 |
| 176 | 1/2 | −11/625 |

These examples deliberately impose the endpoint angles. They check the coordinate changes and the pairing. They do not establish the random mixing event or certify the asymptotic lower bound by computation.

## Matching upper bound for the random examples

The [random-cut argument](path-order.md) proves the matching order on the distribution in the path proof, conditional on the angle and uniform spreading events which hold with probability tending to one. The lower bound still applies to arbitrary complex decompositions. This does not rule out better lower bounds from differently chosen paths or other matrices.

I checked the following possible sources of error.

* The spreading bound uses the count for **every** input. No independence between a Schur coefficient and the matrices on its own arm is assumed.
* The middle interval contains repeated bases. All averaging windows stay in the two mixing arms. The gap crossing the middle has at most $p/2$ actual mixing steps.
* The Schur complement is taken in transported coordinates. The difference between it and the common smaller form is positive semidefinite. Independence of the window choices removes all off-diagonal blocks of the centered term after averaging. Simply averaging a factorization with a common shift at every knot would not justify this step.
* The cost bound uses an exact finite rank-one decomposition. The Gaussian covariance error is subtracted from the reserved diagonal. Dropping a positive semidefinite error by an assumption of monotonicity of the cost would not suffice.

Run `python3 -B check_order.py` in this directory. The [exact check](check_order.py) groups Gaussian pairings by their number of cross pairs for all 32 odd degrees through 63. It verifies the two polynomial coefficients and the second-moment bounds. For paths of lengths 11 and 23 it compares direct elimination with the gap formulas using rational recurrences, including the two different endpoint conditions. It checks the centered covariance identity on 9 and 20 pairs of moving knots respectively. These checks do not certify the asymptotics. This is an author audit, without independent review or Lean verification.
