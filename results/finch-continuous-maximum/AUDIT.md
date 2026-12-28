# Sources and checks for the continuous Finch problem

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

[Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3436)

## Statements

Steven Finch, [*A Convex Maximization Problem: Continuous Case*](https://arxiv.org/abs/math/9912036), 5 December 1999.

* [Page 1](https://arxiv.org/pdf/math/9912036#page=1) specifies the class $`X`$, the integral and the proposed maximizing function. The constraints include $`y=x`$. The functions are continuous and need not be convex, increasing or differentiable. Finch proves the power-function criterion (i) on p. 2. We claim (ii), a counterexample to (iii), and the justification of the proposed recursion.
* [Pages 3 and 4](https://arxiv.org/pdf/math/9912036#page=3) explain which parts were left open. The maximum on p. 4 excludes $`y=x`$, which can never maximize because $`a(x)\ge x`$. At $`x=8`$ the recursive derivative in the p. 1 prescription is interpreted from the right at $`y=2`$. Equivalently take the continuous extension. We verify this prescription and its equivalence with the maximum. The argument does not use or audit every algebraic expansion in the table on p. 3. Any proposed continuation from $`[2,3)`$ already fails to maximize the integral if it is feasible.
* [Page 5](https://arxiv.org/pdf/math/9912036#page=5) gives the discrete maximum recurrence, the observed junctions and the infinite coincidence conjecture. We prove the conjecture, account for every point of nonanalyticity and give the missing value at 245395. We do not classify the other coincidences inside analytic pieces.

## Scope of the earlier results

The discrete sequence is [OEIS A014011](https://oeis.org/A014011). The discrete optimization in [Finch’s companion paper](https://arxiv.org/abs/math/9912035) has its own [prior solution](https://github.com/TenLights-Nanxiao/real-reciprocal-maxima/commit/be72b73d3c78d396de715fa9b64a866a6b1382e5). Its [manuscript](https://github.com/TenLights-Nanxiao/real-reciprocal-maxima/blob/be72b73d3c78d396de715fa9b64a866a6b1382e5/paper.typ) explicitly separates the continuous variational problem. We [withdrew our discrete claim](https://github.com/1337isnot1337/solved-conjectures/issues/3412#issuecomment-8122703998) on finding it. Neither the discrete optimization nor the reciprocal maximum over sum-free sequences in [Erdős 876](https://www.erdosproblems.com/876) is part of this result.

There is a direct connection for part (ii). For $`0\le t<1`$ the samples $`x_i=f(i+t)`$ satisfy the discrete inequalities since $`x_1\ge1`$ and
```math
 f(i+t)\ge(j+t+1)(i+t-f(j+t))\quad(1\le j\le i,\ i\ge2).
```
If $`i-f(j+t)`$ is positive this dominates $`(j+1)(i-f(j+t))`$. Otherwise use positivity of $`f`$. A uniform bound on all such discrete reciprocal sums therefore bounds the integral by averaging in $`t`$. We give a self-contained bound in the continuous setting and make no priority claim for finiteness alone. This observation does not imply continuous optimality or the theorem about junctions.

## Independent checks

Two independent internal Codex readers reviewed the full integral argument and its sources. One of them also reviewed the junction argument against p. 5. These are written mathematical checks, without external refereeing. A [Lean proof](FORMALIZATION.md) was added later. The reviewed SHA-256 digests are

* `PROOF.md` — `30a788fca754c7698415d63da5290f96a234a15b1dc4f5d343dde1457d4e287b`
* `JUNCTIONS.md` — `33230cb2ce183fde3d05ee37c938df3b4c41bfe5fcda36a3ed09055c6903f22a`

The [reviewed sources](https://github.com/1337isnot1337/solved-conjectures/tree/027efa3e9d00ac3d53d4d313f38f10d93286c913/research/finch-continuous-maximum) precede a whitespace change for GitHub’s display of multiline formulas. We checked that removing whitespace gives identical proof text in each case. The published SHA-256 digests are

* `PROOF.md` — `5d0fcafcf09bd937c6f8995a88a95b2f1daf8b49f3730061144a9b9c91221a06`
* `JUNCTIONS.md` — `45bf4b168ef3f10a3103c0e0d6b8f3876c8e4d9658cfcb3a805de76863ecff8d`

For the level-set estimate the readers checked why the second point lies beyond 2 even when the ratio threshold exceeds 1. For the modification they checked the signs of the two supporting-line gaps, the diagonal and every choice of which variable is in the lowered interval. The gain coefficient $`1/72`$ exceeds the two loss coefficients $`49/4000`$ and $`2\cdot10^{-4}`$ by more than $`1/1000`$. The maximum recursion agrees at each integer cutoff and its maximizing argument is unique.

For the coincidences the discrete supporting inequality remains valid even when the test index is at or below the contact. Completing the square works simultaneously in both domains. The first coordinates in all three rows were traced by hand, including the step from $`(1781,93925,85)`$. For the classification, the derivative of the contact map stays positive on either analytic side. The inverse sends two distinct one-sided curvature limits to two distinct limits. Finite descent to $`(2,8]`$ rules out unlisted junctions.

## Literature check

We searched for the titles, arXiv identifiers, Finch, Levine and O’Sullivan, the integral, discrete and continuous coincidences, nonanalytic points, the sequence identifiers and distinctive strings of junctions from Finch’s table. We checked [Finch’s bibliography](https://www.mit.edu/~sfinch/), arXiv, DataCite, Crossref, OpenAlex, Semantic Scholar, OpenCitations, OEIS, public web results, both repository branches, issues and pull requests. [OpenAlex](https://api.openalex.org/works?filter=cites:W4214762891) and [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1007/BF00122431?fields=title,citationCount,citations.title,citations.year) both led from the [1992 problem](https://doi.org/10.1007/BF00122431) to the two 1999 papers. Neither indexed a later citation of the [continuous paper](https://api.openalex.org/works?filter=cites:W1675191680) when checked.

Results such as [Hu and Zhang](https://doi.org/10.1007/s10114-016-5650-9) and [Xue](https://ccj.pku.edu.cn/Article/DownLoad?id=374328001&type=ArticleFile#page=1) concern asymptotics for the discrete sequence or expressions derived from it. We used the accessible abstracts to distinguish their questions. We also checked the [repository’s prior-art venues](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/prior-art-venues.md), including personal proof repositories, Omega, [Principia’s modules and solution backup](https://github.com/PrincipiaMathOrg/math-solutions/tree/a1b33719539381f690f2658716ce496d796bd7c9), open-math-agents, formal-conjectures, Hexagon, Palomar and OpenAI’s manuscript index. The Conjectures.io results page timed out, so we checked its [public catalogue](https://github.com/conjectures-io/conjectures-validator/blob/main/data/catalog.json). Some GitHub code searches were rate limited. We found no earlier counterexample to (iii) or proof of the coincidence conjecture as of 27 December 2026. These searches cannot establish priority.
