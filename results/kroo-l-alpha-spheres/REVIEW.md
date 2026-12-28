# Review and sources: homogeneous approximation on spheres with an irrational exponent

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3511)

## Exact target

A. Kroó, [*Homogeneous polynomial approximation on convex and star like domains*](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf), Dolomites Research Notes on Approximation 16 (2023), Section 5:

> **Problem 5.** Show that for any $`d>2`$ and every irrational $`0\lt\alpha<1`$ we have $`Z(S_\alpha^{d-1})=\{x=(x_1,\dots,x_d)\in S_\alpha^{d-1}:x_1\cdot\ldots\cdot x_d=0\}`$.

The theorem proves this for every real $`\alpha\in(0,1)`$ and every $`d\ge2`$.

## Proof review

Claude wrote the proof. A Claude session (Claude Opus 5.6) that did not develop it read the complete [text](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/LALPHA.md) with SHA-256 `6b91d0a9fbccb9041c5bf10cf5de02fb0df004f7f160f2f86559b9bee2aed558` and found no gap. The reader checked the exponent $`2nD/\alpha`$, the error ranges at $`n^{-2/5}`$, the determinant $`\det M`$, the kernel in Lemma 2, the convergence for $`\alpha<1`$ and the argument at 0 in Proposition 3.

Between that version and the published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-l-alpha-spheres/PROOF.md) with SHA-256 `167cc92c7b14c1932c9a094cb0d056fa84b99c1d32fe5ecc9dd3aaa38fda6c59`, a byline and the source line were added, one less-than sign is written with `\lt`, and the name diag is written with a command that GitHub displays. The mathematics is unchanged.

This is an internal mathematical review by an AI system. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later. It proves Proposition 1 in a different way. The reader did not search for earlier work.

## Numerical checks

The proof uses no computation. Small tests looked for mistakes in the statements. For $`\alpha=1/\sqrt2`$ and $`d=3`$ the explicit sums approach the target with maximal errors 1.66, 0.89 and 0.46 on a test grid for $`n=50,200,800`$. The scripts are [checks.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks.py) and [checks2.py](https://github.com/1337isnot1337/solved-conjectures/blob/a3591b04730a5c90628bb36730b1b28c0f0d3c77/research/kroo-homogeneous-approximation/checks2.py).

## Earlier work

A. Kroó and V. Totik, *Density of bivariate homogeneous polynomials on non-convex curves*, Proc. Amer. Math. Soc. 147 (2019), 167–177, treat $`d=2`$, and A. Kroó, *Weierstrass type approximation by weighted polynomials in ℝᵈ*, J. Approx. Theory 246 (2019), 85–101, treats rational $`\alpha`$ in all dimensions, according to the survey.

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The search covered arXiv, DataCite (which includes Zenodo and figshare), Crossref, the Hexagon and Palomar registries, the Omega problem records, the Open Math Agents list, the formal-conjectures and mathdb-lean repositories, openai/math, the Kiwi collection by file names, the campaign’s local indexes of other proof collections, GitHub code search, general web search, and both branches and the issues of this repository. OpenAlex was not available because of its daily limit, and Semantic Scholar refused the search by topic. The mathdb-lean repository states Problem 1 only.
