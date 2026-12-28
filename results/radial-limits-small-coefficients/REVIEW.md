# Review and sources for radial limits of power series with bounded coefficients

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3301)

## Exact target

M. Ortel and W. Schneider, [*Radial limits of functions of slow growth in the unit disk*](https://journals.msp.org/mscand/article/download/1527/1526), Mathematica Scandinavica 56 (1985), 287–310. On page 291 they write: “We do not know if it is possible to arbitrarily specify almost everywhere the radial limits of a function with *bounded* Taylor coefficients.” W. K. Hayman and E. F. Lingham state it as [Problem 5.78](https://arxiv.org/pdf/1809.07200) for Borel functions with values in $`[-\infty,\infty]`$. Corollary 2 of the proof answers both forms.

## What was known

- J.-P. Kahane and Y. Katznelson (1971): every measurable function on the circle is the radial limit almost everywhere of an analytic function. We know this result from the later papers and did not see the full text.
- Ortel and Schneider (1985): the same with $`|f(z)|\le M(|z|)`$ for any given nondecreasing unbounded $`M:[0,1)\to(0,\infty)`$, and so with $`|a_n|\le C_n`$ for any given $`C_n\to\infty`$. They also prescribe the lower and upper limits.
- G. Kozma and A. Olevskiĭ, [*An “analytic” version of Menshov’s representation theorem*](https://arxiv.org/pdf/math/0512003) (2005): every measurable function is represented by a power series with coefficients in $`\ell^{2+\epsilon}`$ for all $`\epsilon>0`$, with convergence in measure. This does not give radial limits almost everywhere.

- S. Charpentier, and K. Maronikolakis in [*Universal radial approximation in spaces of analytic functions*](https://arxiv.org/pdf/2106.04002) (2021), study functions whose dilates approximate all continuous functions on compact parts of the circle. The approximation is along a sequence of radii that depends on the target. So it does not prescribe the full radial limit.

The growth condition (B) and the statement on lower and upper limits are due to Ortel and Schneider. The new part is that the coefficients can be bounded, and even tend to zero almost as fast as square summable sequences.

## Proof review

Two Claude sessions that took no part in the work each read the whole argument on 27 December 2026 and found no gap. Both read the [first version](https://github.com/1337isnot1337/solved-conjectures/blob/129b07884c2b7ffb63cad2c7ba558dcc8a18453f/research/radial-limits-small-coefficients/PROOF.md) (Git blob `df789c0caea1e7955d3b43aa9a83aab64338162c`). They checked these points.

- Lemma 4: the expansion of $`G`$ at infinity, the function $`q`$ at $`-1`$ and at infinity, and the hypotheses of Runge’s theorem.
- Lemma 5: the angle and distance estimates for one factor, the two coefficient bounds, that $`B`$ does not depend on $`\eta`$, the measure of $`E`$, and the case distinction along a radius with exactly one factor in transition.
- Section 3: the order in which the constants are chosen, the estimates (4) to (6), the disjoint exponents, and the statements (A), (B) and (C).
- The corollaries with infinite values, and the remarks.

The published text adds one half sentence to that version. In the proof of Lemma 5 the degree $`d`$ is taken to be at least 1, as one reader suggested.

One reader compared the description of the paper by Kozma and Olevskiĭ with the source. The author session compared the question with the paper of Ortel and Schneider and with Hayman and Lingham. The readers did not check priority.

The proof cites without proof Runge’s theorem, the Borel–Cantelli lemma and the density of trigonometric polynomials in measure. The remarks use Abel’s theorem and Privalov’s uniqueness theorem.

These are internal mathematical reviews by AI systems. The proof has not been refereed. A [Lean proof](FORMALIZATION.md) was added later.

## Earlier work

Searches on 27 December 2026 covered arXiv, Hexagon, GitHub, public collections of problems solved with AI, the web and this collection. None gave an answer to the question. This is a bounded search and does not rule out unindexed work.
