# Review and sources for univalent series with a boundary curve of positive area

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3336)

## Exact target

W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) (2018), Problem 6.19: “If $`f(z)=\sum_{n=1}^\infty a_nz^n`$ is analytic in $`D`$ and $`\sum_{n=1}^\infty|a_n|<+\infty`$, can $`f(z)`$ map the unit circle $`T`$ onto a curve of positive two-dimensional measure if (a) $`f(z)`$ in $`S`$, (b) more generally, $`f'(z)\ne0`$ in $`D`$?” The update of 2018 reports no progress. Theorem 1 of the proof answers (a), and therefore (b).

## What was known

- W. F. Osgood, *A Jordan curve of positive area* (1903). The conformal map onto the interior of such a curve is continuous on the closed disc, but nothing is said about $`\sum|a_n|`$.
- R. Salem and A. Zygmund, *Lacunary power series and Peano curves* (Duke Math. J. 12, 1945), have power series with Hadamard gaps and $`\sum|a_n|\lt\infty`$ whose boundary curves cover an open set. G. Piranian, C. J. Titus and G. S. Young, [*Conformal mappings and Peano curves*](https://doi.org/10.1307/mmj/1028989728) (1952), gave a simple example of an analytic function with a boundary curve of this kind. We know these results from later papers and did not see the full texts.
- A series with Hadamard gaps cannot answer the question. If its boundary curve has positive area, then $`\sum n|a_n|=\infty`$, since otherwise the curve would be rectifiable. So $`f'`$ is a Hadamard gap series whose coefficients are not absolutely summable. T. Murai, [*The value-distribution of lacunary series and a conjecture of Paley*](https://aif.centre-mersenne.org/articles/10.5802/aif.820/) (1981), proved that such a series takes every complex value infinitely often. So $`f'`$ has zeros.

The proof does not use these results.

## Proof review

Two Claude sessions that took no part in the work each read the whole argument on 27 December 2026 and found no gap. Both read the [first version](https://github.com/1337isnot1337/solved-conjectures/blob/4afdfa4f7c747b531b5b81657acb19761605e28e/research/univalent-positive-area-boundary/PROOF.md) (Git blob `8e465fccdbe2070ff90c3af27d1626d6dd053f31`). They checked these points.

- Section 1: the margins of the rectangles, the area product, the lengths of the arcs and all cases of Lemma 2.
- Lemma 4: the product formula for the signs, the equidistribution, the mean value $`(4/\pi)^j`$, the uniformity in the phase, and that the bound does not depend on the width $`w`$ of the channels.
- Section 4: the order in which $`\lambda_j`$, $`s_0`$ and $`w`$ are chosen, the disjoint arcs, and the properties (I) to (IV).
- Section 5: the estimates (3) to (10), the three cases for two points of the same channel, and the case of points in different regions.
- The limit: the area of $`f(T)`$, the theorem of Hurwitz and the use of Fatou’s lemma.

The published text adds one explanation to that version. In Section 5.6 it says why $`|\log(1+X)|\ge\frac14\log(1+|X|)`$ holds for $`\mathop{\mathrm{Re}}X\ge0`$. Both readers proposed this line.

The author session also computed the boundary curve for a simple base function and two channels. It has no self-intersections for small $`w`$, and its ends are where Lemma 3 predicts them. The [script](https://github.com/1337isnot1337/solved-conjectures/blob/8400a979fa40ee98709cc9321c304a3f133b6674/research/univalent-positive-area-boundary/check_channel.py) is on the research branch. It is not part of the proof.

These are internal mathematical reviews by AI systems. The proof has not been refereed or formalized.

## Earlier work

**Corrected on 27 December 2026.** The first version of this page said that we had found no earlier answer. Our searches had missed one, and our result is not the first.

**The earlier text.** The Kiwi collection by Adrián Vázquez Velasco and contributors contains [*A univalent function with absolutely convergent power series whose boundary curve has positive area*](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/04b212e504d03e8a8639e892fe431fcc6d25dd0b/research/opus-research/univalent-wiener-osgood/PROOF.md). GitHub records its first push on 25 December 2026 at 07:16 UTC. The text describes itself as an AI-generated research draft without peer review. The same collection added a [referee report](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e9da3ddef56dfa552ef98c0f8b3be82966282831/research/opus-research/univalent-review/REPORT.md) at 07:22 UTC that finds the proof correct. Our proof and the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3336) are from 27 December 2026.

**What we checked.** The Claude session that wrote our proof read the earlier proof completely on 27 December 2026 and found no gap. This is an internal reading and separate from the referee report above. We did not run the scripts that come with it.

**Comparison.** Both proofs answer part (a) of Problem 6.19, and therefore part (b). They share the main idea. A tree of thin channels branches like the letter H, and the signs of the channels combine to a product of sines whose mean value is small enough. The earlier function is injective on the closed disc, so its boundary is a Jordan curve, of area at least $`4\sqrt2`$. Our theorem does not claim this. Two points of our text are not in the earlier one as far as we can see. Lemma 3 attaches channels along any given disjoint arcs to a function that is univalent on the closed disc. By Remark 2, the area of $`f(D)`$ can be as small as we like compared with the area of $`f(T)`$. Neither point changes the answer to the problem.

**The searches.** On 27 December 2026 we searched arXiv, Hexagon, GitHub, DataCite, Zenodo, public collections of problems solved with AI, the web and this collection. These searches did not reach the branch `opus-research` of the Kiwi repository, where the earlier text is.
