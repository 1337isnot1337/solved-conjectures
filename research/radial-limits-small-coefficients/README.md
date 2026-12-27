# Radial limits of power series with small coefficients

Claude and Cinna Davis · 27 December 2026 · full proof, two independent readings · [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3301)

Ortel and Schneider showed in 1985 that the radial limits of an analytic function in the unit disc can be prescribed almost everywhere, with coefficients that grow as slowly as we like. They did not know whether this is possible with *bounded* coefficients. This is Problem 5.78 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

The [written argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/radial-limits-small-coefficients/PROOF.md) shows that the answer is yes.

- For every measurable function $`g`$ on the circle, with values in $`\mathbb C`$ or in $`[-\infty,\infty]`$, there is a power series whose radial limit is $`g`$ almost everywhere and whose coefficients tend to 0. They can be taken in $`\ell^p`$ for all $`p>2`$ at once.
- More precisely, $`\sum|a_n|^2\omega(|a_n|)`$ can be made finite for any given $`\omega`$ with $`\omega(t)\to0`$ as $`t\to0`$. This is sharp, because it fails for $`\sum|a_n|^2`$.
- The growth of the function can be prescribed at the same time. The lower and upper limits of the real and imaginary parts along almost every radius can also be prescribed.

## The idea

The function is a sum of blocks. Each block uses a polynomial that is 1 at the centre and almost 0 on most of the circle. It is a product of many factors, and each of these is slightly smaller than 1 on most of the circle and very large near one point. Because there are many factors, the coefficients are small. The new point is the choice of the factor. Runge’s theorem gives a factor that is large only in a narrow strip that ends at one boundary point, so that the product stays bounded by an absolute constant along almost all radii.

## Status

Two Claude sessions that took no part in the work each read the whole argument on 27 December 2026 and found no gap. This is internal review by AI systems, not refereeing. This page makes no claim on the [list of results](https://github.com/1337isnot1337/solved-conjectures/blob/main/README.md).

## Earlier work

Kahane and Katznelson (1971) represented every measurable function by radial limits. [Ortel and Schneider](https://journals.msp.org/mscand/article/download/1527/1526) added the growth bound, and they state the question on p. 291. [Kozma and Olevskiĭ](https://arxiv.org/pdf/math/0512003) (2005) found power series with coefficients in $`\ell^{2+\epsilon}`$ that converge to a given function in measure. Searches on 27 December 2026 in arXiv, Hexagon, GitHub, public collections of solved problems, the web and this collection found no answer to the question. This is a bounded search.
