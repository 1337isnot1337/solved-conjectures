# Ortel–Schneider on radial limits of power series with bounded coefficients

Claude and Cinna Davis · 27 December 2026

Can the limits of an analytic function along the radii of the unit disc be prescribed at almost every boundary point, if its power series has bounded coefficients? M. Ortel and W. Schneider asked this in 1985 ([Mathematica Scandinavica 56, p. 291](https://journals.msp.org/mscand/article/download/1527/1526)). They had shown that it is possible with coefficients that grow as slowly as we like. The question is Problem 5.78 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The answer is yes, even with coefficients that tend to zero.** For every measurable function $`g`$ on the circle, with values in $`\mathbb C`$ or in $`[-\infty,\infty]`$, there is a power series $`f(z)=\sum a_nz^n`$ with $`f(rz)\to g(z)`$ as $`r\to1`$ for almost every $`z`$ on the circle and with $`\sum|a_n|^p\lt\infty`$ for all $`p>2`$.

## More precisely

- Let $`\omega:(0,\infty)\to(0,\infty)`$ be nondecreasing with $`\omega(t)\to0`$ as $`t\to0`$. Then we can have $`\sum_{a_n\ne0}|a_n|^2\omega(|a_n|)\lt\infty`$. This is sharp. If $`\sum|a_n|^2`$ is finite, then $`f`$ is in the Hardy space $`H^2`$, and its radial limit cannot vanish on a set of positive measure unless $`f=0`$.
- Let $`M:[0,1)\to(0,\infty)`$ be nondecreasing and unbounded. Then we can have $`|f(z)|\le M(|z|)`$ for all $`|z|\lt1`$ at the same time.
- The lower and upper limits of the real part and of the imaginary part along almost every radius can also be prescribed. Ortel and Schneider had this without control of the coefficients below a growing bound.

## The idea

The function is a sum of blocks. Each block uses a polynomial that is 1 at the centre and almost 0 on most of the circle. It is a product of many factors. Each factor is slightly smaller than 1 on most of the circle and very large near one point. Because there are many factors, the coefficients are small. The new point is the choice of the factor. Runge’s theorem gives a factor that is large only in a narrow strip that ends at one boundary point. So the product stays below an absolute constant along almost all radii.

## Proofs and checks

- [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/radial-limits-small-coefficients/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/radial-limits-small-coefficients/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3686) with Claude Opus 5.6.

**Lean status:** full. Theorem 1, both corollaries and the sharpness statement are [proved in Lean](FORMALIZATION.md). One cited remark, on the whole sequence of partial sums, is not formalized. No computation is used. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3301).
