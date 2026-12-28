# Power series that are bounded on their singular set

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

**Prior work.** This answer was not the first. Yiyuan Wang, Ao Xiao and Fangfang Zhou posted [*A Tauberian theorem for Taylor series with arbitrary boundary singular sets*](https://hexagonmath.org/abs/2612.08320v1) on 26 December 2026, one day before ours. They prove the same theorem, also with bounds that may depend on the point. Cite that paper for the result. This page keeps our later proof, which we found independently. It is unranked and is not counted as a new resolution. [Details](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ransford-singular-set/REVIEW.md#earlier-work)

Let $`f(z)=\sum_{n\ge0}a_nz^n`$ have radius of convergence 1. A point of the unit circle $`\mathbb T`$ is singular if $`f`$ does not extend analytically across it. Let $`E`$ be the set of singular points.

**Theorem.** If the partial sums $`\sum_{n=0}^Na_n\xi^n`$, $`N=0,1,2,\dots`$, are bounded for each $`\xi\in E`$, then $`a_n\to0`$, and the power series converges to $`f(\xi)`$ at every $`\xi\in\mathbb T\setminus E`$.

In 1987 [Allan, O’Farrell and Ransford](https://doi.org/10.1112/blms/19.6.537) proved this for sets $`E`$ of measure zero, with one bound for all $`\xi\in E`$. Ransford asked whether it remains true if $`E`$ has positive measure. This is [Problem 5.72](https://arxiv.org/pdf/1809.07200v2#page=112) in *Research Problems in Function Theory* by Hayman and Lingham, whose 2018 edition reports no progress. The answer is yes, for every set $`E`$. The bound may also depend on $`\xi`$, which [Debruyne and Vindas](https://arxiv.org/abs/1604.05069) had shown for sets of measure zero.

The 1987 theorem extends the theorem of Katznelson and Tzafriri on power-bounded operators and holds for functions with values in a Banach space. For positive measure this is different. The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ransford-singular-set/PROOF.md#7-remarks) includes a simple example with values in $`c_0`$ whose partial sums are bounded on all of $`\mathbb T`$ and whose coefficients do not tend to 0.

## The proof

By a theorem of M. Riesz it is enough to show that $`a_n\to0`$. Suppose this fails.

* **Shifted coefficients.** Along some $`n_k`$ the shifted sequences $`(a_{n_k+m})_m`$ converge to a sequence $`b\ne0`$. The distribution $`\sum b_m\xi^m`$ vanishes outside $`E`$, because $`f`$ is analytic there.
* **Gaps of $`E`$.** Cut the complement of $`E`$ into arcs whose lengths are comparable to their distances from $`E`$. The integral of a partial sum over such an arc is at most a constant times its length, since one summation by parts compares it with the partial sums at a nearby point of $`E`$. The lengths have a finite sum, so in the limit the complement of $`E`$ contributes nothing.
* **Orthogonality.** It follows that $`\sum b_m\xi^m`$ is a bounded function $`g`$ on $`E`$. It also follows that a late partial sum has inner product about $`\|g\|^2`$ with $`\xi^{n_k}g`$ in $`L^2(E)`$, for every earlier $`n_k`$. These functions are almost orthogonal to each other. So the norms of the partial sums in $`L^2(E)`$ are unbounded, which contradicts the hypothesis.

If the bound depends on $`\xi`$, Baire’s theorem gives an arc on which it is uniform, and the argument is applied there.

## Verification

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ransford-singular-set/PROOF.md) is complete and uses no computation. There is no Lean formalization. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ransford-singular-set/REVIEW.md) describes the independent readings and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3306).
