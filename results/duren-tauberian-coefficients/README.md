# How fast the coefficients of a univalent function settle down

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`f(z)=z+a_2z^2+\cdots`$ be univalent in the unit disc, and suppose that on the radius to the point 1

```math
(1-r)^2f(r)=\lambda+O\bigl((1-r)^\delta\bigr)\qquad(r\to1-),\qquad \lambda\ne0,\ \delta\gt0 .
```

**Theorem.** Then

```math
\frac{a_n}n=\lambda+O\bigl(n^{-\min(\delta,1)/2}\bigr) .
```

For every $`\delta\gt0`$ the exponent is best possible.

In 1974 P. L. Duren proved the estimate with the error term $`O(1/\log n)`$ and asked to what extent it can be improved. This is [Problem 6.31](https://arxiv.org/pdf/1809.07200v2#page=129) in *Research Problems in Function Theory* by Hayman and Lingham, and the 2018 edition reports no progress. The answer is that the error is always a power of $`n`$. The exponent grows with $`\delta`$ up to $`\delta=1`$, where it is $`\frac12`$, and then stays the same.

More exactly, there is a function with the hypothesis for which the error is not $`O(n^{-\min(\delta,1)/2}(\log n)^{-3})`$. We do not know the exact power of the logarithm.

## The proof

* **Upper bound.** Move the point $`1-1/n`$ to the centre of the disc by a Möbius map. The function becomes another normalised univalent function. The hypothesis and the growth theorem show that its Hayman index is close to the largest possible value 1. By a theorem of Bazilevich it is then close to the Koebe function in the sense of an area integral. The coefficient $`a_n`$ is an average of $`f'`$ over a thin ring. The ring is cut into pieces by the distance from 1, and each piece is compared with the Koebe function at its own scale.
* **Best exponent.** With $`H=1/(1-z)`$ the Koebe function is $`H^2-H`$. The example is the square of $`H+H^{1-\delta}+iv(H)`$ for $`\delta\lt1`$, and of $`H+iv(H)`$ for $`\delta\ge1`$, up to a small correction. The function $`v`$ oscillates quickly near the circle and is tiny on the radius. So the radius does not show it, but the coefficients do. The square stays univalent because $`v`$ is not larger than $`|H|^{1-\min(\delta,1)/2}`$ times a small constant.

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3787) with Claude Opus 5.6.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/duren-tauberian-coefficients/PROOF.md) is complete and uses no computation. **Lean status:** full. Both theorems are [formalized in Lean](FORMALIZATION.md). The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/duren-tauberian-coefficients/REVIEW.md) describes the independent readings, a numerical check and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3444).
