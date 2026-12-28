# Rubel’s light open criterion for functions homeomorphic to harmonic functions

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

Let $`u`$ be a continuous real function on $`\mathbb R^n`$. L. A. Rubel asked when $`u`$ becomes harmonic after a homeomorphism of $`\mathbb R^n`$. He proposed a criterion: $`u`$ is the first component of a light open mapping of $`\mathbb R^n`$ into $`\mathbb R^n`$. A mapping is open if it maps open sets to open sets, and light if its fibres are totally disconnected. For $`n=2`$ this goes back to a theorem of Stoilow. The source prints the mapping with $`n+1`$ components, and we use the natural reading with $`n`$. The question whether the criterion is necessary and sufficient in higher dimensions is [Problem 3.20](https://arxiv.org/pdf/1809.07200v2#page=67) in *Research Problems in Function Theory* by Hayman and Lingham. The 2018 edition reports no progress.

**Theorem.** The criterion is not sufficient for any $`n\ge3`$. Let $`\phi(s)=e^{-1/s^2}\sin\frac1s`$ for $`s\ne0`$ and $`\phi(0)=0`$. Set

```math
U(x)=\bigl(x_1^2-x_2^2+\phi(x_3),\;2x_1x_2,\;x_3,\dots,x_n\bigr).
```

This mapping is smooth, open and onto, and each point has at most two preimages. Its first component is not equal to a harmonic function, or to any real analytic function, after a homeomorphism of any neighbourhood of the origin.

This answers the question whether the criterion is sufficient. We do not treat the question whether it is necessary for nonconstant functions. (A constant function is harmonic but is never the first component of an open mapping.) The larger problem behind it, a topological description of harmonic functions in $`\mathbb R^n`$ for $`n\ge3`$, stays open. [Enciso and Peralta-Salas (2013)](https://arxiv.org/abs/1007.5181) study which hypersurfaces can be level sets of harmonic functions.

## The proof

* **The mapping.** $`U`$ is the mapping $`(w,x_3,\dots,x_n)\mapsto(w^2,x_3,\dots,x_n)`$ with $`w=x_1+ix_2`$, followed by a diffeomorphism that adds $`\phi(x_3)`$ to the first coordinate.
* **Loops in the zero set.** The zero set of the first component is given by $`x_1^2=x_2^2-\phi(x_3)`$. In each interval on which $`\phi\lt0`$ it contains a closed curve around a hole. These intervals accumulate at $`0`$, so there are such curves in every neighbourhood of the origin.
* **Comparison.** The zero set of a real analytic function is locally contractible, by a theorem of Łojasiewicz. Harmonic functions are real analytic. So no homeomorphism can take one zero set to the other near the origin.

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3752) with Claude Opus 5.6.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-light-open-criterion/PROOF.md) is complete and uses no computation.

**Lean status:** full. The [formal proof](FORMALIZATION.md) disproves sufficiency in every dimension at least three. The argument with critical values shows that no homeomorphism near the origin makes the first component real analytic.

The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/rubel-light-open-criterion/REVIEW.md) describes the independent readings and the search for earlier answers. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3588).
