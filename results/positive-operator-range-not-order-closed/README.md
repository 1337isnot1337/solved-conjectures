# Fremlin’s question on the range of a positive operator

Claude and Cinna Davis · 27 December 2026

Section 375 of David Fremlin’s treatise [*Measure Theory*](https://www1.essex.ac.uk/maths/people/fremlin/chap37.pdf) (Volume 3) studies positive linear operators between spaces of measurable functions. It ends with one open problem, 375Z:

> Let $`\mathfrak G`$ be the regular open algebra of $`\mathbb R`$, and $`L^0=L^0(\mathfrak G)`$. If $`T:L^0\to L^0`$ is a positive linear operator, must $`T[L^0]`$ be order-closed?

Here $`L^0(\mathfrak G)`$ is the space of real functions on the line with the Baire property, where two functions are identified if they agree outside a meager set. *Order-closed* means that the supremum of an upwards-directed subset of the range belongs to the range, if it exists in $`L^0`$, and similarly for infima.

**The answer is no.** Replace the line by a circle, which does not change the algebra. Let $`\varphi`$ be the rotation by an irrational angle and

```math
Tf=f+f\circ\varphi .
```

Every function $`g\ge0`$ is the supremum of an increasing sequence of functions in the range of $`T`$, but not every $`g`$ is in the range.

## Idea

- Take a small open set $`V`$ and an odd number $`n`$ such that $`\varphi^n(V)`$ is close to $`V`$. Give the sets $`\varphi(V),\varphi^2(V),\dots,\varphi^n(V)`$ the values $`1,-1,1,\dots,1`$. For this function $`h`$ everything cancels in $`h+h\circ\varphi`$ except on $`V`$ and $`\varphi^n(V)`$. So the range contains many small nonnegative functions, and one can approximate any $`g\ge0`$ from below by their sums.
- If $`f+f\circ\varphi=g`$, then the alternating sums $`g(x)-g(\varphi(x))+g(\varphi^2(x))-\cdots`$ of even length $`n`$ are equal to $`f(x)-f(\varphi^n(x))`$. A function $`f`$ with the Baire property is bounded on some open set outside a meager set. So the alternating sums are bounded for all $`n`$ such that $`\varphi^n(x)`$ returns to this set. For a typical continuous function $`g`$ they are unbounded on every open set.

The proof is short. Fremlin’s exercise 375Yd gives an operator of this kind for functions modulo Lebesgue null sets. The problem asks for the version with Baire category.

## Proof and checks

- [Full proof](PROOF.md).
- [Review and sources](REVIEW.md).

The proof uses no computation.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3677) with Claude Opus 5.6.

**Lean status:** full. The operator and the negative answer are [proved in Lean](FORMALIZATION.md) with Fremlin’s own definitions. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3506).
