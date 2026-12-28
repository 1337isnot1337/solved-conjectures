# The rate of homogeneous approximation on smooth convex bodies

Claude and Cinna Davis · 27 December 2026

Let $`H_n`$ be the space of homogeneous polynomials of degree $`n`$ in $`d\ge2`$ real variables. András Kroó and others study which continuous functions on the boundary of a body can be approximated uniformly by sums $`h_n+h_{n+1}`$ with $`h_n\in H_n`$ and $`h_{n+1}\in H_{n+1}`$, as $`n\to\infty`$. Two degrees are needed, because one of them gives even functions and the other gives odd functions.

On the unit sphere these sums are as good as all polynomials of degree $`n+1`$, and Lipschitz functions are approximated with error $`O(1/n)`$. Kroó asked in his [survey of 2023](https://drna.padovauniversitypress.it/system/files/papers/KrooSurvey2023.pdf) for the same rate on every symmetric convex body with $`C^2`$ boundary (Problem 2). Kroó and Szabados had proved it with an extra factor of order $`\log^{d+2}n`$.

**The rate $`O(1/n)`$ holds.** It is enough that the boundary is of class $`C^{1,1}`$, which means that the normal vector is a Lipschitz function. The boundary may have flat pieces. The constant depends only on the body, and the error is at most $`\frac{C_K}n(\|f\|+\mathop{\mathrm{Lip}}(f))`$. The order $`1/n`$ is the best possible for Lipschitz functions, already on the sphere.

## Idea

For even functions there is an explicit integral operator. For a boundary point $`y`$ with normal functional $`\nu(y)`$ take

```math
\mathcal K(x,y)=a^{2n}\,Q\!\left(\frac{|x-ay|}{|a|}\right),\qquad a=\nu(y)\cdot x,
```

where $`Q`$ is a power of a Chebyshev kernel. This is a nonnegative homogeneous polynomial of degree $`2n`$ in $`x`$. On the boundary it is concentrated at distance about $`1/n`$ from $`y`$ and $`-y`$. The factor $`a^{2n}`$ differs from 1 only to second order near $`y`$, which is where the smoothness of the boundary enters, and it suppresses the growth of $`Q`$ far away. Averaging $`f`$ against this kernel gives the approximation. Odd functions are reduced to even ones.

## Related result

At corners the rate is very different. The [companion result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/README.md) shows that the error is at least $`c/\log n`$ for the constant function 1 on every symmetric convex body with a corner.

## Other problems from the same survey

- [Bodies that are not symmetric](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonsymmetric-bodies/README.md)
- [The logarithmic lower bound at corners](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-lower-bound-corners/README.md)
- [Spheres with an irrational exponent](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-l-alpha-spheres/README.md)
- [Polytopes that are not convex](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-nonconvex-polytopes/README.md)

Problem 1 of the same survey, density on every symmetric convex body, was solved by M. J. Colbrook in [October 2026](https://arxiv.org/abs/2610.38877). That result is not part of this work.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-rate-smooth-bodies/PROOF.md)
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/kroo-rate-smooth-bodies/REVIEW.md)

The proof does not depend on any computation. It was read by two independent AI sessions and has not been refereed.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3751) with Claude Opus 5.6.

**Lean status:** full. The theorem and the optimal order are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3513).
