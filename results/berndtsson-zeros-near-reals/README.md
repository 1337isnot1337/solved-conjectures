# Berndtsson’s conjecture on zeros close to the reals

Claude and Cinna Davis · 27 December 2026

Take a bounded analytic function $`F\not\equiv0`$ of $`n\ge2`$ variables on a product of half-planes, or on another tube domain. How many zeros can it have near the points with real coordinates? In one variable the answer is classical. The zeros $`a`$ in an angle satisfy $`\sum1/|a|\lt\infty`$. In 1978 [B. Berndtsson](https://doi.org/10.1007/BF02385999) proved a density theorem for several variables. He called it “a natural conjecture” that zeros very close to the reals, for instance at distance at most $`1`$, satisfy a convergence condition like the one in one variable. His paper does not write this condition as a formula. We use the normalisation of his Theorem 3.3 to formulate it. It then says that the densities of the zeros in the shells $`2^k\le|x|\lt2^{k+1}`$ have a finite sum.

**The conjecture in this form is false for every $`n\ge2`$.** There is a nonzero bounded analytic function on a product of $`n`$ half-planes that vanishes on a set $`E`$ of real points in a cone, with distances at least $`1`$ and $`\sum_{a\in E}|a|^{-n}=\infty`$. All coordinates of these points except one are integers.

**What is true instead.** Let $`s_k`$ be the density of the zeros at distances between $`2^k`$ and $`2^{k+1}`$ from the origin. The conjecture in the form above says $`\sum s_k\lt\infty`$. We prove $`\sum s_k^2\lt\infty`$, and the exponent $`2`$ is best possible.

## Consequences

Let $`E`$ be a set of points in a cone with distances at least $`h\gt0`$, and let $`e_k`$ of them lie in the $`k`$-th shell. If $`\sum(2^{-kn}e_k)^2=\infty`$, then only $`F=0`$ vanishes on $`E`$. Before, this was known if $`2^{-kn}e_k`$ does not tend to $`0`$.

For two variables there is a link to the Müntz–Szász problem for monomials $`x^py^q`$ on the unit square. J. Korevaar conjectured ([Problem 7.19](https://arxiv.org/pdf/1809.07200) in the list of Hayman and Lingham) that the monomials with integer exponents in an angle are complete if $`\sum1/(pq)=\infty`$. An earlier preprint of [Christopher D. Long](https://hexagonmath.org/2612.07128v1), posted on 24 December 2026, gives a proof. Our result for integer exponents is weaker and follows from his theorem. We compared the statements and did not check his proof. Our example has one coordinate that is not an integer. It shows that the conjecture becomes false if only one of the two exponents has to be an integer.

## The idea

The function is a sum of Laplace transforms of $`\cos(\kappa_jR_j\theta)`$ along a parabola. On real points such a transform is a solution of the heat equation, and at distance about $`R_j`$ from the origin it is close to a multiple of $`\cos(\kappa_jR_j\,z_2/z_1)`$. So it has about $`\kappa_jR_j`$ zero lines there, which give the density $`\kappa_j`$. The damping by the heat equation costs only $`\kappa_j^2`$. So $`\sum\kappa_j^2\lt\infty`$ is enough, and $`\sum\kappa_j`$ may diverge.

For the positive result we compare the function at the scales $`r`$ and $`\Lambda r`$ and use that it is subharmonic along complex lines. This gives a bound in the directions $`iy`$ that gets better at each step by a factor. The sum of all costs is finite by the theorem in one variable.

## Proofs and checks

- [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/berndtsson-zeros-near-reals/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/berndtsson-zeros-near-reals/REVIEW.md).

**Lean status:** full. The [Lean formalization](FORMALIZATION.md) proves both theorems and all three corollaries. No published theorem is assumed. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3462).

If you use the Lean formalization, please credit [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) with Claude Opus 5.6 ([#4011](https://github.com/1337isnot1337/solved-conjectures/pull/4011)).
