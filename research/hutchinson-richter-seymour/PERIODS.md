# Small representatives of a finite cohomology class

We need a lattice estimate sensitive only to cycles that **detect the specified class**. Bounding the ordinary shortest dual vector would also require long cycles on which the class vanishes. That may fail after cutting the surface.

## Lattice estimate

Let V be an n-dimensional real normed space with full lattice $`\Lambda`$, dual lattice $`\Lambda^*`$ and dual norm $`\|\cdot\|_*`$. Suppose $`x\in V`$ and

```math
\|\gamma\|_*\ge D
\quad\text{whenever}\quad
\gamma\in\Lambda^*,\qquad \gamma(x)\notin\mathbb Z,
```

with $`D>0`$. Then

```math
\min_{a\in\Lambda}\|x-a\|\le A(n)/D.
```

One can take $`A(n)=n^{3/2}`$. Alternatively one can take $`A(n)=C n\log(2n)`$ with an absolute constant C. We use n positive and take C at least one. Rank zero is trivial.

Here are the details of the Gaussian argument. Write $`\rho(B)=\sum_{z\in B}\exp(-\pi |z|^2)`$ in Euclidean coordinates, with the corresponding dual coordinates on the dual. For $`s>0`$, Poisson summation gives

```math
\frac{\rho((\Lambda-x)/s)}{\rho(\Lambda/s)}
=
\frac{\sum_{\gamma\in\Lambda^*}
 e^{-\pi s^2|\gamma|^2}\cos(2\pi\gamma(x))}
 {\rho(s\Lambda^*)}.
```

In particular a shift cannot increase the Gaussian mass. See [Rothvoss, *Lattices*, Lemmas 4.20–4.21](https://sites.math.washington.edu/~rothvoss/archive/lecturenotes/lattices.pdf). If the mass of the dual vectors detecting x is small, then the ratio is close to one, regardless of the number of short dual vectors annihilating x modulo the integers.

### Explicit estimate

By the symmetric John ellipsoid theorem, choose Euclidean coordinates in which the original unit ball contains the Euclidean unit ball and is contained in its $`\sqrt n`$ dilate. Thus $`\|v\|\le |v|`$ and $`\|\gamma\|_*\le\sqrt n|\gamma|`$.

For any Euclidean lattice L and shift y, the mass of vectors of $`L+y`$ of length at least $`\sqrt n`$ is bounded by

```math
e^{-\pi n/2}\rho((L+y)/\sqrt 2)
\le e^{-\pi n/2}2^{n/2}\rho(L)
\lt \tfrac13\rho(L).
```

Indeed remove half of each exponent to get the first bound, drop the shift, and use Poisson summation at the two scales to get the factor $`2^{n/2}`$. Take $`s=n/D`$. Every detecting vector then has $`|s\gamma|\ge\sqrt n`$. The cosine formula gives a ratio larger than $`1-2/3=1/3`$. By the same tail estimate on the primal side there must be a vector of $`(\Lambda-x)/s`$ with Euclidean length below $`\sqrt n`$. This gives $`n^{3/2}/D`$ as claimed.

### Sharper asymptotic estimate

Let K be the original unit ball and $`K^\circ`$ its polar. Use the following two standard inputs from the proof of Banaszczyk’s transference theorem, in the notation of [Rothvoss, Theorem 4.39 and Lemma 4.41](https://sites.math.washington.edu/~rothvoss/archive/lecturenotes/lattices.pdf#page=93). For a symmetric convex body B write $`\ell(B)`$ for the root mean square of the B-norm of a standard Gaussian.

1. Coordinates can be chosen so that $`\ell(K)\ell(K^\circ)\le C_0 n\log(2n)`$.
2. There is an absolute $`b>0`$ such that for **any** lattice L and shift y, the Gaussian mass of $`(L+y)\setminus b\ell(B)B`$ is at most one eighth of $`\rho(L)`$. This is the cited lemma with error one eighth, after scaling B.

Take $`s=2b\ell(K^\circ)/D`$. All detecting vectors of $`s\Lambda^*`$ are outside $`b\ell(K^\circ)K^\circ`$. Hence the cosine ratio is at least three quarters. The shifted primal lattice therefore has a point in $`b\ell(K)K`$. Multiplying by s proves the claim with $`C\ge 2b^2C_0`$.

## Surface form

Let X be a connected compact orientable triangulated surface, possibly with boundary. Work relative to the entire boundary, using ordinary cohomology if the boundary is empty. Let $`p\ge2`$ be an integer and let u be a degree-one cohomology class modulo p. Suppose every closed edge walk and every edge path between boundary vertices on which u evaluates nontrivially has length at least D. The two boundary vertices may be on different boundary circles.

**Conclusion.** There is a real relative 1-cocycle c whose cohomology class is integral, reduces to u modulo p, and satisfies

```math
|c(e)|\le p A(n)/D
```

on each edge, where $`n=\mathop{\mathrm{rank}} H^1(X,\partial X;\mathbb Z)`$. For n zero, use the zero cocycle. Reduction modulo p here is a statement about the class, not necessarily its particular real representative.

**Proof.** The lattice in real cohomology is integral cohomology. Its dual is integral relative homology in degree one under the evaluation pairing. These groups are free abelian, and every u lifts to an integral class a. This follows, for example, from Poincaré–Lefschetz duality and the universal coefficient theorem. In particular the relative top cohomology group is infinite cyclic and has no p-torsion.

Use the quotient norm on cohomology obtained by minimizing the largest absolute edge value among real relative cocycle representatives. The dual norm is the least sum of absolute coefficients of a real relative cycle representing the dual class. Indeed, a functional on cocycles extends to one on all 1-cochains with the same norm by finite-dimensional Hahn–Banach. Its representing chain is a relative cycle because the functional kills coboundaries. The converse bound follows from the pairing.

For an integral homology class this last minimum can be attained by an integral cycle. Start with an integral representative z. Any real representative differs from it by the boundary of a real 2-chain with coefficients $`t_F`$ on coherently oriented triangles. On an internal edge the correction is a difference of two coefficients, with sign fixed by orientation. Boundary edges are ignored in the relative chain group. Replace every coefficient by $`\lfloor t_F+U\rfloor`$ with the **same** uniform $`U\in[0,1)`$. Each difference rounds to one of its two nearest bracketing integers, with mean equal to the original difference. Adding the integer edge coefficient of z preserves this property. Absolute value is linear between consecutive integers, so the expected sum of absolute values is unchanged. Some integral chain works at least as well.

An integral relative cycle decomposes without any extra length into directed closed walks and paths between boundary vertices. Take copies of edges according to signed multiplicity and pair arrivals with departures at each interior vertex. If the cycle detects u, some walk or path in this decomposition does too. The norm of any such integral homology class is therefore at least D.

Apply the lattice estimate to $`x=a/p`$. The detecting dual vectors are precisely the integral classes on which u is nonzero. For the resulting lattice point z the integral class $`a-pz`$ has norm at most $`p A(n)/D`$ and reduces to u. Choose a real cocycle attaining its quotient norm.
