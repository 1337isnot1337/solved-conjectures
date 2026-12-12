# The minimum directed cyclic diameter

Fix $`k\ge2`$. For $`N>k`$, let $`D_k(N)`$ have the meaning in the [statement](README.md). Write

```math
\Delta=\{x\in\mathbb R^k:x_i\ge0,\ \textstyle\sum_i x_i\le1\},\qquad
\mu(L)=\inf\{t>0:L+t\Delta=\mathbb R^k\}.
```

Here $`L`$ is a full lattice, and $`\rho_k`$ denotes the infimum of $`\mu(L)`$ over lattices of covolume one. This number is positive by volume and finite by the example of the integer lattice. We will use

```math
\rho_k N^{1/k}-k\le D_k(N)
\le \rho_k N^{1/k}+O_k\left(N^{1/k-\delta_k}\right),
\qquad \delta_k=\frac1{4(k^2-1)}.
```

The link between diameters and simplex coverings is classical. See [Marklof and Strömbergsson, Sections 2.3–2.4](https://arxiv.org/pdf/1103.3152v2#page=9). The qualitative distribution result for a fixed growing cyclic modulus is also available from [Shapira and Zuck, Theorem 1.2](https://arxiv.org/pdf/1607.05022#page=1). We give the quantitative consequence needed here directly from the Hecke operator estimate below.

## The integer rounding term

A generating list of $`k`$ residues defines a surjection $`\mathbb Z^k\to\mathbb Z/N\mathbb Z`$. Its kernel $`L`$ has index $`N`$. If the directed diameter with this list is $`D`$, then

```math
\mu(L)=D+k.
```

Indeed, each integer vector can be reduced modulo $`L`$ to a nonnegative integer vector of coordinate sum at most $`D`$. Round a real vector down in every coordinate and restore its fractional parts after reduction. This proves the upper bound. Conversely take an integer representative of a farthest class and increase every coordinate by $`1-\varepsilon`$, where $`0\lt\varepsilon\lt1`$. If subtraction of a lattice vector leaves nonnegative coordinates, the same subtraction from the original representative already left nonnegative coordinates by integrality. The new sum is thus at least $`D+k(1-\varepsilon)`$. Let $`\varepsilon`$ decrease to zero.

Every index-$`N`$ lattice with cyclic quotient is such a kernel. If its list contains repeated or zero residues, discard those and augment to $`k`$ distinct nonzero entries, possible since $`N>k`$. This can only decrease the diameter. Consequently

```math
D_k(N)+k=N^{1/k}\min_L \mu(N^{-1/k}L),
```

where the minimum is over these cyclic kernels. This immediately gives the stated lower bound.

## Covering radii near an optimum

A small change of linear coordinates changes the covering radius by a small relative amount. More precisely, for $`g`$ close to the identity $`I`$, using row vectors,

```math
\mu(Lg)\le (1+C_k\|g-I\|)\mu(L).
```

To see this, center the simplex at an interior point. Translating a covering body does not affect coverage of all space. The centered body contains a ball of radius $`a>0`$ and is contained in one of radius $`b`$. Its image under $`g`$ is contained in its sum with a ball of radius $`b\|g-I\|`$, hence in its dilation by $`1+(b/a)\|g-I\|`$ by convexity. Using also the inverse change gives continuity.

For completeness the infimum defining $`\rho_k`$ is attained. Lattices in a minimizing sequence have uniformly bounded Euclidean covering radii, say strictly below $`R`$, since $`\Delta`$ is contained in the Euclidean unit ball. In each lattice one can choose $`k`$ independent vectors of lengths at most $`3R`$. At each step take a vector of length $`2R`$ normal to the span already chosen, then a lattice point within $`R`$ of it. The chosen vectors form a matrix of bounded entries with absolute determinant a positive integer equal to the index of their span over the integers. Pass to a subsequence with a common index $`j`$ and convergent matrices. In the chosen coordinates the original lattices are between $`\mathbb Z^k`$ and $`j^{-1}\mathbb Z^k`$, so take a further subsequence where that intermediate lattice is fixed. The limit matrix is invertible and yields a unimodular limiting lattice. Continuity proves attainment.

## Effective approximation by cyclic kernels

Use the space of row lattices

```math
X=\mathrm{SL}_k(\mathbb Z)\backslash\mathrm{SL}_k(\mathbb R)
```

with invariant probability $`\nu`$. The quantitative input is [El-Baz, Lee and Strömbergsson, v2, (4.1), (4.5) and (4.9), pp. 10–11](https://arxiv.org/pdf/2212.07408v2#page=10). In their notation use $`d=k`$, $`n=1`$ and $`q=N`$. Take

```math
D_N=N^{-1/k}\mathop{\mathrm{diag}}(1,\ldots,1,N).
```

Their operator $`T_{D_N}f(g)`$ averages $`f`$ at the row lattices of $`D_N\gamma g`$ over the indicated coset representatives $`\gamma\in\mathrm{SL}_k(\mathbb Z)`$. In particular every lattice sampled before multiplication by $`g`$ is a normalized cyclic kernel of index $`N`$. Write $`\nu(f)=\int_X f\,d\nu`$. Equation (4.9) gives for every $`f\in L^2(X)`$

```math
\|T_{D_N}f-\nu(f)\|_2\ll_k N^{-1/3}\|f\|_2.
```

Indeed the exponent before allowing an arbitrarily small loss is $`-1/2`$ for $`k\ge3`$ and $`-1/2+\theta`$ for $`k=2`$, with $`\theta\le7/64`$ as recorded on [page 4](https://arxiv.org/pdf/2212.07408v2#page=4).

Let $`L_0`$ be a minimizing lattice and put $`\eta=N^{-\delta_k}`$. Take the indicator $`f`$ of

```math
B=\{L_0v:\|v-I\|\lt\eta,\ v\in\mathrm{SL}_k(\mathbb R)\}.
```

Use also $`E`$, defined in the same way around the integer lattice. Both measures are comparable to $`\eta^{k^2-1}`$ for small $`\eta`$, since the group has dimension $`k^2-1`$, stabilizers are discrete and Haar measure has positive smooth density in local coordinates. Were $`T_{D_N}f`$ zero almost everywhere on $`E`$, its distance from the mean in the displayed bound would give

```math
\nu(E)^{1/2}\nu(B)\ll_k N^{-1/3}\nu(B)^{1/2}.
```

This would imply $`N^{-1/4}=\eta^{k^2-1}\ll_k N^{-1/3}`$, impossible for large $`N`$. Thus some $`g`$ close to the identity with $`\|g-I\|\lt\eta`$ and some normalized cyclic kernel $`L'`$ have $`L'g=L_0v`$ with $`\|v-I\|\lt\eta`$. Since $`vg^{-1}=I+O_k(\eta)`$, the covering-radius bound gives

```math
\mu(L')\le\rho_k+O_k(\eta).
```

Substitution in the integer rounding identity proves the estimate for every sufficiently large modulus. Enlargement of the constant handles the remaining moduli.
