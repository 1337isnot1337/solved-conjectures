# How small phases accumulate along positive plastic expansions

Let $`q`$ be the positive root of $`Q(T)=1-T^2-T^3`$. Take the uniform measure on the $`Z_n`$ ordinary binary polynomials $`F`$ of degree below $`n`$ with $`F(q)=1`$. Put $`D=(F-1)/Q`$, an integer polynomial of degree at most $`n-4`$ (allowing $`D=0`$). For real coordinates $`a_j`$ in $`[-1/2,1/2]`$ set
```math
 \Phi_n(a)=\mathbb E\exp\!\left(2\pi i\sum_{j=0}^{n-4}a_jD_j\right),
 \quad E=\sum_{j=1}^{n-4}a_j^2,\quad h=\max_{j\ge1}|a_j|,\quad H=E+a_0^2/Z_n.
```
There are absolute $`c,C,\epsilon>0`$ such that, for all sufficiently large $`n`$ and $`h\le\epsilon`$,
```math
           e^{-CH}\le |\Phi_n(a)|\le e^{-cH} .                         \tag{1}
```
The total $`E`$ can grow with $`n`$. Moreover at $`a_0=0`$ one has the uniform expansion
```math
 -\ln|\Phi_n(a)|=2\pi^2\mathop{\mathrm{Var}}\!\left(\sum_{j\ge1}a_jD_j\right)
                       + O(h^2 E).                                       \tag{2}
```
The variance lies between $`cE`$ and $`CE`$. In particular, if each bulk phase tends uniformly to zero and $`E`$ tends to infinity, the quadratic term gives the negative log magnitude with relative error tending to zero. This last assertion allows arbitrary $`a_0`$. On the prime circle take $`a_j`$ to be the signed distance to the nearest integer of $`\xi Q(y)y^j/p`$. Polynomial evaluation shows that $`|\Phi_n(a)|`$ is then exactly the magnitude of the Fourier coefficient of $`F(y)`$. [Prime-circle Laplacian and covariance bounds](the-prime-circle-laplacian-for-uniform-positive-plastic-expansions-of-one.md)

## Complex digit weights in a fixed neighborhood of zero

Write $`M_0,M_1`$ for the two digit matrices of the thirteen-state automaton, $`A`$ for the initial state, and $`O`$ for the accepting state. For independent complex variables $`z_0,\ldots,z_{n-1}`$ form the partition function
```math
       Z(z)=e_A^\top\prod_{i=0}^{n-1}(M_0+e^{z_i}M_1)e_O .
```
At zero the leading eigenvalue $`\rho>1`$ of $`M=M_0+M_1`$ is simple and strictly dominant. The initial and terminal vectors have nonzero leading overlaps. For $`M/\rho`$ write the limiting projection $`vw^\top`$ with $`w^\top v=1`$, choosing nonnegative vectors. Thus $`e_A^\top v>0`$, $`w^\top e_O>0`$, and $`Z_n\asymp\rho^n`$. [Transition table and eigenvalue](how-many-prime-readings-of-positive-representations-of-one-detect-lehmer.md#the-fixed-graph-of-positive-binary-representations)

We prove that $`Z(z)`$ is zero-free on a polydisk $`\max_i|z_i|<r`$ of fixed radius for all sufficiently large $`n`$. Its logarithm there has exponentially local derivatives. In particular, for $`s=2,4`$,
```math
 \left|\partial_{i_1}\cdots\partial_{i_s}\log Z(z)\right|
       \le C_s\eta^{\max_u i_u-\min_u i_u}\quad (\max_i|z_i|\lt r/2)       \tag{3}
```
with $`0<\eta<1`$ and repeated indices allowed.

Choose a fixed block length $`b`$ large enough that right multiplication by $`(M/\rho)^b`$ has norm at most $`1/4`$ on the space of complex rows $`u`$ with $`uv=0`$. This follows from convergence to $`vw^\top`$ in matrix norm. Start at $`x=e_A^\top/(e_A^\top v)`$ on the affine hyperplane $`xv=1`$. For each full block let $`B`$ be its matrix product divided by $`\rho^b`$. Iterate
```math
                    x\longmapsto f_B(x)=xB/(xBv) .
```
At zero fields the denominator is one and $`f_B`$ contracts differences on this hyperplane by the preceding bound. The ball about $`w^\top`$ of any fixed sufficiently large radius contains the initial row in its interior and maps strictly into itself at zero fields. On this ball, $`B=(M/\rho)^b+O_b(r)`$ and $`xBv=1+O_b(r)`$ whenever all fields have modulus at most $`r`$. The derivative of the normalized map on $`uv=0`$ is $`uB/(xBv)-(xB)(uBv)/(xBv)^2`$. It has norm at most $`1/2`$ there after decreasing $`r`$. The ball remains invariant, and the iterated perturbed rows lie within $`O_b(r)`$ of their zero-field counterparts by summing a geometric series.

The product splits into the fixed leading scalar, $`\rho^n`$, the scalars $`xBv`$ from the full blocks, and the terminal scalar $`xB_*e_O`$. Here $`B_*`$ is the normalized product of the final fewer than $`b`$ matrices. At zero fields the terminal scalar is bounded away from zero for large $`n`$ by convergence to the Perron projection. Its perturbation is $`O_b(r)`$. The block and terminal scalars therefore admit bounded analytic logarithms on the polydisk (the terminal one stays close to its positive zero-field value). Their sum, with the fixed logarithm, is an analytic logarithm of $`Z(z)`$.

Number the blocks in order and regard the terminal factor as one last block. Setting the fields of block $`u`$ to zero changes the logarithm of factor $`v\ge u`$ by $`O(2^{-\max(0,v-u-1)})`$. Indeed, by the end of block $`u`$ the two rows lie in the same bounded ball, and each subsequent common full block contracts their distance by at least a factor of two. The logarithms of all subsequent factors have uniformly bounded derivatives with respect to their input rows in the region used above. The terminal logarithm has this bound along the segment between the two perturbed rows, which stays close to the unperturbed terminal row.

Given indices with earliest block $`u`$ and latest block $`w`$, no factor before $`w`$ contains all the indices. For any $`v\ge w`$ subtract from its logarithm the version with the fields of block $`u`$ set to zero. This leaves the requested mixed derivative unchanged. Cauchy's estimate on coordinate disks of radius $`r/4`$ bounds it by $`C_s 2^{-\max(0,v-u-1)}`$, including multiplicities. Summing over $`v\ge w`$ and translating block distance into site distance proves (3).

## Uniform fourth-order remainder in dimension $`n`$

For real digit weights $`b_i`$ with small supremum norm, expand $`\log[Z(itb)/Z(0)]`$ from $`t=0`$ to $`1`$. The first and third derivatives at zero are imaginary by complex conjugation. The second derivative is $`-\mathop{\mathrm{Var}}(\sum b_iF_i)`$. Contracting the fourth derivative bound (3) with four copies of $`b`$ gives a remainder of size $`O(\|b\|_\infty^2\sum_i b_i^2)`$. In fact order the four indices, bound the two internal weights by the supremum and the product of the extreme weights by half the sum of their squares. For fixed extreme indices at distance $`d`$ there are $`O((d+1)^2)`$ internal choices, and $`\sum_d (d+1)^2\eta^d`$ is finite.

The Laurent coefficients $`c_j`$ of $`1/Q`$ on the unit circle decay exponentially since $`Q`$ has no root on that circle. Convolution recovers $`D`$ from the coefficients of $`F-1`$. At $`a_0=0`$ the phase of $`\Phi_n`$ is thus, up to a constant, the digit phase with $`b_i=2\pi\sum_{j\ge1}c_{j-i}a_j`$. Convolution bounds give $`\|b\|_\infty\ll h`$ and $`\sum_i b_i^2\ll E`$. Substitution in the expansion proves (2). The two-sided bulk variance estimate follows from the quadratic-form comparison in the linked Laplacian note. Consequently $`|\Phi_n(0,a_1,\ldots)|\ge e^{-C_1E}`$, with $`C_1`$ independent of width.

## The first coordinate

Every nonconstant accepted word has $`D_0=-1`$, while the word $`F=1`$ has $`D=0`$ and probability $`1/Z_n`$. Writing $`a'=(a_1,\ldots,a_{n-4})`$ gives the exact identity
```math
 \Phi_n(a_0,a')=e^{-2\pi i a_0}\Phi_n(0,a')+(1-e^{-2\pi i a_0})/Z_n.
```
The additive correction has magnitude at most $`2/Z_n`$. Choose $`\epsilon`$ small enough that $`C_1\epsilon^2<\tfrac12\ln\rho`$. Then $`e^{-C_1E}\gg Z_n^{-1/2}`$, uniformly for $`h\le\epsilon`$. For $`H`$ above any fixed positive cutoff this gives $`|\Phi_n(a)|\ge \tfrac12e^{-C_1E}\ge e^{-C_2H}`$ at all sufficiently large widths. For small $`H`$, the variance bound $`1-|\Phi_n(a)|^2\le C_3 H`$ gives the same assertion using a sufficiently small cutoff. The magnitude upper bound in (1) holds for arbitrary phases by the switch argument in the Laplacian note. If $`h\to0`$ and $`E\to\infty`$, the change in log magnitude from the first coordinate is $`O(e^{C_1E}/Z_n)=o(1)`$, proving the assertion following (2).

These estimates determine how infinitesimal phases can produce substantial decay as their number grows. To deduce Lehmer's gap on the prime circle still requires controlling how many frequencies have low total energy at every eligible multiplier on a density-one set of primes.
