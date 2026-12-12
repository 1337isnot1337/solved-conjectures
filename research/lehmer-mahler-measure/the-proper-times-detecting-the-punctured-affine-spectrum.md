# The proper times detecting the punctured affine spectrum

Deleting zero from the affine difference walk changes a matrix of growing size by rank at most two. A relative heat trace between Hermitian matrices recovers the resulting eigenvalue count in a smooth window. On a hypothetical sequence with Mahler measures tending to one, a positive count near one comes from a growing number of intervals in the logarithm of proper time. Each interval of fixed logarithmic length contributes a vanishing amount.

Let $`D`$ act on $`\mathbb F_p`$ by the walk $`z\mapsto xz+B-B'`$, with independent fair bits, and let $`K`$ delete its row and column at zero. Put $`A=0\oplus K`$ in coordinates with zero first, $`Q=\ln p`$, and

```math
 S_C(z)=(zI-C)^*(zI-C),\qquad
 T(t,z)=\mathrm{Tr}\,e^{-tS_D(z)}-\mathrm{Tr}\,e^{-tS_A(z)} .
```

Take primes and sources as in the common-prime scaled spectral theorem, with signed prefix width at most $`\lceil\sqrt{2Q}\rceil`$, log Mahler measure $`H\to0`$, and $`p\to\infty`$ outside its exceptional sets. Take a real smooth compactly supported $`f`$ on the complex plane supported away from zero. There is a constant $`b_f>0`$ depending only on the support such that, for any $`1\le U_p=p^{o(1)}`$,

```math
 \frac{1}{4\pi Q}\int_{\mathbb C}\Delta f(u)
     \int_{U_p}^{p^{b_f}}T(t,1-Hu)\,\frac{dt}{t}\,d^2u
 \longrightarrow C_f=\frac1{2\pi}\int_{\mathbb R} f(1+iy)\,dy .
```

For a positive count in the specified sector, choose a nonnegative bump supported in $`\mathrm{Re}\,u<-\mathrm{Im}\,u<2\mathrm{Re}\,u`$ and positive at $`1-3i/2`$. Then $`C_f>0`$. At such a test point $`u=(1-\lambda)/H`$ the corresponding eigenvalue lies in the upper half-plane. Both the statistic on the left and its cutoff avoid spectral projectors. Replacing $`H`$ in the statistic by the observed gap $`1-\rho_2(K)`$ gives the same limit since their ratio tends to one. Existence of the small-$`H`$ sequence is the unresolved arithmetic condition. [Scaled spectrum and cofactor potential](the-scaled-punctured-spectrum-in-the-small-measure-limit.md)

## Relative logarithmic determinant

For each fixed $`p,H>0`$, normalize the difference of the sums of $`f((1-\lambda)/H)`$ over the spectra of $`A`$ and $`D`$ by $`Q`$. It equals the displayed integral with the full range $`0<t<\infty`$. Indeed the distributional Laplacian of $`\ln|z-\lambda|`$ is $`2\pi\delta_\lambda`$. Integration by parts in $`u`$ gives the relative log determinant with factor $`1/(2\pi Q)`$. Away from the finitely many eigenvalues, twice this log determinant is

```math
 \ln\frac{\det S_A(z)}{\det S_D(z)}
       =\int_0^\infty T(t,z)\,\frac{dt}{t}.
```

This follows term by term from the scalar Frullani integral. An Abel factor $`e^{-\epsilon t}`$ gives the same formula with $`S_A+\epsilon I`$ and $`S_D+\epsilon I`$; the regulator can be decreased to zero after the spatial integral at each fixed $`p`$. All singular logarithms are locally integrable. More explicitly, on any fixed compact set the smallest singular value of $`zI-C`$ is at least $`|\det(zI-C)|/\max(1,\|zI-C\|)^{p-1}`$. This bounds the large-time integral of each heat trace by an integrable function for fixed $`p`$. The difference cancels the small-time divergence. [Heat kernels and proper-time regularization](https://arxiv.org/abs/hep-th/0306138)

Since $`A=PDP`$ for the projection off zero, $`\mathrm{rank}(D-A)\le2`$. The difference of the two $`S`$ matrices has rank at most four. Their spectra are in $`[0,M]`$ for an absolute $`M`$ on these bounded windows, since the doubly stochastic $`D`$ and its compression are contractions in the Euclidean norm. Interlacing and integration by parts of their eigenvalue counting functions give

```math
                   |T(t,z)|\le4(1-e^{-Mt}).
```

The normalized small-time integral through $`U_p`$ has magnitude $`O_f((1+\ln U_p)/Q)=o(1)`$. In particular extracting a macroscopic relative count with a regularization that samples only subpolynomial times is impossible in this normalization.

For any $`V>0`$, the Abel weight $`e^{-t/V}`$ differs from a sharp cutoff at $`V`$ by a bounded error in the unnormalized integral:
```math
 \int_0^\infty\left|e^{-t/V}-\mathbf1_{t\le V}\right|\frac{dt}{t}
   =\int_0^1(1-e^{-v})\frac{dv}{v}+\int_1^\infty e^{-v}\frac{dv}{v}<\infty .
```
Thus with $`V=p^{b_f}`$ the Abel-regularized determinant has the same limit $`C_f`$ by the upper cutoff below. Every fixed Abel cutoff, and even $`1\le V=p^{o(1)}`$, gives zero in the prime limit. For $`C_f>0`$, removing the regulator before taking the prime limit and removing it afterwards give different answers.

## The polynomial upper cutoff

On the stated common prime set there is a block length $`m`$ with $`Hm/Q\to1`$, and the norm of $`D^m`$ on mean-zero functions is at most $`e^{-sm}`$ with $`s/H\to\infty`$. For $`z=1-Hu`$ on the support of $`f`$ or its derivatives, $`|\ln|z||=O_f(H)`$ and $`|z-1|\gg_f H`$. The resolvent series on the mean-zero space, grouped into blocks of length $`m`$, gives $`\|(zI-D)^{-1}\|\le p^c`$ for a fixed $`c`$ depending only on the support. Indeed one block costs at most $`m e^{O_f(Hm+H)}`$, subsequent blocks decay geometrically, and the stationary component costs $`1/|z-1|`$. Here $`1/H\ll(\ln Q)^3`$ by the degree bound and Dobrowolski's theorem. It follows also that the $`D`$ spectrum misses this compact window. [Fourier blocks at the saturation time](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#fourier-contraction-just-after-the-native-saturation-time)

Write $`R=(zI-D)^{-1}`$, $`E=\mathbb F_p\setminus\{0\}`$, and let $`J`$ be the return cofactor defined by $`\det(I-vK)=J(v)\det(I-vD)/(1-v)`$. Then $`R_{00}=J(1/z)/(z-1)`$. The inverse of $`zI-K`$ away from its spectrum is $`R_{EE}-R_{E0}R_{0E}/R_{00}`$ by block elimination. Thus the smallest singular value of $`zI-A`$ is at least $`p^{-2c-o(1)}\min(1,|J(1/z)|)`$, uniformly off its finite zero set. All but at most four singular values are at least $`p^{-c}`$ by the preceding rank comparison.

Let $`E_1(v)=\int_v^\infty e^{-a}\,da/a`$. A singular value $`s_i>0`$ contributes $`E_1(p^{b_f}s_i^2)`$ to the heat integral above $`p^{b_f}`$. Choose $`b_f>4c+2`$. The total from ordinary singular values is at most $`2p E_1(p^{b_f-2c})`$. Each of the at most four exceptions costs at most $`O(1+\ln^-|J(1/z)|)`$, where $`\ln^-y=\max(0,-\ln y)`$. The scaled cofactor theorem gives $`Q^{-1}\ln|J(e^{Hw})|\to(\mathrm{Re}\,w-1)_+`$ in local $`L^1`$. The analytic change $`w=-\ln(1-Hu)/H`$ tends uniformly to the identity on compact sets and has Jacobian bounded above and below there. The limiting potential is nonnegative, so the integral of $`Q^{-1}\ln^-|J(1/z)|`$ on the compact set tends to zero. This proves the upper cutoff even with $`|\Delta f|`$ in the absolute error estimate. The same estimates apply with $`H`$ in $`z=1-Hu`$ replaced by a quantity asymptotic to $`H`$. The weak spectral limit gives the asserted value of $`C_f`$. [Cofactor potential, equation (6)](the-scaled-punctured-spectrum-in-the-small-measure-limit.md#the-limiting-potential-and-individual-outliers)

## Accumulation over logarithmic intervals

For $`C_f>0`$, take $`U_p=1`$ and divide $`[1,p^{b_f}]`$ into successive factors of two, truncating the last interval. The absolute contribution of one interval to the normalized spatial integral is at most $`\|\Delta f\|_1\ln2/(\pi Q)`$. Their sum tends to $`C_f`$. Consequently at least $`c_f Q`$ intervals contribute at least $`c_f/Q`$ each, for some $`c_f>0`$ and all sufficiently large members of the sequence. To see this, there are at most $`1+b_f Q/\ln2`$ intervals. Those with contributions below a sufficiently small positive multiple of $`1/Q`$ can contribute in total at most $`C_f/2`$, and the uniform upper bound applies to the rest. Individual intervals can have either sign. For positive weights on the eigenvalues themselves the subtracted resolvent gives an alternative whose limit is explicit for the full angular sector. [Positive annular sum](what-the-annular-resolvent-sum-detects-in-one-fixed-sector.md)
