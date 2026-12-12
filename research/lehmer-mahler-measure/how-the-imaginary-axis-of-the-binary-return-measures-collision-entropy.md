# How the imaginary axis of the binary return measures collision entropy

At an odd prime let $`a_0,\ldots,a_{n-1}`$ be steps in $`\mathbb F_p`$, and let $`u=e^{-E}`$ be the probability that two independent fair binary sums on those steps agree. More generally the steps may lie in a discrete abelian group $`G`$. Average over its character group with Haar probability and put $`c_j(\chi)=\mathop{\mathrm{Re}}\chi(a_j)`$. The signed return polynomial is

```math
 D(z)=\mathbb E_\chi\prod_{j=0}^{n-1}(1+zc_j(\chi)),\qquad
 D(0)=1,\qquad D(1)=2^n u.
```

For the original geometric list $`a_j=x^j`$, this is the zero-to-zero entry of the $`n`$th power of the affine transition matrix with step weights $`1,z/2,z/2`$ for $`0,1,-1`$. Its zeros below are zeros in the step weight, with multiplicity. [The original resolvent coefficient and its annular zero law](where-the-complex-zeros-of-the-original-binary-return-accumulate.md)

## An exact integral and a pointwise lower bound

Write $`L(t)=\ln[(1+t^2)^{n/2}/|D(it)|]`$ and give the real line the probability measure $`d\sigma(t)=dt/[\pi(1+t^2)]`$. Then

```math
 E=\int_{\mathbb R}L(t)\,d\sigma(t)
   +\sum_{D(\rho)=0,\ \mathop{\mathrm{Re}}\rho>0}
                        \ln\left|\frac{1+\rho}{1-\rho}\right|.          \tag{1}
```

Both terms are nonnegative. If doubling preserves Haar probability on the character group, as it does for $`\mathbb F_p`$ and torsion-free $`G`$, then also

```math
 L(t)\ge\frac E2\frac{t^2}{2+t^2},\qquad
 \frac{\sqrt2-1}{2}\,E\le\int_{\mathbb R}L(t)\,d\sigma(t)\le E.       \tag{2}
```

For any fixed measurable window $`I`$ with $`\sigma(I)>0`$, the integral over $`I`$ alone lies between $`c_I E`$ and $`E`$, where $`c_I=\tfrac12\int_I t^2/(2+t^2)\,d\sigma(t)>0`$. The normalization and the window are independent of the list. For example on $`1\le t\le2`$ the integrand is at least $`E/6`$ everywhere. At a zero the value is $`+\infty`$ and the logarithmic singularity is integrable.

To prove (1), change variables to $`w=(1-z)/(1+z)`$ and form

```math
 F(w)=2^{-n}(1+w)^nD\left(\frac{1-w}{1+w}\right)
     =\mathbb E_\chi\prod_j
       \left(\frac{1+c_j(\chi)}2+w\frac{1-c_j(\chi)}2\right).
```

This polynomial has nonnegative coefficients, $`F(0)=u`$, and $`F(1)=1`$, so $`|F|\le1`$ on the unit disk. Jensen's formula at zero gives $`-\ln F(0)`$ as the sum of the mean of $`-\ln|F|`$ on the circle and $`\sum_{|w|\lt 1}\ln(1/|w|)`$ over its zeros. Passing to the circle is valid also for boundary zeros by factoring the polynomial. The circle maps to $`z=it`$ with measure $`d\sigma`$ and $`|F|=e^{-L(t)}`$. Each interior zero corresponds to exactly one zero in the sum in (1). The point $`w=-1`$ is on the boundary.

For (2), set $`\lambda=t^2/(1+t^2)`$. Cauchy–Schwarz and the double-angle identity give

```math
 \frac{|D(it)|^2}{(1+t^2)^n}
 \le\mathbb E_\chi\prod_j
     \left(1-\frac{\lambda}{2}(1-c_j(2\chi))\right)
 =F(1-\lambda).
```

Here $`2\chi`$ denotes the square of the character. For $`0\le s\le1`$, the Boolean noise inequality gives $`F(s)\le u^{(1-s)/(1+s)}`$. Indeed for each binary endpoint $`y`$ take its fiber indicator $`f_y`$ on the input cube. The correlation of two strings with per-bit correlation $`s`$ gives $`F(s)=\sum_y\|T_{\sqrt s}f_y\|_2^2`$, with $`T`$ the Boolean noise operator. Bonami–Beckner bounds this by $`\sum_y(\mathbb E f_y)^{2/(1+s)}\le u^{(1-s)/(1+s)}`$ by interpolation. Thus the exponent in the squared bound is $`\lambda/(2-\lambda)=t^2/(2+t^2)`$. Integrating uses $`\int t^2/(2+t^2)\,d\sigma=\sqrt2-1`$. [Binary fibers and the noise inequality](how-much-fair-binary-collision-mass-stays-away-from-the-fourier-zeros.md#visits-to-the-antipode-under-the-collision-law)

## One native word length at each degree

Prescribe any positive integer length $`N(d)`$ with $`N(d)/d\to\infty`$, at any rate. For each nontorsion algebraic unit $`\alpha`$ of degree $`d`$, use its native powers $`1,\alpha,\ldots,\alpha^{N(d)-1}`$ in the additive group $`\mathbb Z[\alpha]`$ to compute $`D`$ and $`L`$. For every fixed window $`I`$ as above, Lehmer's conjecture is equivalent to

```math
 \inf_\alpha\frac{1}{N(\deg\alpha)}\int_I L(t)\,d\sigma(t)>0.           \tag{3}
```

The test uses just one polynomial per source and is entirely in characteristic zero. If $`\sup_d N(d)/d`$ is finite, (3) holds unconditionally.

Indeed, with $`H=\ln M(\alpha)`$ and $`D_s=\sum_{j\in\mathbb Z}e^{-j^2/(2s^2)}`$, the finite native collision bound at stride one gives $`E_m(\alpha)/m\ge\ln(D_{1/\sqrt2}/D_{e^{-H}/\sqrt2})`$ at every length $`m`$. A positive lower bound on $`H`$ therefore implies (3) by (2). For fixed $`\alpha`$ the number of native endpoints is at most $`C_\alpha(1+m)^d e^{mH}`$, by counting the lattice $`\mathbb Z[\alpha]`$ in its conjugate embedding box of coordinate radii $`m\max(1,|\alpha_i|^{m-1})`$. The box contains at most its volume times a source-dependent constant after enlargement by one fixed fundamental cell. Hence $`E_m(\alpha)\le mH+O_\alpha(\ln(2m))`$. [Finite native bound (3)](what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression)

Fix this $`\alpha`$ and write $`K=\mathbb Q(\alpha)`$. For all sufficiently large primes $`k`$, a root $`\gamma`$ of $`T^k-\alpha`$ has degree $`kd`$. Otherwise the relative degree $`e=[K(\gamma):K]`$ is less than $`k`$ and $`\mathop{\mathrm{N}}_{K(\gamma)/K}(\gamma)^k=\alpha^e`$. Bézout's identity would make $`\alpha`$ a $`k`$th power in $`K`$. Northcott finiteness excludes this for unbounded $`k`$, since these roots in $`K`$ would have positive absolute logarithmic heights tending to zero. The first $`k`$ powers of $`\gamma`$ now form a $`K`$-basis. Separating powers into residue classes modulo $`k`$ splits each binary collision into independent native collisions for $`\alpha`$, on lists of lengths $`m=\lfloor N(kd)/k\rfloor`$ and $`m+1`$. Since $`m\to\infty`$, the upper bound for $`\alpha`$ gives $`\limsup_{k\to\infty}E_{N(kd)}(\gamma)/N(kd)\le H`$ along those primes. Arbitrarily small $`H`$ contradict (3) by (1). At a bounded multiple of $`d`$, the first $`\min(d,N(d))`$ powers are rationally independent, so the collision cost of the whole word is at least $`\min(d,N(d))\ln2`$ by convolution. This proves the assertion about shorter horizons.

## Global zeros after recording the parity of the number of moves

The even part $`A(z)=[D(z)+D(-z)]/2`$ counts returns on the same graph with an even number of nonzero moves. Its transformed polynomial is $`G(w)=[F(w)+w^nF(1/w)]/2`$. The coefficients are nonnegative and reciprocal. Its leading and constant coefficients coincide and are at least $`u/2`$, while $`G(1)=1`$. It has exactly $`n`$ complex roots. For every arc $`J`$ of angles and every $`0\lt s\lt 1`$, they satisfy

```math
 \left|\frac{\#\{\arg w\in J\}}n-\frac{|J|}{2\pi}\right|
     \le 16\sqrt{\frac{E+\ln2}{n}},\qquad
 \#\{|w|\le s\ \text{or}\ |w|\ge s^{-1}\}
     \le\frac{2(E+\ln2)}{\ln(1/s)}.                                   \tag{4}
```

The first estimate is the Erdős–Turán angular discrepancy theorem with coefficient sum one. Jensen's formula bounds the sum of the inward logarithmic radii by $`E+\ln2`$ and reciprocity gives the same bound for the outward ones. When $`E=o(n)`$ the normalized roots thus tend to uniform circle measure. Under $`z=(1-w)/(1+w)`$ the normalized zeros of $`A(z)`$ tend on the sphere to $`d\sigma(t)`$ on the imaginary axis $`z=it`$. Zeros at $`w=-1`$ account for any degree lost at infinity and have limiting proportion zero. This fixed-scale limit uses the parity observation. Formulas (1)–(3) use the full original return. [Erdős–Turán, Theorem I](https://www.renyi.hu/~p_erdos/1948-02.pdf)
