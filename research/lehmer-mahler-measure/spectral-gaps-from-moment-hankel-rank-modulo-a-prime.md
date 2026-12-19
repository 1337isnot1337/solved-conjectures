# Spectral gaps from moment Hankel rank modulo a prime

Let $`\mu`$ be a compactly supported positive probability on the real line whose power moments $`m_j=\int t^j\,d\mu`$ are all integers. Write $`R=\max_{t\in\mathop{\mathrm{supp}}\mu}|t|`$. Fix a prime $`p`$. Let $`K`$ be the rank over $`\mathbb F_p`$ of the infinite Hankel matrix $`(m_{i+j})_{i,j\ge0}`$, defined as the supremum of the ranks of its finite submatrices. Assume $`K`$ is finite. Define

```math
 (L_p,\eta_p)=
 \begin{cases}
 (138,1/2048)&p=2,
 \\ (2,1/5)&p=3,
 \\ (1,1/5)&p\ge5.
 \end{cases}
```

If $`R>2`$, then

```math
 \mathop{\mathrm{arcosh}}(R/2)>
 \frac{\mathop{\mathrm{arcosh}}(1+\eta_p/2)}{L_p(p+1)^K}.
```

Thus, along any sequence with $`R\downarrow2`$ from above, the rank diverges at every fixed prime. More precisely, finite ranks satisfy

```math
 K>\frac{\log(1/(R-2))}{2\log(p+1)}
   +\frac{\log(\mathop{\mathrm{arcosh}}(1+\eta_p/2)/L_p)}{\log(p+1)} .
```

Here $`\mathop{\mathrm{arcosh}}(R/2)\le\sqrt{R-2}`$ follows from the power series of the hyperbolic cosine. The measure may have infinite support or spectral points on both sides of the critical interval.

## A Chebyshev polynomial annihilating the recurrence

Let $`C_j(z+z^{-1})=z^j+z^{-j}`$. These are integral polynomials with $`C_1(t)=t`$, $`C_2(t)=t^2-2`$ and $`C_{ab}=C_a\circ C_b`$. Reducing moments modulo $`p`$ gives a functional $`\ell`$ on $`\mathbb F_p[t]`$. The ideal

```math
 I=\{P:\ell(PQ)=0\text{ for all }Q\in\mathbb F_p[t]\}
```

has quotient dimension $`K`$. Indeed the map taking a polynomial to its sequence of pairings against $`1,t,t^2,\ldots`$ has image the column span of the Hankel matrix and kernel $`I`$. Thus $`I`$ has a monic generator of degree $`K\ge1`$.

There exists $`1\le N\le(p+1)^K`$ such that $`C_N(t)-2\in I`$. To see this, take an irreducible factor of the generator of degree $`k`$ and multiplicity $`h`$, and write one root as $`s=z+z^{-1}`$. The $`p^k`$-power Frobenius fixes $`s`$, hence fixes or exchanges the roots of $`X^2-sX+1`$. The order $`o`$ of $`z`$ therefore divides $`p^k-1`$ or $`p^k+1`$. The irreducible factor divides $`C_o(t)-2`$. In characteristic $`p`$ one has $`C_{op^a}-2=(C_o-2)^{p^a}`$. Taking $`a=\lceil\log_p h\rceil`$ gives the required multiplicity with

```math
 N_i=o p^a\le(p^k+1)p^{h-1}\le(p+1)^{kh}.
```

Take $`N`$ to be the least common multiple of these $`N_i`$. For $`N_i\mid N`$, the composition identity and $`C_{N/N_i}(2)=2`$ give $`C_{N_i}-2\mid C_N-2`$. The product of the displayed upper bounds is $`(p+1)^K`$. For a known recurrence one can retain this computed $`N`$ in place of $`(p+1)^K`$ in the theorem.

## Integral moments after taking a power

Push $`\mu`$ forward by $`C_N`$ to obtain $`\rho`$. For all $`P\in\mathbb Z[t]`$,

```math
             \int P(t)\,d\rho(t)\equiv P(2)\pmod p .
```

This follows from $`P(C_N)-P(2)\in I`$ after reduction. In particular every $`\int C_j\,d\rho`$ is congruent to two. Every exterior point $`|t|>2`$ stays exterior under every $`C_j`$ for $`j\ge1`$. At such a point $`|C_j(t)|=2\cosh(j\mathop{\mathrm{arcosh}}(|t|/2))`$, and $`|C_j|\le2`$ on the critical interval.

Suppose $`R>2`$ and $`N L_p\mathop{\mathrm{arcosh}}(R/2)\le\mathop{\mathrm{arcosh}}(1+\eta_p/2)`$. On the support of $`\rho`$ one then has $`|C_j|\le2+\eta_p`$ for $`1\le j\le L_p`$. None of the integers $`\int C_j\,d\rho`$ can equal $`2\epsilon`$ with $`\epsilon=\pm1`$. Otherwise the nonnegative integer

```math
 \int (C_j-2\epsilon)^2\,d\rho
   =\int C_j^2\,d\rho-4
   \le(2+\eta_p)^2-4<1
```

would vanish, incompatible with an exterior support point. For $`p\ge5`$ this already exhausts the allowed first moment. For $`p=3`$ the first two Chebyshev moments must both equal $`-1`$. This gives $`\int(t+1)^2\,d\rho=0`$, again incompatible with exterior support.

## The prime two

All of the first 138 Chebyshev moments of $`\rho`$ must now be zero. Because $`C_j`$ is monic of degree $`j\ge1`$, the ordinary moments of $`\rho`$ agree through degree 138 with those of $`z+z^{-1}`$ for $`z`$ Haar-uniform on the unit circle. Also every positive-degree power moment of $`\rho`$ is even by the congruence for $`P(t)=t^j`$. Thus $`d\tau=t^2\,d\rho/2`$ is positive, has all moments integral, and has mass one by the second-moment agreement. The weight is strictly positive on both exteriors.

Push $`\tau`$ forward by $`C_2`$. The resulting probability has integral moments and retains an exterior support point. Its support has radius at most $`2+1/2048`$. Its moments through degree 68 agree with the trace of circle density $`1+\cos\theta`$ against Haar probability. Indeed the weight at $`t=2\cos\theta`$ is $`1+\cos(2\theta)`$, the polynomial $`C_2`$ doubles the angle, and $`2+2\cdot68=138`$. The finite Jacobi rigidity theorem for these 68 moments forces the whole support into $`[-2,2]`$. This contradiction proves the gap. [Integral moment rigidity at the critical interval](positive-integral-moments-at-the-critical-trace-interval.md#finite-moment-restrictions-near-the-interval).

## A test on a scalar-restricted symmetric matrix

For a symmetric integer matrix $`A`$ and a standard basis vector $`v`$, the spectral probability at $`v`$ has moments $`v^T A^j v`$. Over $`\mathbb F_2`$, write $`s`$ for the all-ones vector and $`d`$ for the vector of diagonal entries. Direct expansion gives

```math
 v^T A^{2j}v=v^TA^j s,\qquad
 v^T A^{2j+1}v=v^TA^j d \pmod2 .
```

For the first identity, sum the squares of the entries of $`A^jv`$. For the second, take its quadratic form under $`A`$ and cancel each pair of off-diagonal terms. If the invariant span of $`s,d`$ has dimension $`h`$, its characteristic polynomial $`Q`$ annihilates both vectors. Then $`Q(S^2)`$ annihilates the entire moment sequence modulo two, where $`S`$ shifts a sequence forward by one. Its Hankel rank is at most $`2h`$. This yields the stated gap for the largest absolute spectral value visible at $`v`$, even when other eigenvalues of $`A`$ have larger absolute value. Applying this test to a specific trace requires an integral positive moment measure containing that trace and control of its full support. For whole integer symmetric matrices, McKee and Smyth also give an unconditional classification at small spectral radius. [McKee and Smyth](https://arxiv.org/abs/0907.0371).
