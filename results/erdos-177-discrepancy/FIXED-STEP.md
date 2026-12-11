# A fixed progression step for each automatic sign sequence

This is a separate obstruction to constructing an [Erdős 177](https://www.erdosproblems.com/177) coloring by a finite automaton. It makes no growth assumption about the proposed envelope. The [orthogonality theorem](ORTHOGONALITY.md) imposes the square-root envelope but treats even partial correlation.

**Theorem.** For every automatic sign sequence $`f`$ there are fixed integers $`d\ge1`$ and $`a\ge0`$ such that

```math
\limsup_{m\to\infty}\frac1{\sqrt m}
\left|\sum_{j=0}^{m-1}f(a+jd)\right|>0 .
```

Index from zero. Here automatic means that for some base $`b\ge2`$ the set of sequences $`n\mapsto f(b^u n+r)`$ with $`0\le r<b^u`$ is finite. Neither the step nor the initial position can vary in the limsup.

## Digit matrices

Make a column $`v(n)`$ of the distinct sequences in this finite kernel evaluated at $`n`$. Write $`v(bn+j)=A_jv(n)`$ for $`0\le j<b`$. Each matrix selects coordinates. Restrict to the complex span $`V`$ of the columns, with its inherited Euclidean norm. All digit products map the finite spanning set of columns into itself. Thus they form a finite set, and none is zero since all columns are sign vectors.

There is a nonzero positive semidefinite form $`G`$ on $`V`$ satisfying

```math
G=\frac1b\sum_j A_j^*G A_j.
```

Indeed, iterate the displayed transformation from the identity and take a subsequential limit of its Cesàro averages. Each iterate averages $`A^*A`$ over digit products of the corresponding length, so the traces stay bounded above and bounded away from zero. The kernel of $`G`$ is invariant under every digit matrix. On the quotient by this kernel use the inner product given by $`G`$ and denote the induced matrices by $`D_j`$. In orthonormal coordinates, with $`r`$ the quotient dimension, we have $`\sum D_j^*D_j=bI_r`$.

Set $`e(t)=\exp(2\pi i t)`$ and

```math
M(t)=b^{-1/2}\sum_{j=0}^{b-1}D_j e(jt),\qquad
P_n(t)=M(t)M(bt)\cdots M(b^{n-1}t).
```

For every $`s`$ modulo one and every unit vector $`w`$,

```math
\frac1b\sum_{bt=s}\|M(t)w\|^2=1. \tag{1}
```

Orthogonality of the digit characters gives (1). Iterating over inverse branches gives the analogous identity for $`P_n`$ with $`b^nt=s`$.

## A periodic product reaches the square-root scale

We claim that for some $`n\ge1`$ and $`(b^n-1)t\in\mathbb Z`$ the spectral radius of $`P_n(t)`$ is at least one.

Suppose otherwise. Since the spectral radius of $`M(0)`$ is below one, an equivalent norm exists with $`\|M(0)\|_*<1`$, for example by rescaling the Jordan blocks. By continuity $`\|M(t)\|_*\le\theta<1`$ on some neighborhood of zero. In $`P_m(s/b^m)`$ all but a fixed number of factors have arguments in that neighborhood, uniformly in $`s`$. The other factors have bounded norm on the circle. Thus for one fixed $`m`$ the Euclidean operator norm of this entire product is at most $`1/2`$ for every $`s`$.

For any unit $`w`$ the random variable $`Z=\|P_m(t)w\|`$ on the $`b^m`$ inverse branches has second moment one and has probability at least $`b^{-m}`$ of being at most $`1/2`$. Hence

```math
\mathbb EZ=1-\tfrac12\mathbb E(Z-1)^2\le 1-b^{-m}/8.
```

Iterate, applying this inequality conditionally to the vector already produced by the rightmost factors. For the leftover steps use Cauchy–Schwarz and (1). Integrating over $`s`$ and summing over unit coordinate vectors gives

```math
\int_0^1|\mathop{\mathrm{tr}}P_n(t)|\,dt
\le r(1-b^{-m}/8)^{\lfloor n/m\rfloor}. \tag{2}
```

Next write $`L=b^n-1`$. The trace is a polynomial in $`e(t)`$ of degree at most $`L`$. At the $`L`$ grid points $`t=j/L`$ it is bounded by $`r`$ by the supposition. The coefficient of degree $`L`$ is $`b^{-n/2}\mathop{\mathrm{tr}} D_{b-1}^n`$, bounded uniformly since the original products form a finite set. Subtract this coefficient times $`e(Lt)-1`$ to reduce the degree without changing the grid data. Interpolation now gives

```math
\sup_t|\mathop{\mathrm{tr}} P_n(t)|=O(1+\log(L+1)).
```

Indeed the interpolation weights are $`L^{-1}\sum_{k=0}^{L-1}e(k(t-j/L))`$, of modulus at most $`\min(1,1/(2L\|t-j/L\|))`$ with value one at coincidence. Their absolute sum is bounded by a harmonic sum. Together with (2) this forces the squared integral norm of the trace to tend to zero.

But for the linear map $`\mathcal A(X)=b^{-1}\sum_jD_j^*XD_j`$ on complex matrices, Parseval gives

```math
\int_0^1 |\mathop{\mathrm{tr}}P_n(t)|^2\,dt
=b^{-n}\sum_{j_1,\ldots,j_n}
  |\mathop{\mathrm{tr}}(D_{j_1}\cdots D_{j_n})|^2
=\mathop{\mathrm{Tr}}(\mathcal A^n).
```

The last identity follows on matrix units since the trace of $`X\mapsto D^*XD`$ is $`|\mathop{\mathrm{tr}}D|^2`$. The powers of $`\mathcal A`$ are bounded by finiteness of the digit products, and $`\mathcal A(I_r)=I_r`$. The Cesàro mean of these traces therefore tends to the multiplicity of the eigenvalue one, at least one. This contradiction proves the claim.

## From a rational frequency to one fixed progression

Fix $`n,t`$ from the claim and put $`K=b^n`$, $`q=K-1`$. At lengths $`K^l`$ the normalized product is $`P_n(t)^l`$. Its norm is at least one. The images of finitely many columns $`v(u)`$ span the quotient, so for some fixed $`u`$ the image of $`P_n(t)^l`$ applied to the projected column has norm bounded below along an unbounded sequence of $`l`$. This follows by expanding unit vectors in a fixed column basis of the quotient.

Before passing to the quotient the corresponding vector is

```math
K^{-l/2}\sum_{j=0}^{K^l-1} e(jt)v(K^lu+j).
```

Here the least significant digit acts on the left. The quotient map has bounded norm, so some fixed coordinate has an unnormalized sum of modulus at least $`c K^{l/2}`$ along a subsequence, with $`c>0`$. Write the coordinate as $`f(b^a m+r)`$. Split the sum by $`j`$ modulo $`q`$. Since $`qt`$ is integral, the phase is constant on each part. One fixed part has an absolute sum at least $`c K^{l/2}/q`$ along a further subsequence.

These terms form a segment in a fixed residue class modulo $`d=b^a q`$, because $`K^l u\equiv u\pmod q`$. The segment is the difference of two prefixes of that residue class, each with $`O(K^l)`$ terms. At least one prefix has absolute sum at least half the segment bound. Its length grows without bound, proving the theorem.

## Sharpness

The exponent cannot be increased for automatic signs. Take the classical Rudin–Shapiro signs given by $`r(0)=1`$, $`r(2n)=r(n)`$ and $`r(2n+1)=(-1)^n r(n)`$. For the column $`(r(n),(-1)^n r(n))^{\mathsf T}`$ the normalized digit sum is

```math
M(t)=2^{-1/2}\begin{pmatrix}1&e(t)\\1&-e(t)\end{pmatrix}.
```

It is unitary for every $`t`$. Thus each aligned block of length $`2^k`$ has exponential sum of modulus at most $`\sqrt{2\cdot 2^k}`$. Binary decomposition of a prefix uses at most one such block per size and gives $`O(\sqrt N)`$ uniformly over frequencies at prefix length $`N`$. The roots-of-unity filter then gives $`O_{a,d}(\sqrt m)`$ for every fixed progression in the theorem. At frequency zero $`M(0)^2=I`$, so the prefix of length $`4^l`$ itself has sum $`2^l`$.
