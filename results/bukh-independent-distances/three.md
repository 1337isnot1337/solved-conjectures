# Three dimensions suffice

The [four-dimensional proof](PROOF.md) uses two independently rotated algebraic planes. Here one rotation suffices, with an extra random choice of a height. This gives a stronger counterexample.

**Theorem.** For each odd $`k\ge1`$ there is an algebraically independent set $`D`$ of $`k`$ positive reals with

```math
 \chi_3(D)\ge 1+\frac{k+1}{5}.
```

In particular Bukh's proposed uniform bound fails in every dimension at least three. The [planar argument](planar.md) uses a stronger external input.

## 1. Orthogonal directions with a variable height

Use the sign family, notation and choice of lengths of [Section 1](PROOF.md#1-two-orthogonal-planes-and-a-family-of-signs), now with $`r_i=2^{48i}`$. Only positivity of the weights and the pairing identity are needed there, so these choices still work. Write $`F_{\rm alg}=\overline{\mathbb Q}\cap\mathbb R`$ and let

```math
 V=E^{\mathcal S}\oplus E^{\mathcal S}\oplus F_{\rm alg}^{\mathcal S},
 \qquad
 T(x,y,z)=\left(
 \sum_s\sqrt{w_s}(x_s+y_s),\ \sum_s\sqrt{w_s}\,z_s
 \right)\in\mathbb C\oplus\mathbb R .
```

Let $`Z_s`$ be the third coordinate injection. For $`s_i=1`$, abbreviate $`s^{(i)}`$ to $`t`$ when indexing coordinates. For every algebraic $`h\in(-1,1)`$, put $`c_h=\sqrt{1-h^2}`$. Take all differences

```math
 L_s(r_i u) + R_t(r_i \mathrm i c_h u)+Z_t(r_i h),\qquad u\in K ,
```

where $`\mathrm i`$ is the imaginary unit. Their images have squared length $`r_i^2(w_s+w_t)=d_i^2`$ because the two horizontal directions are perpendicular and $`c_h^2+h^2=1`$.

Apply the construction of [Section 2](PROOF.md#2-spectral-measure-from-an-arbitrary-colouring) with the group $`K`$ rotating **all horizontal coordinates together**, leaving the vertical coordinates unchanged. This preserves the displayed difference set. A $`q`$-colouring thus gives a measure $`\mu`$ of trivial-character mass at least $`1/q`$ whose Fourier coefficients vanish on these differences.

## 2. The rotation seen by a pair of coordinates

Write $`\eta_s,\theta_t,\zeta_t`$ for the three coordinate characters of a joint character $`\gamma`$, with $`\zeta_t`$ on $`F_{\rm alg}`$. For each fixed algebraic $`c`$ form the character on $`E`$

```math
 \lambda_c(v)=\eta_s(v)\theta_t(\mathrm i c v).
```

Under the common horizontal rotation this transforms as a single coordinate, and $`\zeta_t`$ is unchanged. The law of $`\lambda_c`$ is rotation invariant. Averaging the vanishing Fourier coefficient over roots of unity, exactly as in [Section 3](PROOF.md#3-averaging-one-coordinate-at-a-time), therefore gives

```math
 0=\int B_{r_i}(\lambda_{c_h})\,\mathop{\mathrm{Re}}\zeta_t(r_i h)\,d\mu(\gamma).
```

The same mean-square argument applies to the marginal of $`\lambda_{c_h}`$ against the bounded vertical factor. In particular, this does not assume that the horizontal characters are independent.

For each fixed $`\gamma`$, if either of $`\eta_s,\theta_t`$ is nonordinary, at most one $`c`$ makes $`\lambda_c`$ ordinary. Indeed the quotient for two distinct such $`c`$ would give an ordinary character $`v\mapsto\theta_t(\mathrm i(c-c')v)`$. Multiplication by a nonzero algebraic scalar is invertible on $`E`$ and real linear on the ambient plane. This would make $`\theta_t`$, then $`\eta_s`$, ordinary.

## 3. A finite average of heights

Let $`n=100k`$ and take $`h=(p-p')/n`$ for independent uniform integers $`p,p'\in\{0,\ldots,n-1\}`$. A given $`h`$ has probability at most $`1/n`$, so a given $`c_h`$ has probability at most $`2/n`$. For **every** vertical character,

```math
 \mathbb E_h\,\zeta_t(r_i h)
 =\left|\frac1n\sum_{p=0}^{n-1}\zeta_t(r_i p/n)\right|^2\ge0 .
```

Let $`A_{s,i}(\gamma)`$ denote the height average of the real integrand in Section 2. It is at least $`-2/n`$ if either horizontal character is nonordinary.

Otherwise write $`a`$ for the frequency of $`\eta_s`$ and $`b'`$ for that of $`v\mapsto\theta_t(\mathrm i v)`$. Set $`m=\max(|a|,|b'|)`$, $`X=r_i m`$. The Bessel factor is $`J_0(r_i|a+c_h b'|)`$.

If $`X\le1`$, use $`|1-J_0(u)|\le u^2/4`$, obtained by averaging $`1-\cos v\le v^2/2`$ on the circle. The argument is at most $`2X`$. Replacing the Bessel factor by one costs at most $`X^2`$, and the remaining average is nonnegative.

If $`X>1`$, put $`\delta=X^{-1/2}`$. Then

```math
 \Pr\big(|a+c_h b'|\lt\delta m\big)
 \le 6\sqrt{\delta}+2/n.
```

For $`\delta\ge1/2`$ this is immediate. Otherwise the event requires $`|b'|\ge m/2`$, because $`|c_h|\le1`$. The possible values of $`c_h`$ in the event have diameter at most $`4\delta`$ by subtracting any two vectors inside the ball. Thus $`h^2=1-c_h^2`$ ranges over an interval of length at most $`8\delta`$. The values of $`h`$ lie in at most two intervals, each of length at most $`\sqrt{8\delta}`$. Counting the mesh points gives the estimate. Outside the event the Bessel argument is at least $`\sqrt X`$, so [Section 4](PROOF.md#4-summing-the-negative-parts) bounds the absolute value by $`3X^{-1/4}`$.

Define

```math
 \phi(x)=
 \begin{cases}
 x^2 & 0\le x\le1,
 \\ \min(1,9x^{-1/4}) & x>1 .
 \end{cases}
```

Writing $`\rho(\eta)`$ for the frequency norm of an ordinary character and zero for others, all cases give

```math
 A_{s,i}(\gamma)\ge
 -\frac2n-\phi(r_i\rho(\eta_s))-\phi(r_i\rho(\theta_t)).
```

In the ordinary case we used $`|A_{s,i}|\le1`$ and that $`X`$ equals one of the two arguments of $`\phi`$. The rotation by $`\mathrm i`$ preserves the norm.

## 4. Counting exceptional scales

For every $`y\ge0`$,

```math
 \sum_{i=1}^k\phi(r_i y)\le
 \frac{2^{-48}}{1-2^{-96}}+1+
 \frac{9\cdot 2^{-6}}{1-2^{-12}}\lt\frac65 .
```

For $`y>0`$, at most one term has $`2^{-24}\lt r_i y\lt2^{24}`$. The two tails are geometric with the indicated bounds. The case $`y=0`$ is immediate.

The average $`P`$ of $`A_{s,i}`$ over the $`Mb`$ incidences therefore satisfies

```math
 P(\mathbf1)=1,\qquad
 P\ge-\frac{2}{100k}-\frac{12}{5b}\ge-\frac{5}{2b}.
```

Here the pairing involution counts the right coordinates exactly as in four dimensions, and $`b\le k`$. Since $`\int P\,d\mu=0`$, the trivial-character mass is at most $`5/(2b+5)`$. Comparing with $`1/q`$ proves $`q\ge1+2b/5=1+(k+1)/5`$.
