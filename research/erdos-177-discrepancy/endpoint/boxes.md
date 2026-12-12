# A lattice count with two simultaneous restrictions

[Orbit estimates](orbit.md) · [Use on the minor arcs](minor.md)

Use the maximum norm for vectors. Suppose $`R\ge2`$, $`Y=R^{100}`$, $`q\le 2R`$ a positive integer, $`1\le K\le R`$. Let $`\eta=(u,v)^T`$ be a primitive integer vector with $`0\le u\le v`$. Fix a primitive residue vector $`w`$ modulo $`q`$ and any real vector $`z`$. For constants fixed in the comparison signs, the number of matrices

```math
 g=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in\mathrm{SL}_2(\mathbb Z),
 \quad a,b,c,d\asymp Y,\qquad
 g\eta\equiv w\pmod q,\qquad
 |g\eta-z|\ll Yv/K
```

is $`O(Y^2/(q^2 K^2))`$. All four entries are positive. The constant is independent of the size of $`\eta`$. At $`K=1`$ we can simply omit the real restriction by using $`z=0`$ and a sufficiently large fixed implicit constant.

This estimate plays the role of [Bourgain–Kontorovich, Lemma 6.1 and (6.18)](https://arxiv.org/pdf/1107.3776#page=32). We prove the form needed here directly.

## Inverse pairs

For modulus $`m`$, let $`b,c`$ run through arithmetic progressions of lengths $`L_1,L_2\ll m`$ and steps coprime to $`m`$. The number with $`bc\equiv-1\pmod m`$ is

```math
 \frac{\varphi(m)L_1 L_2}{m^2}
 +O_\epsilon(m^{1/2+\epsilon}).
 \tag{1}
```

Indeed expand the two counting functions on the residue ring in normalized finite Fourier series. The constant term gives the displayed main term. Each nonconstant pair of frequencies $`h,k`$ contributes the product of the two coefficients times a Kloosterman sum bounded by $`\tau(m)m^{1/2}\gcd(h,k,m)^{1/2}`$ by the [Weil bound, for example (3.2) here](https://arxiv.org/pdf/1801.06089#page=5). Here $`\tau`$ counts divisors. For a progression of step $`s`$, the coefficient at $`h`$ is $`O(1/(1+|sh|_m))`$, where $`|\cdot|_m`$ denotes least absolute residue. Thus the sum of the absolute coefficients on nonzero multiples of each $`l\mid m`$ is $`O(\log(2m)/l)`$. Multiplication by $`s`$ permutes those frequencies. Bound the gcd factor by the sum of $`l^{1/2}`$ over common divisors. Since at least one frequency is nonzero, the total additional weight is $`O(\tau(m)\log^2(2m))`$, which proves (1) by the divisor bound.

## Counting matrices

There are exactly $`q`$ possible matrix classes in $`\mathrm{SL}_2(\mathbb Z/q\mathbb Z)`$ taking $`\eta`$ to $`w`$. Both vectors can be completed to determinant-one bases by Bézout's identity, and the stabilizer of a basis vector has size $`q`$.

Write $`a=a_0 m`$, with $`a_0`$ the part supported on primes dividing $`q`$, so $`(m,q)=1`$. First discard all $`a`$ with $`a_0>R^{16}`$. Their number, without imposing any residue conditions, is at most

```math
 O\left(Y R^{-8}\prod_{p\mid q}(1-p^{-1/2})^{-1}\right)
 \ll Y R^{-6},
```

since each Euler factor is at most $`p^2`$. For fixed $`a`$ there are $`O(Y)`$ matrices in all, since $`b`$ is a unit modulo $`a`$, $`c`$ is fixed modulo $`a`$ given $`b`$, and $`d`$ is determined. Thus this discard is affordable.

Fix one of the matrix classes, with entries $`a_*,b_*,c_*,d_*`$ represented by integers. For each of the $`O(Y/q)`$ remaining possible $`a`$ in its class, the first real restriction puts $`b`$ in an interval of length $`O(Y/K)`$. The second coordinate is

```math
 c(u+bv/a)+v/a .
```

Replacing $`b`$ by any one admissible value in that interval changes this expression by $`O(Yv/K)`$. Its coefficient of $`c`$ is comparable to $`v`$. Hence $`c`$ also lies in a single interval of length $`O(Y/K)`$ independent of the remaining choice of $`b`$.

We must have $`b\equiv b_*`$, $`c\equiv c_*`$ modulo $`q`$, and

```math
 bc\equiv ad_*-1\pmod{aq}.
```

Modulo $`qa_0`$ there are at most $`a_0`$ possible pairs of classes. Indeed write $`b=b_*+qj`$ and $`c=c_*+qk`$. Given $`j`$ modulo $`a_0`$, divide the congruence by $`q`$ after subtracting $`bc_*`$. This determines $`k`$ modulo $`a_0`$ since $`b`$ is a unit there by the determinant condition at each prime dividing $`a_0`$.

For each such pair, $`b,c`$ run through progressions of step $`qa_0`$ and lengths $`O(m/(qK))`$ since $`m\gg R^{84}`$. Their remaining restriction is $`bc\equiv-1\pmod m`$. By (1), summing over the pairs costs at most

```math
 O\left(\frac{Y}{q^2 K^2} + R^{16}Y^{1/2+1/100}\right)
 \ll Y/(q^2 K^2).
```

The $`O(Y/q)`$ choices of $`a`$ per class and $`q`$ classes prove the claim.
