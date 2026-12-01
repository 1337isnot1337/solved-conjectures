# Carries from polynomial division at large cyclotomic prime factors

**Scope.** Deterministic carry tests for a prime factor whose complementary factor is small. These tests apply to the cyclotomic constructions used in [smooth blocks](smooth-blocks.md). They leave primes with intermediate-sized complements to be controlled.

## The polynomial division test

Let $`F,M\in\mathbf Z[Y]`$, with $`F`$ of positive leading coefficient and degree $`D`$, and $`M`$ monic of positive degree $`d`$. Suppose that for large positive integers $`y`$, a prime $`p`$ divides $`M(y)`$. Put $`u=M(y)/p`$ and $`n=F(y)`$. For integer $`h\geq2`$, use monic division to write

```math
F=Q_h M^h+R_h,\qquad \deg R_h\lt hd.
```

The exact identity is

```math
\frac{n}{p^h}=u^h Q_h(y)+\frac{u^h R_h(y)}{M(y)^h}.
```

The first term is an integer. If the remainder is nonzero, let $`\delta_h=hd-\deg R_h`$. Uniformly over $`u\leq y^\gamma`$ for a fixed $`\gamma<\delta_h/h`$, the magnitude of the second term tends to zero. A negative leading coefficient of $`R_h`$ then forces a carry at level $`h`$, and a positive leading coefficient excludes one. An identically zero remainder gives no carry. For any $`h\geq H+1`$ there can be no carry once $`(H+1)(d-\gamma)>D`$, since $`p^{H+1}>2F(y)`$ for large $`y`$.

In a factorization of $`F+j`$, if $`M`$ is a distinct primitive factor of multiplicity one, the primes under this size condition divide only this factor for sufficiently large $`y`$. This follows from the nonzero resultants of $`M`$ and its distinct companion factors. They occur to exponent exactly one if $`\gamma<d/2`$, since $`p^2>M(y)`$. A prime above twice the block length divides at most one shift and supplies the initial carry. Thus in that case a negative remainder at one level $`h\geq2`$ supplies the entire missing carry at this prime.

## A class with a guaranteed negative remainder

Let $`m`$ be odd, let $`L\geq3`$ be odd, and write $`D=mL`$. Put $`P=\Phi_{2m}`$, $`d=\varphi(m)`$ and $`S=(Y^m+1)/P`$. Suppose $`d>2m/3`$. In dividing $`Y^D`$ by $`P^3`$, its remainder is exactly

```math
-1+LPS-\binom L2 P^2S^2.
```

Indeed $`Y^D=(PS-1)^L`$, so the expression is congruent to $`Y^D`$ modulo $`P^3`$. Its degree is $`2m<3d`$ and its leading coefficient is $`-\binom L2`$. It follows that if $`p\mid\Phi_{2m}(y)`$ and $`\Phi_{2m}(y)/p\leq y^\gamma`$ for $`\gamma<(3\varphi(m)-2m)/3`$, the number $`n=c y^D+c-j`$ for any fixed positive integer $`c`$ and fixed $`j`$ has a carry at level three for all large $`y`$. This gives the missing carry at $`p`$ in the cyclotomic factorization of $`n+j=c(y^D+1)`$ with distinct factors. It includes every prime order $`m\geq5`$ occurring as a proper divisor of $`D`$.

## The sign can go either way at the highest order

By reciprocity of $`\Phi_{2m}`$, the first term after the polynomial part of $`y^D/\Phi_{2m}(y)^h`$ is read from the series of $`\Phi_{2m}(z)^{-h}`$ at $`z=0`$: find the first nonzero coefficient after index $`D-h\varphi(m)`$. If $`D-h\varphi(m)<0`$, the expansion already tends to zero at large $`y`$. For odd $`m`$, use

```math
\Phi_{2m}(z)^{-h}=\prod_{b\mid m}(1+z^b)^{-h\mu(m/b)}.
```

For $`D=m=105`$, the degree of $`P`$ is 48, so the only possible extra carry at primes $`p=P(y)/u`$ with $`u\leq y^\gamma`$, $`\gamma<1/2`$, is at level two. The first index after the polynomial part is 10. Its coefficient is 3, obtained from

```math
(1+z)^2(1+z^3)^{-2}(1+z^5)^{-2}(1+z^7)^{-2}.
```

The four contributing terms at degree 10 have coefficients $`-8,4,3,4`$. The positive tail excludes the extra carry at any such prime, even though its size is below the square-root limit. For $`D=m=165`$, the degree of $`P`$ is 80, the first index is 6, and the coefficient is $`3-4=-1`$ from the degree-six truncation of $`(1+z)^2(1+z^3)^{-2}(1+z^5)^{-2}`$. In this case the extra carry is forced at level two under the same bound on $`u`$. These are deterministic implications. They do not require a claim that these largest cyclotomic values are prime infinitely often.

## Propagating a sign to a larger order

Suppose $`m\mid D`$ are odd and for some $`h\geq2`$ the first nonzero tail of $`Y^D/\Phi_{2m}(Y)^h`$ is at order $`Y^{-\delta}`$ and has coefficient $`b`$. Suppose also $`D\geq h\varphi(m)`$. For an odd prime $`q\nmid m`$ with $`q>h\varphi(m)`$, the first tail of $`Y^{Dq}/\Phi_{2mq}(Y)^h`$ has coefficient $`b`$ and order $`Y^{-[q\delta-h\varphi(m)]}`$.

Indeed $`\Phi_{2mq}(z)^{-h}=\Phi_{2m}(z)^h\Phi_{2m}(z^q)^{-h}`$. Each term of the second factor gives a separate block of coefficients of width $`h\varphi(m)<q`$, and the leading coefficient in each nonzero block equals the coefficient of the term. The new cutoff index is $`q(D-h\varphi(m))+h\varphi(m)`$, the end of the block for the old cutoff. The next nonzero block starts at $`q(D-h\varphi(m)+\delta)`$. This gives the stated sign and gap.

This propagation preserves the sign constraint for the multiplied order. It does not address the unmagnified factors, and introduces a common divisor into the exponents if one uses the same seed for several shifts. The smooth-block coefficient construction uses pairwise coprime exponents. A proof via this route still requires both a choice of orders valid at all shifted factors and a way to handle the primes whose complements are outside the range of the division test.
