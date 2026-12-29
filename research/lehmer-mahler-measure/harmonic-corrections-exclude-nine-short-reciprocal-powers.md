# Harmonic corrections exclude a relation on nine short reciprocal powers

Let $`\alpha`$ be a nontorsion algebraic unit, $`K=\mathbb Q(\alpha)`$, $`d=[K:\mathbb Q]`$, and $`h=\log M(\alpha)`$. Suppose nine distinct integer exponents are symmetric about their midpoint, with width $`E`$. Put $`L=Eh/d`$ and $`U=\max(h,L)`$. Then

- A binary dependence on all nine powers in $`O_K/2O_K`$ requires $`U\ge1/2{,}000{,}000`$. Below this threshold the nine powers are independent modulo two.
- In particular a nontorsion unit whose reciprocal minimal polynomial has at most nine odd coefficients has $`\log M(\alpha)\ge1/2{,}000{,}000`$.
- If $`U\lt10^{-11}`$, the nine powers extend together to an integral basis of $`O_K`$. The odd-prime part holds for **any** nine distinct exponents in the given width.

On the full four-dimensional torus, a finite probability law makes every nine-term signed lift exceed two in geometric mean, even after Frobenius doubling. Here a harmonic correction accounts for the angular distribution of the conjugates of $`\alpha`$. [Obstruction to pointwise sign tests on nine terms](four-reciprocal-pairs-of-short-powers-extend-to-an-integral-basis.md#limits-on-the-next-two-reflection-patterns).

## Transferring an angular correction to conjugates

Let $`Q(X)`$ be a nonzero rational polynomial of degree at most $`D`$. Suppose that everywhere on the unit circle

```math
       |Q(e^{it})|\exp\!\left(\sum_{m=1}^B b_m\cos(mt)\right)\le A
```

for real coefficients $`b_m`$ and $`A>0`$. Put $`W=\max(h,Bh/d)`$. Then

```math
 |N_{K/\mathbb Q}Q(\alpha)|^{1/d}
 \le A\exp\!\left( Dh/d+\sum_{m=1}^B|b_m|\big((15/2)\sqrt W+4W\big)\right).
```

Multiply $`Q(X)`$ by $`\exp(\sum_m b_m X^m)`$ and apply the maximum principle on the disk. Apply it also to $`X^D Q(1/X)`$ with the same exponential factor, since the cosine correction is even. For a conjugate $`z`$, set $`r_z=\min(|z|,|z|^{-1})`$ and $`u_z=z/|z|`$. The radial price is $`\max(1,|z|)^D`$, while the logarithmic correction is $`\sum_m b_m r_z^m\Re(u_z^m)`$ on either side of the circle. The angular bound gives $`|d^{-1}\sum_z u_z^m|\le(15/2)\sqrt W+2W`$. The radial change costs at most

```math
    d^{-1}\sum_z(1-r_z^m)\le(m/d)\sum_z |\log|z||=2mh/d\le2W.
```

Averaging and multiplying the radial prices proves the estimate. Thus the loss depends only on the total absolute coefficient weight of the correction, its largest frequency and the degree of the polynomial product. [Angular bound for short powers, with degree losses allowed](primitive-lattices-from-five-short-powers-of-a-small-mahler-unit.md).

## A corrected sign product

Translate the nine exponents to $`0,\pm n_1,\ldots,\pm n_4`$, with $`0<n_1<n_2<n_3<n_4=N`$ and $`E=2N`$. For arbitrary four real angles form

```math
 F_{k,\epsilon}=1+2\sum_{j=1}^4\epsilon_j\cos(k\theta_j),\qquad
 H(\theta)=-16\sum_j\cos(2\theta_j)-12\sum_j\cos(4\theta_j).
```

Use all 16 sign vectors separately. Give $`F_{1,\epsilon}`$ weight 12 and $`F_{2,\epsilon}`$ weight 7. Then

```math
      \exp(H(\theta))\prod_{k,\epsilon}|F_{k,\epsilon}|^{w_k}
                 \ \lt\ 2^{304}e^{-1}.
```

The [integer interval verifier](verify_four_reciprocal_pair_signs.cpp) proves this with argument `--center`. It uses the logarithmic tangents and signed derivatives of the four-pair certificate. It includes all 16 signs, accounts for the constant term in each fixed-sign Taylor expansion, and adds the potential to the gradient. Each term $`b\cos(k\theta_j)`$ has absolute Taylor remainder at most $`|b|k^2r^2/2`$ at angular radius $`r`$. Sorting the angles in $`[0,\pi]`$ and simultaneously reflecting them in $`\pi/2`$ preserves the product and the even-frequency correction. Compile with `c++ -std=c++17 -O3 verify_four_reciprocal_pair_signs.cpp -o /tmp/four-pair-signs` and run `/tmp/four-pair-signs --center`. The numbers of visited boxes through depth six are $`1,5,31,250,2532,29368,80091`$, with $`0,0,0,0,122,23385,80091`$ certified at those depths. The largest certified upper bound for the corrected logarithm is $`3518323567/2^{24}`$.

A dependence on all nine powers modulo $`2O_K`$ makes every signed lift at levels one and two divisible by two, by Frobenius. Use translated integral exponents in $`[0,E]`$ for the 304 factors, doubling them at level two, so the product $`Q`$ lies in $`\mathbb Z[X]`$ and has degree at most $`416E`$. On the unit circle its modulus equals the angular product with $`\theta_j=n_jt`$. If a factor vanishes at $`\alpha`$, the coefficient bound gives $`2L\ge1/(64\cdot9^2)`$ from nine terms in width at most $`2E`$. Otherwise the norm has absolute value at least $`2^{304d}`$. The correction has total absolute coefficient weight at most $`4(16+12)=112`$ and maximum frequency $`4N=2E`$. The transfer inequality forces

```math
             1\le416L+112\big((15/2)\sqrt{2U}+8U\big).
```

The right side is less than one at $`U\le1/2{,}000{,}000`$. This proves the nine-term exclusion. [Coefficient correlation bound (1)](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md).

At these heights Smyth's bound implies that $`\alpha`$ and $`\alpha^{-1}`$ are conjugate. A binary relation on seven or eight sites can therefore be reflected in the center of the full list. If its support changes, adding the two relations leaves at most four sites, since at most two of the nine were omitted. If it is unchanged, it is itself symmetric. The bounds for up to eight sites exclude both alternatives. Up to six sites need no symmetry. For the application to the minimal polynomial, its odd coefficients give a binary relation in width $`d`$, so $`U=h`$. [Symmetric binary supports of size up to eight and Smyth’s bound](a-mahler-gap-for-reciprocal-polynomials-with-eight-odd-coefficients.md).

## Nine unrestricted powers at an odd prime

Translate any nine distinct exponents to width $`E`$ starting at zero. Rational independence follows from the coefficient bound at the stated threshold. If an odd prime $`p`$ divides the index in the saturation, its centered lift can be chosen to represent a nonzero algebraic integer $`F(\alpha)`$, where $`F(X)=\sum c_i X^{e_i}`$ and $`\sum c_i^2\le k(p+1)/(12p)`$ for $`k`$ nonzero coordinates. Unless $`p=3`$ and $`k=9`$, this upper bound is at most $`9/10`$. The squared-norm estimate then gives

```math
  1\le e^{2L}\frac9{10}\left[1+8\big((15/2)\sqrt U+2U\big)+36L\right]\lt1
```

for $`U\lt10^{-11}`$. [Centered lifts and inequality (3)](primitive-lattices-from-five-short-powers-of-a-small-mahler-unit.md#odd-primes).

In the remaining case each $`c_i=\pm1/3`$, so $`\sum c_i^2=1`$. Write $`\mathbb E`$ for the average over conjugates. Set $`Y_z=|F(z)/\max(1,|z|)^E|^2`$, so $`0<Y_z\le9`$. The average absolute difference from $`|F(u_z)|^2`$ is at most $`4L\|c\|_1^2=36L`$ by the radial estimate in the preceding reference. In the trigonometric polynomial $`|F(u)|^2-1`$ the constant term vanishes, the sum of absolute Fourier coefficients is at most eight, and the coefficient at the largest frequency $`E`$ is exactly $`c_{\min}c_{\max}=\pm1/9`$, since only the two extreme exponents have that difference. All nonzero frequencies needed to test this polynomial against either $`1`$ or $`u^{-E}`$ are at most $`2E`$ in absolute value. Their conjugate means have modulus at most $`\delta=(15/2)\sqrt{2U}+4U`$. It follows that

```math
 \mathbb E(Y_z-1)\le8\delta+36L\lt1/3000,\qquad
 \left|\mathbb E((Y_z-1)u_z^{-E})\right|\ge1/9-8\delta-36L>1/10.
```

In particular $`\mathbb E[(Y_z-1)^2]>1/100`$ by Cauchy–Schwarz. For $`0<y\le9`$,

```math
                \log y\le y-1-(y-1)^2/16.
```

The right side minus the left has derivative $`(y-1)(8-y)/(8y)`$, value zero at one and positive value at nine. Integrality of $`F(\alpha)`$ now gives

```math
 0\le (2/d)\log|N_{K/\mathbb Q}F(\alpha)|=2L+\mathbb E\log Y_z
     \lt 2L+1/3000-1/1600\lt0.
```

This excludes the last odd prime. For the symmetric list the rationally independent powers span a saturated subgroup of the free group $`O_K`$ by the odd-prime and binary conclusions, so they extend to an integral basis.
