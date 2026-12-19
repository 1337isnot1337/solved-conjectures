# The nine quartics are excluded

**Update, 12 December 2026.** The [real-embedding argument](embeddings.md) excludes the entire degree-four case with at most two representations per sum. In particular, every polynomial listed below has a negative real root, whereas every real image of the first weight must be positive. None of the finite checks is needed for this conclusion.

## Earlier reduction, 11 December 2026

This is an auxiliary reduction in the [two-representation case of Letac's conjecture](embeddings.md). The finite exclusions here use [an exact Python checker](check_quartics.py). No computation is needed for the [current theorem](embeddings.md) or [the general restrictions](restrictions.md).

**Claim.** If there is a counterexample with coefficient-field degree four, the first fractional weight on one die has minimal polynomial

```math
P(T)=T^4-sT^3+(1+s-b)T^2+bT-1
```

with $`(s,b)`$ in the following list.

| s | Possible b |
| ---: | --- |
| 1 | 2, 3 |
| 2 | 1, 2, 3 |
| 3 | 1, 2 |
| 4 | 0, 1 |

The list gives necessary conditions only. No pair of dice is constructed.

## Bounding the coefficients

The totally real case is excluded by [the known theorem](https://hexagonmath.org/2612.00827v1), and the field has a real embedding, so there are two real embeddings and one complex pair. The [preceding restrictions](restrictions.md) give one real conjugate outside the unit interval. Exchange x and $`1-x`$ if needed so this conjugate t is negative. Then

```math
-\varphi\lt t\lt0,\qquad 44/125\lt x\lt81/125.
```

As x and $`1-x`$ are algebraic units and generate the field, the monic minimal polynomial P has $`P(0)=-1`$ and $`P(1)=1`$. These are their respective norms, with signs given by the two real embeddings. This gives the asserted shape.

All conjugates have modulus below $`1+\varphi\lt8/3`$. Hence $`|s|\le10`$ and $`|b|\le75`$, by summing four terms for each elementary symmetric function. The two real roots and nonreal pair require

```math
P(44/125)\lt0,\quad P(81/125)>0,\quad
P(-\varphi)>0,\quad \mathop{\mathrm{disc}}(P)\lt0.
```

For example, in the product of squared root differences the conjugate pair supplies one negative factor and the remaining factors have positive product. The function `candidates` in the checker tests all 3,171 integer pairs in the coefficient box. It evaluates at rationals by clearing denominators, at $`-\varphi`$ using $`\varphi^2=\varphi+1`$, and computes the discriminant by the Sylvester determinant of P and its derivative. The eleven survivors are the listed nine and $`(3,0),(5,-1)`$.

## Excluding the last two extra polynomials

Write z for the nonreal conjugate in the upper half-plane. To violate the [embedding test](embeddings.md), it is enough to keep all recursively generated fractional weights outside the open unit disk at this embedding. Put

```math
L=\{w\in\mathbb C: |w|\ge3,\ |1-w|\ge3\}.
```

For each polynomial the checker constructs a finite set E of representatives evaluated at z such that

1. z belongs to E and E is closed under $`w\mapsto 1-w`$.
2. Every member of E has modulus at least $`4/3`$.
3. Every product of two members of E is in E or L.

Then $`E\cup L`$ is closed under complements and products. A product involving a member of L has modulus at least $`3\cdot4/3=4`$, hence belongs to L. By the weight recursion, a fractional weight at this embedding must belong to $`E\cup L`$. Multiplication by an endpoint weight just leaves the other factor unchanged. This gives the required contradiction in both cases.

## Exact certificates

The two centers c below are exact terminating decimals. Each radius is $`\rho=10^{-10}`$.

| s | b | Real part of c | Imaginary part of c | Number of representatives |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 0 | 1.397845988986 | 1.321051346986 | 16 |
| 5 | −1 | 2.339092837762 | 0.446630099998 | 18 |

Write $`P(c+t)=\sum_j d_j t^j`$. The checker certifies

```math
\rho\max(|\Re d_1|,|\Im d_1|)
>
\sum_{j\ne1} \rho^j\bigl(|\Re d_j|+|\Im d_j|\bigr).
```

By Rouché's theorem applied to the linear term, there is exactly one zero inside the disk. It is in the upper half-plane and has modulus below three.

Represent each element of E by an integer polynomial W of degree at most three, multiplying modulo P. With $`W(T)=\sum_j c_jT^j`$, the bound

```math
|W(z)-W(c)|\le\rho\sum_{j=1}^3 j|c_j|3^{j-1}
```

follows by telescoping. For a required lower bound h, the checker compares $`|W(c)|^2`$ with the square of the sum of h and the error allowance. It starts with z and its complement, adds each product and its complement unless both are certified to have modulus above three, and repeats until the set stops growing. All comparisons use integers and rational numbers. The numbers in the last column count distinct reduced polynomials.
