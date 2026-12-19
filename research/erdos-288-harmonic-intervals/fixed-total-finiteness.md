# Finiteness at every fixed integer total

In [Erdős–Graham's two-interval problem](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=30), fix any positive integer $`m`$. There are only finitely many pairs of finite nonempty positive integer intervals whose reciprocal sums add to $`m`$. In particular this holds for total one. Both lengths are unrestricted.

More generally, for each fixed $`0\lt\kappa\lt1/5`$ there are only finitely many separated solutions $`[a,b],[c,d]`$ with $`b\lt c`$ and total $`m\le(\log b)^\kappa`$. The problem with arbitrary growing total is still open here.

## A one-block estimate

Write $`H_n=\sum_{j=1}^n1/j`$ with $`H_0=0`$. Fix $`0\le\kappa\lt1/5`$, $`M\ge1`$ and

```math
\frac{2}{2-5\kappa}\lt \beta\le 2.
```

For all sufficiently large $`b`$, all $`1\le a\le b`$ and all integers $`1\le m\le M(\log b)^\kappa`$,

```math
\left|H_b-H_{a-1}-m\right|\gt b^{-2-\beta}.
```

In particular for any fixed positive integer $`m`$ the lower bound $`b^{-3-\epsilon}`$ holds for every $`\epsilon\gt0`$ once $`b`$ is sufficiently large. [Lim and Steinerberger](https://arxiv.org/abs/2405.11354) obtain close approaches to one using rescaled convergents of $`e`$. Here we keep the second term of the harmonic expansion as an inhomogeneous constraint on simultaneous approximation. We prove the needed estimate by a Hermite–Padé construction with five polynomials.

### Three relations from the endpoints

Suppose the estimate fails along a sequence with $`b\to\infty`$. Put $`t=e^m`$, $`q=2a-1`$ and $`p=2b+1`$. Since $`m=o(\log b)`$, integral comparison gives $`q=b^{1+o(1)}`$ and $`t=b^{o(1)}`$. In what follows, bounds with $`o(1)`$ are along this sequence. The centered Euler–Maclaurin formula

```math
H_j=\gamma+\log(j+1/2)+\frac{1}{24(j+1/2)^2}+O(j^{-4})
```

gives

```math
\log(p/q)=m+\frac{1}{6q^2}-\frac{1}{6p^2}
             +O(q^{-4}+b^{-2-\beta}).
```

First $`p/q=t(1+O(q^{-2}+b^{-2-\beta}))`$. Substituting this back into $`p^{-2}`$ and exponentiating gives

```math
p=tq\left(1+\frac{1-t^{-2}}{6q^2}
                  +O(q^{-4}+b^{-2-\beta})\right).
```

Set $`X=6q^2+2`$, $`Y=6pq`$ and $`Z=6p^2+2`$. The shift by two removes the constant error in the square, while the mixed product keeps two exponential terms.

```math
Y=tX-t-t^{-1}+O(b^{-\beta+o(1)}),
\qquad Z=t^2X+O(b^{-\beta+o(1)}).
```

We used $`\beta\le2`$. To contradict these relations we will pair the nonzero integer vector $`(X,Y,Z,-1,-1)`$ with five independent integer rows. The two copies of $`-1`$ let us treat the two summands of the offset separately under differentiation.

### Choosing the orders

Choose a constant $`\alpha`$ strictly between $`2/(2-5\kappa)`$ and $`\beta`$. For a sufficiently small fixed $`\delta\gt0`$ put

```math
s=\frac{1}{1-\kappa}+2\delta,\qquad
r=5-2s-\delta.
```

Then $`r\gt2`$, $`s\gt1`$ and

```math
(1-\kappa)(r-\delta)\gt 1+2/\alpha,\qquad
(1-\kappa)(s-\delta)\gt1.
```

The first strict inequality follows by continuity from $`3-5\kappa\gt1+2/\alpha`$ at $`\delta=0`$. Set

```math
n=\left\lfloor\frac{\alpha\log b}{\log\log b}\right\rfloor,\qquad
u=\lfloor rn\rfloor,\qquad v=\lfloor sn\rfloor.
```

In particular $`n!=b^{\alpha+o(1)}`$. We use $`n`$ large enough for all fixed strict inequalities below.

### Auxiliary polynomials

There are polynomials $`A,B,C,D,E`$, not all zero, of degree at most $`n`$, each written as $`\sum_{i=0}^n a_i z^i/i!`$ with integer coefficients $`\lvert a_i\rvert\le\exp(O_\delta(n))`$ in this basis, such that at zero the functions

```math
F=e^{-z}A+B+e^z C,\qquad
G=B+e^{-z}D,\qquad
J=B+e^z E
```

have orders at least $`u,v,v`$ respectively. Indeed, imposing vanishing derivatives gives at most $`u+2v\le(5-\delta)n`$ homogeneous integer equations in $`5(n+1)`$ unknowns. The entries are signed binomial coefficients or zero and are at most $`2^{5n}`$ in magnitude. For coefficient vectors with entries from zero to $`T=\lceil e^{K n}\rceil`$ the image has at most

```math
(1+10(n+1)2^{5n}T)^{(5-\delta)n}
```

values. For $`K`$ sufficiently large depending only on $`\delta`$ this is less than $`(T+1)^{5(n+1)}`$. Subtract two vectors with equal image.

### Independence at the evaluation point

Write $`f=(e^{-z}A,B,e^z C,e^{-z}D,e^z E)`$. We need all five components to be linearly independent over the constants. The following count also controls how many derivatives we need.

For any $`l`$ independent components of $`f`$ their Wronskian, using derivatives zero through $`l-1`$, is a nonzero exponential times a polynomial of degree at most $`ln`$. Factor each exponential from its column. Nonvanishing follows from analyticity and independence, for one can change basis to germs of distinct leading orders, whose Wronskian has nonzero leading coefficient by the Vandermonde determinant. A constant change of basis scales the Wronskian by a nonzero constant. Thus if a basis includes functions of orders $`w_i`$ at zero, the order of this polynomial there is at least the sum of $`\max(0,w_i-l+1)`$ over those functions.

The functions with distinct exponential frequencies are independent whenever their polynomial coefficients are nonzero, by comparing growth on the positive real axis. Consequently $`F`$ cannot be identically zero, since that would give $`A=B=C=0`$ and then $`v\gt n`$ would give $`D=E=0`$. All three of $`A,B,C`$ are nonzero, since otherwise a Wronskian of size at most two containing $`F`$ in its basis would force $`u\le2n+1`$.

Let $`l`$ now be the dimension of the full component span. It is at least three.

* For $`l=3`$, the functions $`F,G`$ are independent since $`G`$ has no frequency $`+1`$ and contains $`B`$. The order bound gives $`u+v-4\le3n`$, impossible since $`r+s\gt3`$.
* For $`l=4`$, exactly one of the two frequency pairs $`(A,D)`$ and $`(C,E)`$ is independent. If it is $`(A,D)`$, the negative frequency in a relation among $`F,G,J`$ forces both coefficients of $`F,G`$ to vanish. If it is $`(C,E)`$, the positive frequency forces both coefficients of $`F,J`$ to vanish. Thus all three forms are independent, giving $`u+2v-9\le4n`$, again impossible.

Hence $`l=5`$. Taking a basis containing $`F,G,J`$ shows that the polynomial in the full Wronskian vanishes to order at least $`u+2v-12`$ at zero. Since $`m\ne0`$, its order at $`m`$ is at most

```math
5n-u-2v+12\le\delta n+15.
```

Differentiate the Wronskian at $`m`$ to that exact order of vanishing. By the product rule at least one determinant of derivative rows is nonzero. Each derivative index $`j`$ in that determinant satisfies $`0\le j\le\delta n+19`$. Removing the same nonzero exponential factor from each column and multiplying each row by $`n!`$ gives five independent integer rows of the form

```math
R_j=n!\left((\partial-1)^j A,\ \partial^j B,\quad
             (\partial+1)^j C,\ (\partial-1)^j D,\quad
             (\partial+1)^j E\right)(m),
\qquad \partial=d/dz.
```

Integrality uses that $`m`$ is an integer and $`n!`$ clears the divided-power denominators.

### Size of the pairings

For these indices the entries of $`R_j`$ are bounded by $`n!\exp(O_\delta(n)+m)=b^{\alpha+o(1)}`$, by the binomial theorem and the coefficient bound. For $`U=F,G,J`$ put $`w=u,v,v`$ respectively. Its Taylor coefficients in the divided-power basis are bounded in absolute value at index $`i`$ by $`\exp(O_\delta(n))2^i`$. Thus

```math
\lvert U^{(j)}(m)\rvert
\le \exp(O_\delta(n)) 2^j e^{2m}
     \frac{(2m)^{w-j}}{(w-j)!}.
```

This follows by summing the exponential tail starting at index $`w-j`$ in the differentiated series. Here $`\log m\le\kappa\log\log b+O(1)`$. Since $`w-j\ge(\rho-\delta)n-O(1)`$ for $`\rho=r`$ or $`s`$ respectively, Stirling's formula bounds the last display by

```math
b^{-\alpha(1-\kappa)(\rho-\delta)+o(1)}.
```

Now take the scalar product with the endpoint vector. By the two relations above, it is

```math
R_j\cdot(X,Y,Z,-1,-1)
=n!\left(tX F^{(j)}(m)-tG^{(j)}(m)-t^{-1}J^{(j)}(m)\right)
   +O(b^{\alpha-\beta+o(1)}).
```

The coefficient of the differentiated $`B`$ here is $`tX-t-t^{-1}`$. The factors in the other four columns are exactly those of the vector and the shifted differential operators. The three exponents controlling the magnitude are

```math
2+\alpha-\alpha(1-\kappa)(r-\delta),\quad
\alpha-\alpha(1-\kappa)(s-\delta),\quad
\alpha-\beta.
```

All are strictly negative. Thus each of the five integer pairings vanishes for large $`b`$. Independence would make the endpoint vector zero, a contradiction proving the one-block estimate.

## Application to the pair

If the two intervals intersect, [Nayak's Theorem 3.2](https://drive.google.com/file/d/1xPjdOaIAuM9qoAhc9JXTzGLpzybF8arc/view) gives finitely many pairs even without fixing the total. Otherwise order the intervals by position. For bounded $`b`$ every upper term divides $`\mathop{\mathrm{lcm}}(1,\ldots,b)`$, so only finitely many pairs occur. Along a putative sequence with $`b\to\infty`$, [scale separation](scale-separation.md) gives

```math
0\lt m-(H_b-H_{a-1})=\sum_{j=c}^d1/j=o(b^{-4}).
```

This contradicts the one-block estimate with $`\beta=2`$ in the asserted range. In particular the argument covers a singleton upper interval at every fixed total.

See [prior work and search limits](SOURCES.md) and the [small exact checks](check_fixed_total.py). The proof is written, with no Lean verification or independent review.

### Further prior-work check on 12 December 2026

I checked the [journal record](https://doi.org/10.1112/mtk.70009), [v3 preprint](https://arxiv.org/abs/2405.11354v3), Steinerberger's publication list, both Semantic Scholar citation lists and searches on differences of harmonic numbers, lower bounds, near-integer sums, simultaneous approximation and Hermite–Padé. The citing paper returned by Semantic Scholar treats means of fractional parts. The OpenAlex citation requests were rate limited. The bounded web, DataCite, Hexagon and Palomar searches did not yield this lower bound. The [Chudnovsky–Fischler–Rivoal linear independence result](https://hexagonmath.org/pdf/2612.00136v1) concerns rational linear forms in E-function values. The argument here uses different vanishing orders for a main term and two offsets and proves the auxiliary bounds directly. Lim–Steinerberger's answer to the original [problem 314](https://www.erdosproblems.com/314) is prior work.
