# The prime-coordinate local densities

At the actual prefix 42, five-prime replacement fails even though its normalized product of local densities converges absolutely to a positive number. The argument for convergence works for arbitrary width at least five. The normalization conditions each coordinate to be a unit, as appropriate for a prime-variable heuristic. It concerns congruence densities alone.

Fix positive integers $R,c$ and an integer $k\ge5$. For each prime $l$ and positive integer $h$, let $N_h(l)$ count the ordered unit tuples modulo $l^h$ solving the following equation in reciprocal coordinates:

```math
F(y)=R\sum_{i=1}^k y_i+\prod_{i=1}^k y_i-c=0.
```

Inversion permutes the units, so these counts also apply in Wang's original coordinates. Define the local factor and product by

```math
\sigma_l=\lim_{h\to\infty}\frac{l^h N_h(l)}{\varphi(l^h)^k},
\qquad
\mathfrak S=\prod_l\sigma_l .
```

**Proposition.** Every local factor exists and is finite. It is positive exactly when there is a unit solution over the $l$-adic integers. Away from a finite set of primes,

```math
\sigma_l=1+O_k\bigl(l^{1-k/2}\bigr).
```

In particular, if each prime has a unit solution at all powers, the product converges absolutely to a positive number. For $R=42,c=1,k=5$ this applies, by the two signed rational witnesses in the [ambient-prefix argument](README.md). The same prefix has no positive solution in five distinct primes greater than 43.

## Counting at a good prime

Write $m=k-1$, $A=(l-1)^m$, and initially let $l$ divide none of $Rc$. In the first $m$ coordinates $z$, let $U$ count the tuples with sum $c/R$ and let $D$ count those with product $-R$. Let $T$ count the intersection. The final coordinate has coefficient $R+\prod z_i$ and right side $c-R\sum z_i$. Hence the number of unit solutions modulo $l$ is

```math
N_1(l)=A-D-U+lT,\qquad D=\frac A{l-1},\qquad U=\frac{A-(-1)^m}{l}.
```

When neither side vanishes there is one unit choice. When both vanish there are $l-1$ choices. The formula for $U$ follows from additive-character orthogonality at the nonzero target $c/R$.

The product is approximately uniform among tuples with this sum:

```math
T=\frac{U}{l-1}+E,\qquad |E|\le l^{(m-1)/2}.
```

Indeed, expand the product indicator by multiplicative characters. The trivial character gives the main term. For a nontrivial character $\chi$, use additive orthogonality for the sum condition. With $s=c/R$ and $e_l(v)=\exp(2\pi i v/l)$, its unnormalized contribution before averaging over multiplicative characters, up to a unit-modulus factor from the product target, is

```math
\frac{G(\chi)^m}{l}\sum_{u\ne0}e_l(-us)\overline{\chi}(u)^m,
\qquad G(\chi)=\sum_{v\ne0}\chi(v)e_l(v).
```

The zero additive frequency vanishes. The Gauss sum has modulus $\sqrt l$. The final sum has modulus $\sqrt l$ for a nontrivial character power and modulus 1 for the trivial power since $s$ is nonzero. Averaging proves the asserted bound. [Gauss-sum identities and proofs](https://kconrad.math.uconn.edu/blurbs/gradnumthy/Gauss-Jacobi-sums.pdf)

Substitution gives the exact normalized expression

```math
\frac{lN_1(l)}{(l-1)^{m+1}}
=1-\frac{(-1)^m}{(l-1)^{m+2}}+\frac{l^2 E}{(l-1)^{m+1}}.
```

The error is of order $l^{(1-m)/2}$. A singular unit zero modulo $l$ would satisfy $R+\prod y_i/y_j=0$ for every $j$, so all coordinates equal some $v$, with $v^{k-1}=-R$ and $(k-1)Rv=c$. This excludes singular zeros outside the primes dividing

```math
(k-1)Rc\bigl(c^{k-1}+(k-1)^{k-1}R^k\bigr).
```

There each solution lifts to exactly $l^{k-1}$ solutions at the next power, proving the estimate for the limiting factor.

## Why the exceptional factors are finite

The critical equations above are also necessary in characteristic zero. They would give $c^{k-1}+(k-1)^{k-1}R^k=0$, impossible for positive rational $R,c$. Thus at every $l$-adic unit zero at least one partial derivative is nonzero, though it can be divisible by $l$.

Here is an elementary local counting argument. Use the probability measure on the unit tuples that assigns equal mass to all unit tuples modulo each prime power. Cover the compact zero locus by finitely many residue balls, and refine to a common level $L$ so that on each ball meeting the zero locus a chosen coordinate derivative has constant valuation $a<L$. On every other ball at level $L$ the valuation of $F$ is bounded by compactness. If there are no zeros at all, this proves that the factor is zero.

On a ball meeting the zero locus, center it at a zero. Fix all coordinates except the chosen one, and let the chosen coordinate vary through its ball. Multilinearity makes $F$ affine in that coordinate, with slope of valuation $a$. Its image is a residue ball of level $L+a$, uniformly distributed there. That image contains zero exactly when the value at the central coordinate vanishes modulo $l^{L+a}$. This depends only on a fixed finite level of the other coordinates and holds in a neighborhood of their center. For every $h\ge L+a$ the conditional fraction with $F=0$ modulo $l^h$ is therefore either zero or $l^{L+a-h}$. Multiplying by $l^h$ and integrating gives an eventually constant, finite positive contribution from this ball. This proves the factor assertion. Compatible solutions at all powers exist whenever every power has a solution, by compactness. Since $k\ge5$, the good-prime error is summable.

## The ambient example

For $R=42,c=1,k=5$ the only possible singular primes outside the divisors of $4R$ divide

```math
1+4^4\,42^5=33456955393=29\cdot251\cdot1427\cdot3221.
```

At each of these four primes there is precisely one singular tuple modulo $l$, the constant tuple $v=1/(4R)$. It has no lift modulo $l^2$. At this rational representative the value is $(1+4^4 R^5)/(4^5 R^5)$, of valuation one, and all first derivatives vanish modulo $l$. Consequently every lift has the same nonzero value modulo $l^2$. The local factor at these primes is exactly $l(N_1(l)-1)/(l-1)^5$. At the divisors 2, 3, 7 of $R$, the reduced equation is a product equal to 1, every solution is smooth, and the factors are respectively $2,3/2,7/6$. All other factors equal $lN_1(l)/(l-1)^5$.

This supplies local densities for a five-prime search and explains precisely which singular residue classes die on lifting. Infinitude in Erdős problem 313 remains unresolved.
