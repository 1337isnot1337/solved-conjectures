# Ninety-eight real vectors force the ninety-ninth

[Seven-element code](README.md) · [Exact verifier](check_98.py) · [Sources](SOURCES.md) · [Issue 1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352)

**Theorem.** Let $`y_1,\ldots,y_{98}\in\mathbb R^{44}`$ have squared norm $`28/9`$ and pairwise inner products in $`\{1/9,-8/9\}`$. They extend uniquely to 99 such vectors. The last vector is minus their sum. Joining pairs with inner product $`-8/9`$ gives a strongly regular graph with parameters $`(99,14,1,2)`$.

Thus it suffices to construct 98 such vectors, or a simple graph $A$ on 98 vertices for which $`3I-A+J/9`$ is positive semidefinite of rank at most 44. Another equivalent target is 98 equiangular lines of angle cosine $`1/7`$ in dimension 45 with absolute projection $`1/3`$ onto a fixed unit vector, using unit representatives. Orient the representatives to have positive projection, remove that projection and scale by $`\sqrt{7/2}`$. All these formulations work without a group action, a lattice hypothesis or a choice of translated lattice minimum.

This is a reduction of the open problem. **The existence of the 98 vectors is unresolved.** The proof includes a finite integer polynomial test, reproducible with `python3 check_98.py` in this directory.

## Setup

Write $`Y=[y_1\ \cdots\ y_n]`$ with $n=98$, so $`Y^\mathsf T Y=3I-A+J/9`$. We use squared norms throughout. Put

```math
T=7I_{44}-YY^\mathsf T,\quad s=Y\mathbf1,\quad
b=14\mathbf1-A\mathbf1,\quad t=\sum b_i,\quad V=\sum b_i(b_i-1).
```

Here $t$ and $V$ are even integers. With $`S=s^2`$ and $`N=\mathop{\mathrm{tr}}T^2`$, direct traces give

```math
Y^\mathsf T s=b-\mathbf1/9,\quad S=t-98/9,\quad
\mathop{\mathrm{tr}} T=28/9,\quad N=(784-63(t-14))/81.
```

Indeed $`81\mathop{\mathrm{tr}}((Y^\mathsf T Y)^2)=784n+n(n-1)+63(14n-t)`$. It follows that $`12\le t\le26`$ and $`N\le910/81<16`$. In particular $`YY^\mathsf T`$ is invertible. Let $`E=\mathop{\mathrm{im}} T`$, $`k=\dim E`$, and define

```math
g(x)=9\det(xI_E-T|_E).
```

All polynomial coefficient lists below are in descending order, starting with subscript zero. The polynomial $g$ is integral. In fact with $`C=4I+A`$,

```math
\det(xI-C+J/9)=(x-7)^{54}x^{44-k}g(x)/9.
```

The rank-one perturbation introduces at most one factor of nine in a denominator, and the indicated monic factors divide over the integers after multiplying by nine.

Let $`\mu=28/(9k)`$ and $`R=(N-k\mu^2)(k-1)/k`$. The nonzero eigenvalues of $T$ lie in $`[\mu-\sqrt R,\mu+\sqrt R]`$ by Cauchy on the remaining deviations from the mean over all $k$. Also

```math
k N\ge(28/9)^2,\qquad 1\le g_k^2\le81(N/k)^k
```

by the product bound on their squares. These inequalities on $`1\le k\le44`$ give $`k\le15`$, $`t\le22`$ and $`\mu-\sqrt R\ge-3`$. The verifier checks these finite bounds.

## Active vertices

Define $`v_i=T y_i+s/9=4y_i+\sum_{j\sim i}y_j`$. Call a vertex active if $`v_i\ne0`$. Write $a$ for the number active and $`U=\sum v_i^2`$. For $`e_i`$ the number of edges induced by the neighbors of $i$ we have

```math
v_i\cdot y_j\in\mathbb Z-b_i/9,\quad
v_i\cdot y_i=8b_i/9,\quad
v_i^2=14+b_i+b_i^2/9-2e_i\ge16 b_i^2/63.
```

The inequality is Cauchy at $i$. In particular all vertices with nonzero $`b_i`$ are active. For $`b_i=0`$ a positive squared norm is at least two. For $`b_i=\pm2`$ it is at least $`22/9`$.

We will need to exclude $`v_i^2=10/9`$ for $`b_i=\pm1`$. Suppose this happens. Set $`z=b_i v_i`$ and $`c_j=z\cdot y_j+1/9`$. These are integers with $`c_i=1`$ and

```math
h=\sum c_j\ge (98-\sqrt{90S})/9,\qquad
\sum_{j\sim i} c_j=b_i-2.
```

The latter follows by pairing $z$ with $`v_i`$. Thus $`\sum c_j(c_j-1)\ge 2(2-b_i)`$ from the negative entries alone. Comparing $`\|Y^\mathsf T z\|^2`$ with the top eigenvalue bound gives

```math
7-\mu+\sqrt R\ \ge\ (63h+98+162(2-b_i))/90.
```

This already rules out $`b_i=-1`$ since $`h\ge8`$ and the left side is at most ten. We return to $`b_i=1`$ below.

For now these congruences and bounds give, on every active row,

```math
v_i^2\ge 2-(6b_i+2b_i^2)/9 .
```

For $`\lvert b_i\rvert\ge3`$ use the Cauchy bound directly. On the other hand

```math
U=7N-\mathop{\mathrm{tr}}T^3+(14/9+98/81)S
  -2(V+7t/9+98/81)/9 .
```

This is the expansion using $`\|Y^\mathsf T s\|^2=V+7t/9+98/81`$. Summing $`(x+3)(x-1/2)^2\ge0`$ over the nonzero eigenvalues gives $`\mathop{\mathrm{tr}} T^3\ge -2N+(11/4)(28/9)-3k/4`$. Substituting in $`2a\le U+(8t+2V)/9`$ cancels $V$. The resulting upper bound with $`k\le15`$ decreases in $t$ and is less than 116 at 12. Hence $`a\le57`$.

## A denominator constraint from the inactive rows

An inactive row gives $`s\in E`$. Put $`u=(T|_E)^{-1}s`$ and $`\alpha=u^2`$. The projection of every inactive $`y_i`$ onto $E$ is $`-u/9`$. Pairing with $s$ shows $`s\cdot u=1`$. Then

```math
u\cdot v_i=b_i,\qquad
\sum (u\cdot y_i+ \alpha/9)=1+98\alpha/9,\qquad
\sum (u\cdot y_i+ \alpha/9)^2=7\alpha-1+2\alpha/9+98\alpha^2/81 .
```

The first identity uses $`T u=s`$. Cauchy on the active terms with $`a\le57`$ forces $`0<\alpha<9`$. Indeed the square of the middle expression minus 57 times the last is positive and increasing for $`\alpha\ge9`$.

Since $`\mathbf1`$ projects into the $7$-eigenspace of $`C-J/9`$ and the part corresponding to $E$ only, we can write

```math
\det(xI-C)=(x-7)^{53} x^{44-k} f(x),
\qquad
W(x)=g(x)s^\mathsf T(xI_E-T|_E)^{-1}s
    =81f(x)-(9x-161)g(x).
```

To see the projection assertion, a vector $`Y^\mathsf T w`$ with $`Tw=0`$ is perpendicular to $`\mathbf1`$ since $`s\in E`$. For the formula use the determinant lemma and

```math
\mathbf1^\mathsf T(xI-C+J/9)^{-1}\mathbf1
 =\frac{98-s^\mathsf T(xI_E-T|_E)^{-1}s}{x-7}.
```

Thus $f$ is monic integral of degree $`k+1`$. At zero, $`W/g=-1`$ and its derivative is $`-\alpha`$. Consequently

```math
f_{k+1}=-2g_k,\qquad
\alpha=9-81\frac{f_k+2g_{k-1}}{g_k}.
```

The fraction is strictly between zero and $`1/9`$. In particular $`\lvert g_k\rvert\ge10`$. Repeating the product bound with this restriction gives the following small table. The lower bound on $h$ is for the hypothetical short vector.

| $t$ | 12 | 14 | 16 | 18 | 20 | 22 |
|---|---|---|---|---|---|---|
| upper bound on $k$ | 11 | 9 | 7 | 6 | 4 | 3 |
| lower bound on $h$ | 10 | 10 | 9 | 9 | 8 | 8 |

In each column and at every allowed $k$, $`7-\mu+\sqrt R<(63h+260)/90`$ at that lower bound on $h$. The verifier checks the strict inequalities by squaring. This excludes the remaining $`10/9`$ case. Thus for every active row

```math
v_i^2\ge 2+2\lvert b_i\rvert-8b_i^2/9.
```

For $`\lvert b_i\rvert=0,1,2`$ these bounds are $`2,28/9,22/9`$, respectively. The right side is nonpositive for larger absolute values.

## Exact spectral enumeration

Here is the full rationale for the [short computation](check_98.py). Individual polynomials need only pass necessary tests. No computed real roots are used to reject a polynomial.

The leading coefficients are

```math
g=(9,-28,7(t-14)/2,\ldots),\quad
f=(1,-21,49+t/2,\ldots),\quad
W=(9t-98,28(t-14)-9V,\ldots)
```

through the indicated degrees when present. Use the traces of $T$, the determinant identity and $`s^\mathsf T T s=7S-V-7t/9-98/81`$. The last expression has absolute value at most $`S\sqrt N`$, bounding $V$. When $`k=1`$, $`N=(28/9)^2`$ forces $`t=14`$ and $`Ts=(28/9)s`$ gives $`V=0`$.

All odd-index coefficients of $g$ are even, and $W$ is even coefficientwise. Indeed $C$ is alternating over the field of two elements, so its characteristic polynomial is a square by the vanishing of odd principal minors. Adding $J$ makes no change to that polynomial modulo two. In the determinant lemma the extra numerator is the sum of all adjugate entries, equal to the trace of the adjugate by symmetry, hence the derivative of a square. This proves the assertion for $g$ by the displayed determinant for $`C-J/9`$. Also $`(x-7)g\equiv f`$ modulo two, proving the assertion for $W$. In particular $`g_k=-W_{k-1}`$ is even.

The search extends $g,W$ by their next coefficients, imposing the coefficient identity with integral $f$. Coefficient magnitudes at index $j$ are at most $`9\binom{k}{j}4^j`$ for $g$ and $`9 S\binom{k-1}{j}4^j`$ for $W$, by expanding the resolvent over eigenvectors and using $`\sqrt N<4`$. For $`k>1`$ the strict inequality $`(\mathop{\mathrm{tr}}T^3)^2<N^3`$ holds since at least two eigenvalues are nonzero. We also use

```math
\mathop{\mathrm{tr}} A^4 \equiv 2\sum_i(14-b_i)^2-\sum_i(14-b_i)\pmod8,
```

since the remaining closed walks go around four-cycles. Newton sums for $f$ give this trace, shifting by $`-4`$ and including the known eigenvalues.

To bound the next coefficients using only integer arithmetic, let $p,q$ be equal-order derivatives of $g,W$ divided by the same factorial, of degrees $j$ and $`j-1`$. For every real $x$,

```math
(p')^2-pp''\ge0,\qquad
p_0 q^2\le q_0(p'q-pq').
```

Here $`p_0,q_0`$ are the leading coefficients. The first inequality follows by logarithmic differentiation and real-rootedness. For the second, $`W/g`$ is a sum of terms $`w/(x-\lambda)`$ with nonnegative weights. This property persists under simultaneous differentiation. In fact if $`q/p`$ has this property, then $`q'/p'`$ has a nonnegative residue at each simple critical point between distinct roots, by $`(q/p)'\le0`$ and $`p''/p<0`$ there. At a root of $p$ of multiplicity $m$ the residue becomes $`(m-1)/m`$ times the old one. There are no other poles and no polynomial part. Cauchy on the resulting partial fractions proves the second inequality away from the poles, hence everywhere by continuity.

The first test is linear in the constant term of $p$, and the second is quadratic in the constant term of $q$. The program evaluates these tests at dyadic rationals. Bisection suggests test points, but neither their proximity to roots nor any sign change is assumed. Each rejected coefficient violates an integer inequality or congruence. The numbers of surviving pairs for $`t=14,16,18`$ respectively are 18, 6, 1. There are none for the other values.

## A sharper row count

Write $`B=s^\mathsf T (7I-T)^{-1}s=81 f(7)/g(7)+98`$. Set

```math
C_1=(B+1)/7,\qquad E_1=(C_1+\alpha)/7.
```

These are $`s^\mathsf T(7I-T)^{-1}u`$ and $`u^\mathsf T(7I-T)^{-1}u`$, using $`Tu=s`$. In particular $`B<98`$ since the least eigenvalue of $7I-T$ exceeds three and $`S\le100/9`$. Sum the outer products of $`(1,\mathop{\mathrm{proj}}_E y_i)`$. This gives the block matrix with diagonal blocks $98$ and $`(7I-T)|_E`$, and off-diagonal vector $s$. Each inactive row contributes the outer square of $`(1,-u/9)`$. Applying the inverse of the positive definite block matrix to this vector in the quadratic form, or taking the Schur complement, yields

```math
a\ge L=\left\lceil 98-\frac{1}{E_1/81+(1+C_1/9)^2/(98-B)}\right\rceil .
```

Let $`r=b^\mathsf T A b`$ and $`M=\sum_{b_i<0}(-b_i)`$. Then

```math
r\ge-2M(t+M),\qquad
U=14n+t+(t+V)/9-\mathop{\mathrm{tr}} A^3
 \ge 2L+(10t-8V)/9+4M.
```

The first inequality counts cross products of opposite signs. The second sums the row bounds, using $`2\sum e_i=\mathop{\mathrm{tr}} A^3`$. To compute $r$, expand

```math
\mathbf1^\mathsf T (xI-C)^{-1}\mathbf1=(x-7)g(x)/f(x)-9
```

at infinity through $`x^{-4}`$, again by the determinant lemma. The four coefficients are the walk sums for powers zero through three of $C$. Apply the polynomial $`(18-x)^2(x-4)`$ since $`b=(18I-C)\mathbf1`$.

Keeping pairs passing the two inequalities leaves five rows, each with $`t=14`$.

| $V$ | $r$ | $L$ | $U$ | $`\alpha`$ |
|---|---|---|---|---|
| 0 | 14 | 14 | $`392/9`$ | $`9/28`$ |
| 2 | 2 | 21 | $`502/9`$ | $`9/10`$ |
| 4 | $`-14`$ | 20 | 56 | $`9/10`$ |
| 6 | $`-34`$ | 20 | $`614/9`$ | $`9/10`$ |
| 10 | $`-76`$ | 27 | $`672/9`$ | $`18/11`$ |

For $`V=2,4`$ the lower bound on $U$ is attained with $`M=0,1`$ respectively. These are the smallest possible $M$, so all active rows must attain their bounds. Some $`b_i=2`$ is necessary in each case by $`V=\sum b_i(b_i-1)`$. But $`v_i^2\ge4/\alpha=40/9`$ there, contradicting equality.

## The last two exceptions

Put $`Y'=[Y,-s]`$ and $`H=T-ss^\mathsf T=7I-Y'Y'^\mathsf T`$. Denote the added index by a star. On $E$ the characteristic polynomial of $H$ is $`(g+W)/9=9f+(18-x)g`$. For $`V=6,10`$ respectively the verifier confirms that it is

```math
x(x+d)(x-1)^d,\qquad d=3,4\ \text{respectively}.
```

Define $`D_i=H y_i`$ including $`y_*=-s`$, and $`Q=Y'^\mathsf T H Y'`$. Since $`S=28/9`$, $`Y'^\mathsf T Y'=3I-A'+J/9`$ where $A'$ borders $A$ with $b$ and a zero diagonal entry. The symmetric integer matrix $A'$ has row sums 14. Thus $`Q=12I+2J-A'-(A')^2`$, with $`Q_{ii}=-\ell_i`$ where $`\ell_i=b_i(b_i-1)`$ and $`\ell_*=V`$. Also $`D_i=v_i-b_i s`$ on the original sites and $`D_*=-4s+Yb`$. Every $D_i$ is an integral combination of columns of $Y$ with coefficient sum divisible by nine. For $i$ this sum is $`18-99 b_i`$ and for the star it is $`-378`$. The Gram formula then gives integral pairings and even diagonal entries for the $D_i$.

The matrix with entries $`D_i\cdot D_j-Q_{ij}`$ is $`Y'^\mathsf T(H^2-H)Y'`$, positive semidefinite of rank one with even diagonal. It equals $`2\lambda c c^\mathsf T`$ for a primitive integral column $c$ and a positive integer $`\lambda`$. Indeed take a primitive generator of its rational column space and apply Bézout to recover the scalar by evaluating the even form. Its star diagonal divided by two is

```math
\lambda c_*^2=(D_*^2+V)/2=7-2V-r/2.
```

The two values are 12 and 25. Also $`\lambda\sum c_i^2=d(d+1)(7+d)/2`$ by trace, giving 60 and 110. Choosing $`c_*>0`$, the 25 case forces $`(\lambda,c_*)=(1,5)`$. In the 12 case the divisors permit $`(3,2)`$ or $`(12,1)`$. The projection bounds below handle both possibilities.

Write the projections of $`y_i`$ onto the negative line of $H$ as $`-\sqrt h\,c_i`$ in a suitable unit coordinate, with $`h=2\lambda/(d(d+1))`$. The squared projection onto the eigenvalue-one subspace is $`d h c_i^2-\ell_i`$ by $`Q_{ii}`$. Hence

```math
\ell_i\le d h c_i^2,\qquad (d+1) h c_i^2-\ell_i\le28/9 .
```

At the star the first inequality is equality. The component of $s$ perpendicular to the two nonzero eigenspaces has squared norm $`28/9-h c_*^2=1/\alpha`$. Consequently

```math
v_i^2=b_i^2/\alpha+d h c_i^2-\ell_i+h(d c_i+b_i c_*)^2.
```

For $`V=6`$, if $`\ell_i=2`$ the projection inequalities require $`2/3\le h c_i^2\le23/18`$. This is impossible for $`h=1/2`$ or $`h=2`$. Thus $`V=6`$ comes from one $`\ell_i=6`$. Since $`r<0`$ it must be a single $`b_i=-2`$, with sixteen ones and all remaining entries zero. At least three zero sites are active by $`L=20`$. Each costs at least six because $`v_i^2=2\lambda c_i^2`$ there. At the negative site Cauchy costs at least $`4/\alpha=40/9`$. The total is at least $`16(28/9)+3(6)+40/9>614/9`$.

For $`V=10`$, $`h=1/10`$. A negative entry is either $`-1`$ or $`-2`$. The projection inequalities force $`\lvert c_i\rvert=3`$ or $4$ respectively. The displayed norm formula then gives at least $`64/9`$ or $`58/9`$ respectively, four above the earlier bound in either case. Since $`r=-76`$ implies $`M\ge3`$, the earlier lower bound plus four gives $`U\ge 54+60/9+12+4>672/9`$, a contradiction.

## Completion

Only $`V=0`$ remains. Its polynomial $`g=9x-28`$ gives rank one. Since $`s\in E`$ and $`s^2=28/9`$, $`T=ss^\mathsf T`$ and $`Y'Y'^\mathsf T=7I`$. The entries of $b$ belong to $`\{0,1\}`$. Therefore $A'$ is a graph and $`Q=0`$ gives its full common-neighbor equation.

For 99 vectors with the prescribed inner products the initial trace calculation gives $`9\mathop{\mathrm{tr}}T^2+7s^2=0`$, using all 99 columns in $T,s$. Thus the vector sum vanishes, proving uniqueness. Conversely a Conway graph has restricted eigenvalues $3,-4$ with multiplicities 54 and 44. Its matrix $`3I-A'+J/9`$ is seven times the rank-44 orthogonal projector, so deleting any one mark supplies the required 98 vectors. This proves the equivalence.
