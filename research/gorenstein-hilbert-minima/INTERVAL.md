# Every intermediate entry over every field

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026 · [Issue 3260](https://github.com/1337isnot1337/solved-conjectures/issues/3260)

**Theorem.** Fix a field $`k`$, a socle degree $`e`$, indices $`1\le i\lt j\le\lfloor e/2\rfloor`$ and an integer $`n\ge1`$. Among standard graded Artinian Gorenstein algebras over $`k`$ with $`h_i=n`$, the possible values of $`h_j`$ form the entire integer interval from [the minimum in (1)](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gorenstein-hilbert-minima/PROOF.md) to the Macaulay upper bound $`F_{i,j}(n)`$. In particular the possible Hilbert vectors of socle degree four or five are the same over all fields.

[R401, §6](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md) proves the interval in characteristic zero and characteristic greater than $`e`$. For upper values it interpolates at distinct field elements. Here we give a construction that works even over the field of two elements. A finite algebra with a perfect multiplication pairing takes the place of the points. Only $`h_i`$ and $`h_j`$ are being prescribed.

## 1. Reducing to interpolation

For values at most $`n`$, take the monomials $`\mathcal O`$ giving the minimum in [§5 of the minimum proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gorenstein-hilbert-minima/PROOF.md). If that minimum equals $`n`$ use pure powers. Otherwise delete maximal monomials one at a time, increasing the number of separate pure powers to keep $`h_i=n`$. At each deletion the drop in (8) changes by at most one since its two index ranges are disjoint. It ends at zero for the empty collection. Thus (9) realizes every intervening value.

For $`1\le d\le j`$, let $`B_d(s)`$ count the degree $`d`$ divisors of the first $`s`$ degree $`j`$ monomials in colex order. The monomial with smaller exponent at the last variable where they differ comes first. For $`s\ge1`$ put $`B_0(s)=1`$. By [the colex description of Macaulay growth](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bb866afeefe7afbbde7af0769469b76014a8c250/results/algebra-and-coding/r401-gorenstein-hilbert-projections/PROOF.md), $`B_d(s)=\min\{a:F_{d,j}(a)\ge s\}`$ for $`1\le d\le j`$.

We will construct for every $`s\ge1`$ a finite-dimensional commutative unital $`k`$-algebra $`R`$ and a surjection $`k[X_1,\ldots,X_r]\to R`$ such that

* some linear functional $`\lambda:R\to k`$ makes $`\lambda(ab)`$ a perfect pairing on $`R`$,
* the image $`R_{\le d}`$ of polynomials of total degree at most $`d`$ has dimension $`B_d(s)`$ for $`0\le d\le j`$, and $`R_{\le j}=R`$.

Given this, homogenize with a variable $`y`$. On forms of degree $`e`$ use the functional obtained by setting $`y=1`$, mapping to $`R`$ and applying $`\lambda`$. Take the Gorenstein quotient as in [the minimum proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gorenstein-hilbert-minima/PROOF.md). For $`d\le j`$ its $`h_d`$ is $`B_d(s)`$ because degree $`e-d\ge j`$ maps onto $`R`$, so the pairing detects the entire image $`R_{\le d}`$.

Now let $`n\le b\le F_{i,j}(n)`$. As $`s`$ goes from $`1`$ to $`b`$, the integer $`s-B_i(s)`$ starts at zero, increases at any step by at most one and ends at least at $`b-n`$. Choose $`s`$ giving $`b-n`$. Adding $`b-s`$ separate pure powers to the functional adds $`b-s`$ to each internal entry because the pairing splits into independent blocks. This gives $`h_i=n`$ and $`h_j=b`$. Macaulay growth excludes larger values.

## 2. A family of finite algebras

The shift operators below are related to [Gatto and Santiago’s exterior algebra formulation of Schubert calculus](https://arxiv.org/abs/math/0702759). We give a direct proof of the interpolation property we need.

For $`r\ge1`$, $`1\le a\le j`$ we first construct such an algebra for the full set of monomials of total degree at most $`j`$ in $`r`$ variables with exponent of $`X_r`$ less than $`a`$. Precisely, the kernel in degrees at most $`j`$ will be

```math
 X_r^a\, k[X_1,\ldots,X_r]_{\le j-a}. \tag{10}
```

Put

```math
 V=k[t]/\big(t^a(t-1)^{r+j-a}\big)
```

and let $`T`$ be multiplication by $`t`$. Pair two elements by the coefficient of $`t^{r+j-1}`$ in the reduced representative of their product. The pairing is perfect, since a polynomial of degree $`d`$ can be tested against $`t^{r+j-1-d}`$. The operator $`T`$ is self-adjoint.

On $`W=\bigwedge^r V`$ use the determinant pairing induced by this pairing. It is perfect, as seen using two dual bases. Define operators $`E_1,\ldots,E_r`$ on $`W`$ by

```math
 \bigwedge^r(1+uT)=1+uE_1+\cdots+u^r E_r.
```

They are self-adjoint and commute. Indeed the exterior powers for two independent parameters commute by functoriality and are self-adjoint by the determinant formula. Compare coefficients in the polynomial ring, even over a finite field. In particular $`E_r=\bigwedge^r T`$.

Let $`v=1\wedge t\wedge\cdots\wedge t^{r-1}`$. We claim that

```math
 k[X_1,\ldots,X_r]_{\le j}\longrightarrow W,\qquad
 f\longmapsto f(E_1,\ldots,E_r)v \tag{11}
```

is an isomorphism of vector spaces. Applying $`E_l`$ increments the exponents in any $`l`$ positions and sums the resulting wedges. Throughout at most $`j`$ applications there is no polynomial reduction since the largest possible exponent is $`r-1+j`$. Equal exponents kill a wedge, and the others stay in increasing order. Compare exponent lists lexicographically from the largest end. The leading choice increments the largest $`l`$ positions. It has coefficient one, preserves strict order and is strictly order preserving on the input lists.

Consequently for a monomial $`\prod_l X_l^{c_l}`$ the leading list, read from largest to smallest, is

```math
 \left(r-p+\sum_{l\ge p}c_l\right)_{p=1}^r .
```

These lists distinguish the monomials. Both spaces have dimension $`\binom{r+j}{r}`$, proving (11).

By the Chinese remainder theorem $`V`$ splits as a nilpotent part of dimension $`a`$ and an invertible part of dimension $`r+j-a`$ for $`T`$. Thus

```math
 W=W_0\oplus W_1,\qquad W_0=\ker E_r^a,\qquad W_1=\mathrm{im} E_r^a,
 \qquad \dim W_1=\binom{r+j-a}{r}.
```

Indeed wedges using at least one factor from the nilpotent part are killed by $`E_r^a`$, and the remaining summand is invertible for $`E_r`$. This decomposition is orthogonal by self-adjointness and stable under every $`E_l`$.

Project $`v`$ onto $`W_0`$ along $`W_1`$, obtaining $`v_0`$. Map $`f`$ to $`f(E)v_0`$. Its kernel is an ideal by commutativity, and the map is onto by (11). The quotient is our finite algebra, identified as a vector space with $`W_0`$. The functional $`f\mapsto\langle f(E)v_0,v_0\rangle`$ gives its perfect product pairing, since $`\langle f(E)v_0,g(E)v_0\rangle=\langle (fg)(E)v_0,v_0\rangle`$ and $`W_0`$ is nondegenerate. The kernel of the projected map in (11) contains (10) and has dimension $`\dim W_1`$, exactly the dimension of (10). This proves the claim about the kernel.

## 3. Joining the pieces

We prove the interpolation assertion by induction on $`j`$. Let $`N_d(r)=\binom{r+d-1}d`$ for $`d\ge0`$. Choose $`r`$ largest with $`N_j(r)\le s`$. In the degree $`j`$ colex list on $`r+1`$ variables, write $`H`$ for the last variable. The first $`s`$ monomials consist of

1. all monomials with $`H`$-exponent $`0,\ldots,a-1`$ for some $`1\le a\le j`$,
2. $`H^a`$ times the first $`s'`$ monomials of degree $`j-a`$ on the preceding $`r`$ variables, for $`0\le s'\lt N_{j-a}(r)`$.

Indeed the groups have sizes $`N_{j-l}(r)`$ for exponents $`l=0,\ldots,j`$, and $`s\lt N_j(r+1)`$. If $`j=1`$ or $`a=j`$ the second part is empty. For $`d\le j`$ the degree $`d`$ divisors comprise every degree $`d`$ monomial with $`H`$-exponent below $`a`$, together, if $`d\ge a`$, with $`H^a`$ times the degree $`d-a`$ divisors from the residual list.

Set the first variable equal to one and identify $`H`$ with $`X_r`$. The first part is exactly the collection in §2. Use its algebra as the first factor. If $`s'=0`$ we are done. Otherwise $`j-a\ge1`$ and the residual list admits the inductive construction in at most $`r-1`$ affine variables. Indeed $`s'\lt N_{j-a}(r)`$, so the next choice of the integer in place of $`r`$ is at most $`r-1`$. Use that algebra as a second factor, sending $`X_r`$ to one there and using the first $`r-1`$ variables for the inductive map, with unused variables set to zero.

Take the direct product, with the sum of the two functionals. Its product pairing is perfect. In degree at most $`d\le j`$, the projection onto the first factor has precisely the kernel of multiples $`X_r^a g`$ with $`\deg g\le d-a`$, interpreted as zero for $`d\lt a`$. On the second factor those multiples give exactly the image of polynomials of degree at most $`d-a`$ because $`X_r=1`$. Adding the two ranks counts the divisors just described. At $`d=j`$ it gives surjectivity onto the product. This proves the induction and the theorem.
