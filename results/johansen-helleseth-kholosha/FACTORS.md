# Polynomial factors for the reciprocal Artin–Schreier curves

[Gold sum](PROOF.md) · [Periodic blocks](BLOCKS.md) · [Reversal of flags](FLAGS.md) · [Exact tests](check_factors.py) · [Issue 1828](https://github.com/1337isnot1337/solved-conjectures/issues/1828)

## The result

Let $`D_k`$ be the smooth projective model over $`\mathbb F_2`$ of

```math
y^2+y=x^{2^k+1}+x^{-1},\qquad k\ge1.
```

Write $`L_k(T)`$ for its L-polynomial. We prove [Ahmadi, McGuire and Rojas-León, Conjecture 12](https://arxiv.org/pdf/1409.8510v1#page=10) in a form that separates **all divisors** of the index. The requirement that the factors be polynomials matters. Cancellation in a rational product would not suffice.

For $`d\gt1`$ write $`Q=2^d`$, let $`\psi_Q`$ denote the canonical additive character and define two complex matrices on the nonzero elements of $`\mathbb F_Q`$ by

```math
W_d(x,y)=\psi_Q(xy+1/x),\qquad R_d e_x=e_{x^2}.
```

They commute by invariance of the absolute trace. Restrict $`W_d`$ to the eigenspace of $`R_d`$ for any primitive $`d`$-th root of unity. Denote the resulting operator by $`A_d`$.

**Theorem.** The polynomial $`H_d(Z)=\det(I+Z A_d)`$ belongs to $`\mathbb Z[Z]`$ and is independent of the primitive root chosen. For every $`k`$,

```math
L_k(T)=L_1(T)\prod_{\substack{d\mid k\\ d\gt1}}H_d(T^d).
```

Assign each divisor $`d\gt1`$ to any one prime $`p\mid d`$. Multiplying its factor $`H_d(Z^{d/p})`$ into the corresponding polynomial in $`Z`$ gives the exact product over distinct primes requested in Conjecture 12.

## 1. Reduction to one trace identity

Use the [Gold sum](PROOF.md) $`G_n(k)`$. The two poles have odd order, so the point count is $`2^n+1+G_n(k)`$. By the definition of the zeta function,

```math
\log L_k(T)=\sum_{n\ge1}G_n(k)\frac{T^n}{n}.
```

For $`r\ge1`$ and $`0\le a\lt d`$ we will show

```math
\mathop{\mathrm{tr}}(W_d^r R_d^a)
=(-1)^{r-1}G_{dr}(\gcd(a,d))+C_{d,r},
\tag{1}
```

where $`C_{d,r}`$ does not depend on $`a`$. In particular $`\gcd(0,d)=d`$.

To see why this suffices, project to the eigenspace for $`\zeta`$ using $`d^{-1}\sum_a\zeta^{-a}R_d^a`$. The constant disappears. For $`e\mid d`$ the sum of $`\zeta^{-a}`$ over indices with $`\gcd(a,d)=e`$ is $`\mu(d/e)`$, by Möbius inversion on the roots of unity. Thus

```math
(-1)^{r-1}\mathop{\mathrm{tr}}(A_d^r)
 =\frac1d\sum_{e\mid d}\mu(d/e)G_{dr}(e).
```

If $`d\nmid n`$, then $`\sum_{e\mid d}\mu(d/e)G_n(e)=0`$. Indeed some prime occurs with smaller exponent in $`n`$ than in $`d`$. Pair the two possible exponents of this prime in terms of nonzero Möbius weight. They give the same greatest common divisor with $`n`$, so the [full gcd theorem](PROOF.md) cancels the terms. Comparing logarithms now gives

```math
\det(I+T^d A_d)=\prod_{e\mid d}L_e(T)^{\mu(d/e)}.
\tag{2}
```

The left side is a polynomial. The right side is a formal series with integer coefficients since every $`L_e`$ is integral with constant term one. This proves integrality and independence of $`\zeta`$. Multiplicative Möbius inversion gives the theorem.

## 2. Two ways to close a cycle

For $`r=1`$, (1) follows directly by taking the trace and applying the gcd theorem, using the identity automorphism when $`a=0`$. Assume $`r\ge2`$. Set

```math
e=\gcd(a,d),\qquad q=2^e,\qquad n=d/e,\qquad m=nr.
```

Choose $`v`$ inverse to $`a/e`$ modulo $`n`$, taking $`v=1`$ when $`n=1`$, and set $`h=rv`$. Thus $`\gcd(h,m)=r`$. Work over an algebraic closure $`K`$ of $`\mathbb F_q`$, with $`F`$ the $`q`$-power Frobenius on coefficients. For any integer $`s`$ let

```math
S_s=\sum_{\substack{x_i\in K^\times,\ i\bmod m\\ F x_i=x_{i+s}}}
\psi_q\left(\sum_{i\bmod m}(x_i x_{i+1}+1/x_i)\right).
```

The argument is fixed by $`F`$. We have

```math
S_1=G_{dr}(e),\qquad
S_h=\mathop{\mathrm{tr}}(W_d^r R_d^a).
```

For the second equality the first $`r`$ entries are independent nonzero elements of $`\mathbb F_Q`$. Advancing $`r`$ positions applies the $`2^a`$-power map. The other copies of the summands take the trace down to $`\mathbb F_q`$, leaving precisely the matrix product with its last edge going to $`x_0^{2^a}`$.

## 3. Completing the set of cycles by allowing odd blocks

We spell out the auxiliary objects and their weights here. The [block correspondence](BLOCKS.md) proves their classification and the [flag argument](FLAGS.md) supplies the even-period sign.

Partition the labelled cycle of $`m`$ positions into consecutive blocks of odd lengths $`\ell_j`$ summing to $`m`$. The starts are part of the data. A single block of length $`m`$ has a specified start as well. Label each block by a monic odd-power polynomial $`a_j(t)`$ of degree $`\ell_j`$ and attach an edge weight $`b_j\ne0`$ from block $`j`$ to the next block. Require that applying $`F`$ to the labels is rotation by $`s`$ positions, including preservation of the partition by this rotation. Use the period matrix obtained by applying the matrices

```math
\begin{pmatrix}a_j(t)& b_{j-1}\\1&0\end{pmatrix}
```

in the cyclic order of the blocks. Denote its trace by $`P(t)`$ and determinant by $`B`$. These lie over $`\mathbb F_q`$. Write $`N=\sqrt B`$ and $`u_j=[t]a_j`$. A lift is a choice of nonzero $`x_j`$ at the blocks with $`b_j=x_j x_{j+1}`$, satisfying the same Frobenius rule on blocks.

Weight each lifted object by

```math
\psi_q\left([t^{m-2}]P+\sum_j u_j/x_j\right).
\tag{3}
```

Let $`Z_s`$ be the sum of these weights over **all** partitions and labels. If all blocks have length one we get precisely $`S_s`$, since $`a_j=t`$ and the coefficient of $`t^{m-2}`$ is $`\sum b_j`$. This includes $`m=2`$, with its two labelled edges. In particular $`Z_1=S_1`$ since a partition invariant under a generating shift must have every position as a start.

We claim that

```math
Z_h=(-1)^{r-1} Z_1.
\tag{4}
```

### Recovering the lift weights

For odd $`m`$, the number of blocks is odd. Solving the consecutive product equations around that cycle gives a unique lift over $`K`$ by extracting a square root. Uniqueness forces descent. For even $`m`$, a lift over $`K`$ exists exactly when the two alternating products of the $`b_j`$ agree, equivalently $`P(0)=0`$. These assertions follow successively from $`x_{j+1}=b_j/x_j`$. In the even case all lifts are obtained by multiplying the even and odd coordinates by $`\lambda`$ and $`\lambda^{-1}`$ respectively. To find one satisfying descent requires solving a nonzero power equation of exponent $`q-1`$ or $`q+1`$ in $`K^\times`$, according as $`s`$ is even or odd. This is because a shift by $`s`$ positions moves the block indices by the same parity, all lengths being odd. There are respectively $`q-1`$ or $`q+1`$ descended lifts.

For any lift $`\prod x_j=N`$. In the recurrence with coefficients $`a_j,b_{j-1}`$, divide the successive unknowns by scalars with ratios $`x_j`$ from index $`j`$ to $`j+1`$. This makes the matrices

```math
\begin{pmatrix}a_j(t)/x_j&1\\1&0\end{pmatrix}.
```

Their period product is conjugate to the original product divided by $`N`$. At zero each new factor interchanges the two coordinates. Expanding to first order, for odd $`m`$ we obtain $`[t]P/N=\sum_j u_j/x_j`$. For even $`m`$, put

```math
U=\sum_{j\ \mathrm{even}} u_j/x_j,\qquad
V=\sum_{j\ \mathrm{odd}} u_j/x_j .
```

The normalized product has constant term the identity and its linear term has off-diagonal entries $`U,V`$ in some order, with diagonal zero. Expanding to second order in the trace gives

```math
c=[t^2]P/N=UV,
```

since a pair of linear terms contributes exactly for opposite parities. In particular $`U=V=0`$ is equivalent to the original matrix being $`N I`$ modulo $`t^2`$.

### Odd length or even length with an odd shift

By [the block correspondence](BLOCKS.md), for fixed $`P,B`$ the number of unlifted objects is unchanged between shifts whose difference is even modulo $`m`$. The same holds separately for the condition that the matrix is $`NI`$ modulo $`t^2`$. When $`m`$ is odd the lift weight is already determined by $`P,B`$. For $`m`$ even and $`s`$ odd we have $`V=U^q`$ for a descended lift. The values of $`U`$ over all lifts are either all zero or run through a norm fibre. Hence the sum over lifts again depends only on $`P,B`$. This proves (4) when $`r`$ is odd.

### Even length and an even shift

Now $`r`$ and $`h`$ are even. Keep $`P,B`$ fixed with $`P(0)=0`$ and omit the common high-coefficient sign in (3). If $`c\ne0`$, the sum over lifts for an even shift is

```math
K_q(c)=\sum_{u\in\mathbb F_q^\times}\psi_q(u+c/u),
```

since $`U,V`$ lie in $`\mathbb F_q`$ and $`U`$ runs through its nonzero elements. For an odd shift the corresponding norm-fibre sum is $`-K_q(c)`$. Indeed, for each $`a\in\mathbb F_q`$, add the number of elements of norm $`c`$ and trace $`a`$ in the quadratic extension to the number of nonzero $`u\in\mathbb F_q`$ with $`u+c/u=a`$. The sum is two, by splitting $`X^2+aX+c`$ into the irreducible, distinct split and double-root cases. Summing against $`\psi_q(a)`$ proves the sign. By [the flag argument](FLAGS.md), the number of unlifted objects in this case is the same for either shift parity.

If $`c=0`$, an odd shift forces $`U=V=0`$ and each object contributes $`q+1`$. For even shifts the contribution is $`q-1`$ when both vanish, and $`-1`$ when just one vanishes. The [zero-coefficient count](FLAGS.md) proves that these weighted totals are negatives of each other. This establishes (4) in all cases.

## 4. The correction is independent of the twist

It remains to see that $`Z_h-S_h`$ depends only on $`Q,r`$, despite the appearance of $`q,n,h`$ in its definition.

The set of starts is a nonempty subset modulo $`r`$ repeated $`n`$ times, since $`\gcd(h,m)=r`$. Its cyclic gaps on the $`r`$-cycle must be odd. Conversely every such subset gives one permitted partition. Prescribe the lifts $`x_j`$ directly, determining the $`b_j`$. Each orbit of blocks has one free nonzero coordinate over $`\mathbb F_Q`$ and each free polynomial coefficient has one unrestricted coordinate over that field. Sums over each orbit give the trace from $`\mathbb F_Q`$ to $`\mathbb F_q`$.

The top coefficient in (3) is

```math
[t^{m-2}]P=\sum_{\ell_j\ge3}[t^{\ell_j-2}]a_j
+\sum_{\ell_j=\ell_{j+1}=1}x_j x_{j+1}.
```

In the trace expansion, degree loss two can only come from lowering one diagonal term by two or using a two-step excursion past two length-one blocks. For a single block the trace is just its polynomial. If any length is at least five, its displayed coefficient is independent of its linear coefficient. Summing this free variable against the nontrivial additive character gives zero. At length three the two coefficients coincide. Summing the common coefficient gives zero unless $`x_j=1`$, when it gives $`Q`$ per orbit of such blocks.

We are left with partitions into ones and threes with at least one three. Cut the $`r`$-cycle at a three. There are no interaction terms across that cut. Choose one consecutive set of representatives of the block orbits starting there. Every run of $`l`$ consecutive ones contributes

```math
\sum_{x_1,\ldots,x_l\in\mathbb F_Q^\times}
\psi_Q\left(\sum_{i=1}^l 1/x_i+\sum_{i=1}^{l-1}x_i x_{i+1}\right).
```

Empty runs contribute one. Multiplying these factors and the $`Q`$ factors for the threes, then summing over the labelled subsets modulo $`r`$, is independent of $`a`$. By (4),

```math
S_h=(-1)^{r-1}S_1-(Z_h-S_h).
```

This is (1) and proves the theorem.
