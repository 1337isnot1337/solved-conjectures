# One rational value at several places

This is a deduction from Costa Lambrinoudis's written determinant estimates. Those estimates are external inputs. The argument below adds the local calculation at finite primes and the sign check at negative real arguments. Erdős #1049 still asks for irrationality at the positive real place alone. [Source manuscript, pinned revision](https://github.com/clambro/lambert-nonquadraticity/blob/008e3136a95e1e1ea605837ca9742b8613b2034a/Nonquadraticity_of_Lambert_Series_Values.tex)

Write $`z=\pm b/a`$, where $`a>b\ge1`$ are coprime integers, and $`U=1/z`$. At the real place and at each prime $`p\mid b`$, the series $`F_v(z)=\sum_{n\ge1}\tau(n)z^n`$ converges in the corresponding completion. Give the real place weight $`\log(a/b)`$ and each such prime weight $`v_p(b)\log p`$. The weights add up to $`\log a`$.

**Proposition.** For any rational number $`y`$, the total weight of places where $`F_v(z)=y`$ is at most $`\lambda\log a`$, with
```math
\lambda=\frac{42963+428220/\pi^2}{202140}=0.4271829289\ldots.
```
In particular, at a single place of weight strictly greater than this bound the Lambert value is irrational. This gives the signed real-base height region $`\log b/\log a<1-\lambda`$. For $`z=2/3`$, the weight of the prime 2 qualifies and the real weight falls short. Thus the deduction at $`2/3`$ concerns the 2-adic series. Earlier work of Matala-Aho and Väänänen already gives single-place criteria in terms of height and absolute value and also gives irrationality measures. The proposition is a simultaneous-place deduction from a different estimate. [Matala-Aho and Väänänen, Theorem 1](https://doi.org/10.1017/S000497270003197X)

## Local calculation

Use the source's $`h=60N`$, $`k=3N`$, $`J=\sum_{j=k}^{k+h-1}j`$, $`G=kJ`$ and its normalized determinant $`Q_N(U,X)=U^{-G}\Delta_{h,k}(U,X)`$. To avoid conflict with $`J`$, call the source's monic clearing polynomial $`D_N`$ and its degree $`d_N`$. Its input estimates give $`P_N=D_NQ_N\in\mathbb Z[U,X]`$, degree at most $`d_N`$ in $`U`$ and at most $`h`$ in $`X`$, and $`d_N/N^3\to C=42963+428220/\pi^2`$. The source's disk bound gives $`\log|P_N(U,y)|\le(C\log|U|+o(1))N^3`$ for fixed real $`|U|>1`$ and bounded $`y`$, with $`\log 0=-\infty`$.

A formal identity gives finer information on the Lambert specialization:
```math
Q_N(1/z,F(z))\in z^T(1+z\mathbb Z[[z]]),\qquad
T=G+hJ+\sum_{i=1}^{h}(k+1+2(h-i))i .
```
Indeed the source's moment representation evaluated at $`X=F(z)`$ has nodes $`z^v`$ for $`v\ge1`$ and weights
```math
z^{J+(k+1)v}\prod_{j=k}^{k+h-1}(1-z^{j+v})^{-1}.
```
The identity follows first for positive real $`z`$ by summation and hence as formal series at zero. Cauchy–Binet expresses the determinant as the sum over $`1\le v_1<\cdots<v_h`$ of the weight products times the squared Vandermonde in the nodes. This infinite expansion is also coefficientwise finite: the exponent of the first monomial contributed by a tuple, including the normalization, is
```math
G+hJ+\sum_{i=1}^{h}(k+1+2(h-i))v_i.
```
The remaining factor is a product of squared factors $`1-z^{v_j-v_i}`$ and inverses of factors $`1-z^{j+v_i}`$, each with constant term one and integer coefficients. The unique minimizing tuple is $`v_i=i`$. Its coefficient is one. This $`T`$ is the source's analytic exponent, with $`T/N^3\to S=202140`$.

Since $`D_N`$ is monic, $`z^{d_N}D_N(1/z)`$ has constant term one and integer coefficients. Therefore at each $`p\mid b`$, with $`r=v_p(b)`$,
```math
v_p\bigl(P_N(U,F_p(z))\bigr)=r(T-d_N).
```
Evaluation is legitimate since the integral formal unit converges for $`|z|_p<1`$. In particular this evaluation never vanishes.

For the real specialization use the infinite Cauchy–Binet expansion again. For $`z>0`$ the source proves positivity and the bound $`\log|Q_N(1/z,F(z))|=-T\log|U|+O_z(h)`$. For $`z<0`$ take odd $`N`$, so $`k`$ is odd. Then $`k+1`$ is even, and after the common power $`z^{G+hJ}`$ all weights have positive sign. The squared Vandermondes are positive. This gives nonvanishing. To compare the absolute sum to that at $`\rho=|z|`$, every inverse factor satisfies $`1/|1-z^d|\le1/(1-\rho^d)`$. For a given tuple the increase in the squared Vandermonde factors is at most
```math
\left(\prod_{d\ge1}\frac{1+\rho^d}{1-\rho^d}\right)^{2h}.
```
Indeed for each fixed lower node index the positive gaps to higher nodes are distinct. The infinite product converges. Thus the signed real specialization also has $`\log|Q_N|\le-T\log|U|+O_\rho(h)`$ on that odd subsequence. The source bounds the difference between $`\log|D_N(U)|`$ and $`d_N\log|U|`$ by $`o(N^3)`$ for fixed $`|U|>1`$, using its cyclotomic factorization. The resulting saving at a matching real place is $`T\log|U|+o(N^3)`$ relative to the degree bound.

## Summing the local inequalities

If the set of matching places is empty the assertion holds. Otherwise, along odd $`N`$, the rational number $`P_N(U,y)`$ is nonzero by any one matching place. At any finite place, integrality of the polynomial gives
```math
\log|P_N(U,y)|_p\le d_N\log\max(1,|U|_p)+h\log\max(1,|y|_p).
```
The second terms sum to $`O_y(N)`$. At a matching finite prime the exact valuation improves the first bound by $`T\,v_p(b)\log p`$. At the real place use the disk bound or the improved specialization estimate. Apply the product formula to the nonzero rational number, divide by $`N^3`$ and pass to the limit. The result is $`0\le C\log a-S\sum_{v:\,F_v(z)=y}w_v`$, as asserted.

For a hypothetical rational positive real value the proposition bounds the product of the prime powers at which its rational value can also agree with the local series. Equivalently the product of the remaining prime powers in $`b`$ must be at least $`a^{1-\lambda}`$. No identity forcing agreement at these primes is presently available.

The [exact arithmetic check](check_local_unit.py) forms truncated moment matrices modulo prime powers and computes their determinants by the permutation formula. It verifies the predicted first nonzero digit for 128 signed examples with one to four moments, independently of the Vandermonde expansion used in the proof.
