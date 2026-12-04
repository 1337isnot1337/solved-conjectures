# Short end triples and exact resultants in the six-term residual

Let $`P_n`$ have at most a fixed number $`k`$ of nonzero coefficients, all $`\pm1`$. Suppose irreducible factors $`f_n`$ of degree $`d_n`$ have $`1<M(f_n)\to1`$. Then **the three highest exponents have width $`o(d_n)`$, as do the three lowest**. We omit initial monomials. Noncyclotomic factors require at least three terms.

For a six-term polynomial the previous reduction leaves $`A(T)\pm T^mA^*(T)`$ with a signed trinomial $`A`$ of degree $`D=o(d_n)`$. Such a factor has at most $`2D=o(d_n)`$ conjugates off the unit circle. The reduced trinomial and its reversal have absolute resultant in $`\{1,3,4\}`$ after removing their common power substitution. [Six-term reduction](a-factor-gap-for-six-signed-terms-outside-reciprocal-trinomial-pairs.md).

## The leading pair

Write the three highest exponents as $`N_0,N_0-s,N_0-t`$ and suppress sequence indices. Put $`L=\log M(f)`$ and $`d=\deg f`$. Suppose along a subsequence that $`t/d\ge\delta>0`$. Write $`f(T)=g(T^K)`$ for the maximal dyadic $`K`$ after normalizing the leading sign. For $`f(x)=0`$ put $`y=x^K`$. The degree of $`y`$ is $`e=d/K`$, its conjugate squares are distinct, and its logarithmic measure is $`L`$. Since $`L\to0`$, Northcott's theorem gives $`e\to\infty`$.

Fourier inversion of $`P(\zeta x)=0`$ for $`\zeta^K=1`$ gives a vanishing sum at each exponent residue modulo $`K`$. Take the residue containing $`N_0`$ as a polynomial in $`y`$. If $`K\nmid s`$ its first gap is at least $`t/K`$. At any exterior conjugate of $`y`$ of modulus $`R`$ we then have $`R^{t/K}\le k`$. This bounds $`e\log\mathrm{house}(y)\le(\log k)/\delta`$, contradicting the house–measure inequality. We can thus suppose $`K\mid s`$. Write $`b=s/K`$ and $`U=t/K`$. We have $`U/e\ge\delta`$ and $`b/e\to0`$ from the first gap $`b`$ and the same house–measure inequality. Hence $`b/U\to0`$.

For each conjugate $`y'`$ with $`R=|y'|>1`$ put $`z=y'^b`$. The leading pair and the remaining terms give
```math
         R^{U-b}|z-\lambda|\le k,\qquad
         R^U(1-R^{-b})\le k,\qquad\lambda\in\{-1,1\}.
```
The second bound implies $`U\log R\le\log(C_k U/b)`$ by separating $`b\log R\ge1`$ from its complement and using $`1-e^{-v}\ge v/2`$ for $`0\le v\le1`$. Thus $`1<|z|\le1+o(1)`$ uniformly on the exterior conjugates. For $`j=2,4`$ factoring $`z^j-1`$ at $`z=\lambda`$ gives
```math
                         R^{U-b}|z^j-1|\le C_k .
\tag{1}
```
[House–measure inequality](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md).

## A polynomial with a localized zero

Fix $`0<\tau<1/4`$, write $`s_0=1-\tau`$, and take $`u`$ such that $`s_0^{u+1}\le\tau`$. Define
```math
                      H(Z)=(Z-1)\sum_{j=0}^u s_0^j Z^{u-j}.
```
Its roots are $`1`$ and points of modulus $`s_0`$. By the geometric-sum formula and $`\max_{|Z|=1}|Z-1|/|Z-s_0|=2/(1+s_0)`$, on the unit circle
```math
          |H(Z)|\le(1+\tau)\frac2{1+s_0}\le1+3\tau,
             \qquad |H(Z)/(Z-1)|\le1/\tau .
```
Both bounds extend to the closed disk and hold with an additive $`o(1)`$ on $`|Z|\le1+o(1)`$ at fixed $`\tau`$.

Set $`n=\lfloor(U-b)/(4b)\rfloor`$ and
```math
            P_0(W)=W^n H(W),\qquad P_1(W)=P_0(W^b),\qquad
            J=\deg P_1=b(n+u+1).
```
Then $`n\to\infty`$ and $`J/U\to1/4`$. Apply the polynomial cut-tree construction to $`P_1`$ and the marked points $`y'^2,y'^4`$. The normalized branch $`P_1^{1/J}`$ maps the two sides of each of at most $`2b(u+1)`$ arcs into radial segments. The resulting radial tree has the same capacity as a compact set containing all marked points and zero, with simply connected exterior. Its capacity is at least one by the integral-series criterion for distinct conjugate squares. [Cut-tree construction](a-factorwise-mahler-gap-for-every-fixed-curve-section.md#a-cut-tree-for-a-finite-set-of-points-in-the-disk). [Dimitrov, Section 5](https://arxiv.org/abs/1912.12545).

For sufficiently large $`n`$ at fixed $`\tau`$ all auxiliary segments can be taken with length at most one. Their lengths need only cover the $`J`$th roots of the moduli of the critical values of $`P_1`$. Its nonzero critical values come from $`P_0`$. Every nonzero critical point $`c`$ of $`P_0`$ satisfies $`nH(c)+cH'(c)=0`$ and $`|c|\le1`$ by Gauss–Lucas. Thus $`|c^nH(c)|\le \sup_{|W|\le1}|H'(W)|/n\to0`$. There are $`O_\tau(b)=o(e)`$ auxiliary segments, all with zero positive log length.

For each remaining endpoint the log length is
```math
       J^{-1}\log|P_1(y'^j)|=J^{-1}\log\big(R^{jb n}|H(z^j)|\big),
                                 \qquad j=2,4 .
```
A point already on the cut tree requires no such endpoint. By (1) and $`jb n\le U-b`$, the expression inside the logarithm is at most $`C_k(1/\tau+o(1))`$ on exterior conjugates. On $`R\le1`$ it is at most $`1+3\tau`$. Thus the largest positive log length is at most $`J^{-1}\log(C'_k/\tau)`$ for sufficiently large sequence indices. A second upper bound for each positive log length is $`j\log^+R+J^{-1}\log(1+3\tau+o(1))`$, using the uniform sup norm of $`H`$. If $`S_1,S_2`$ are the sums of the positive log lengths and their squares, respectively, then $`J/e\ge\delta/5`$ eventually gives
```math
    \limsup S_1\le30\tau/\delta,\qquad
    \limsup eS_2\le(150/\delta^2)\tau\log(C'_k/\tau).
```
Indeed there are at most $`2e`$ marked endpoints, the terms $`j\log^+R`$ sum to at most $`6L\to0`$, and $`S_2`$ is at most $`S_1`$ times the largest positive log length.

Use the disk-and-slit inequality at radius $`\exp(-1/e)`$. The tree has capacity at least one and at most $`2e+o(e)`$ segments. Expanding gives
```math
                        1\le\frac12+o(1)+\frac{S_1}{2}+\frac{eS_2}{4}.
```
Taking the limit superior at fixed $`\tau`$ and then letting $`\tau\downarrow0`$ contradicts this inequality. This proves $`t/d\to0`$. Reversing the input and its factor gives the corresponding assertion for the bottom triple. [Disk-and-slit inequality (1)](a-quadratic-lehmer-bound-from-the-capacity-of-a-disk-and-radial-slits.md#filling-a-radial-tree-by-a-disk).

In the six-term residual the upper trinomial $`B=\pm A^*`$ has at most $`D`$ exterior zeros. After canceling the common cyclotomics, Rouché on the unit circle bounds the exterior zeros of $`r A+T^m B`$ by $`D`$ for $`0<r<1`$. The upper bound persists at $`r=1`$ by continuity. Reciprocal symmetry bounds the total off-circle count by $`2D`$, including multiplicities. [Cancellation and root count](a-factor-gap-for-six-signed-terms-outside-reciprocal-trinomial-pairs.md#the-dominant-trinomial-in-the-reciprocal-case).

## The exact trinomial resultant

Write $`A(T)=A_0(T^h)`$ with $`A_0(Z)=1+cZ^a+\epsilon Z^b`$, $`0<a<b`$, $`\gcd(a,b)=1`$ and signs $`c,\epsilon`$. Assume $`A_0^*\ne\pm A_0`$ and remove the monic gcd $`\Psi=\gcd(A_0,A_0^*)`$. For $`A_1=A_0/\Psi`$ and $`B_1=A_0^*/\Psi`$ the following table gives the absolute resultant. Write $`q=|b-2a|`$ and $`s=c^q\epsilon^a`$.

| Condition | Absolute resultant |
| --- | ---: |
| $`q=0`$ | 4 |
| $`q>0,\ 3\mid q,\ s=-1`$ | 4 |
| $`q>0,\ 3\nmid q,\ s=1`$ | 3 |
| All remaining cases | 1 |

For $`q=0`$ one has $`(a,b)=(1,2)`$ and $`\epsilon=-1`$ by nonreciprocity. The difference $`A_0-\epsilon A_0^*=2cZ`$ proves the result.

For $`q>0`$ this difference is a signed monomial times $`V=Z^q-\epsilon`$. On the roots $`\xi`$ of $`V`$ one has $`A_0(\xi)=1+c\xi^a+\xi^{2a}=\Phi_3(c\xi^a)`$. Since $`\gcd(a,q)=1`$, the map $`\xi\mapsto c\xi^a`$ bijects the roots of $`V`$ with the roots of $`Y^q=s`$. The uncanceled absolute resultant is thus
```math
                 \left|\prod_{\omega^2+\omega+1=0}(\omega^q-s)\right|.
```
This has the displayed values unless it is zero, which occurs for $`3\mid q`$ and $`s=1`$. Then there are exactly two shared roots, both simple in $`V`$. Each has order dividing $`6`$ because its $`2q`$th and $`6a`$th powers are one and $`\gcd(a,q)=1`$. Neither is $`\pm1`$. Complex conjugacy gives $`\Psi(Z)=\Phi_3(\kappa Z)`$ for one sign $`\kappa`$, with $`\kappa^q=\epsilon`$. In this case the absolute resultant after cancellation is that of $`A_1`$ and $`V/\Psi`$, since their difference relation with $`B_1`$ involves only a signed monomial and $`|A_1(0)|=1`$. Evaluate this last resultant at the roots of $`V/\Psi`$. In the numerator we get the product of $`|\Phi_3(c\xi^a)|`$, and in the denominator the product of $`|\Phi_3(\kappa\xi)|`$. Both arguments biject those roots with the $`q`$th roots of unity other than the primitive cube roots. The quotient is one.

Consequently the absolute resultant of $`A_1(T^h)\pm T^mB_1(T^h)`$ with $`B_1(T^h)`$ equals $`|\mathrm{Res}(A_1,B_1)|^h`$, by evaluating at the roots of the upper trinomial after cancellation. For any irreducible factor with root $`x`$, the nonzero integer $`|N_{\mathbb Q(x)/\mathbb Q} B_1(x^h)|`$ divides this global resultant. All such norms have prime divisors only over $`2,3`$. Summed over the factors with multiplicity, their logarithms are at most $`h\log4`$.
