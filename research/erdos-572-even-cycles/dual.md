# Restricting the direction variable alone

For the graph with point coordinates $`(x,u,v,z)`$, line coordinates $`(y,s,t,r)`$ and incidence equations

```math
u+s=xy,\qquad v+t=xy^2,\qquad z+r=g_y(x),
```

work over $`F=\mathbb F_q`$, $`q=p^m>3`$ odd. In the [leading digit theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-572-even-cycles/digits.md), we bounded powers of $`x`$ and imposed no condition on $`y`$. Here we give a condition in the other variable alone.

**Theorem.** Suppose in the reduced polynomial $`g_y(x)=\sum_n a_n(y)x^n`$ every coefficient with $`n`$ of base-$`p`$ digit sum at least two has ordinary degree at most $`(q-1)/2`$ in $`y`$. Then the graph contains a simple eight-cycle. In particular this holds with no bound on the powers of $`x`$ if the indicated coefficients have degree at most $`(p-1)/2`$ in prime-field coordinates of $`y`$.

In fact it suffices to bound the single leading coefficient in the sense of the leading digit theorem. The other coefficients can be arbitrary. The original [problem on unrestricted lifts over proper odd extensions](https://doi.org/10.5281/zenodo.25618738) and [Erdős problem 572](https://www.erdosproblems.com/572) remain open.

## Two extractions

Assume there is no eight-cycle. Use $`d=(p-1)/2`$, $`L=(q-1)/2`$ and $`P_i=p^i`$. Discard terms independent of $`y`$. Let $`N`$ maximize digit sum among the remaining exponents of $`x`$, with ties broken by largest ordinary exponent. By the leading digit theorem its digits $`n_i`$ have either one digit at least $`d+2`$ or two digits at least $`d+1`$. Put $`a=a_N`$.

For every $`M\in F`$, nonsquare $`C`$, and $`s\ne0`$, put $`t=C/s`$, $`\tau=-t/(s-t)`$. Scale the directions of the point paths in the leading digit theorem to $`M+Rs,M+Rt`$. For each $`R\ne0`$ the scaled products $`R^2 C`$ are nonsquare, and at $`R=0`$ the translated displacements vanish. As in that proof the quadratic moment $`\mathcal H`$ vanishes. Choose a digit vector $`k_i`$ satisfying

```math
l_i=\max(0,2n_i-p+1)\ \le\ k_i\ \le\ \min(2n_i,p-1).
\tag{1}
```

Write $`K=\sum_i k_i P_i`$. Both $`K`$ and $`2N-K`$ have valid digits with digit sums totaling twice that of $`N`$. Thus the coefficient of $`U^{2N-K}T^K`$ in the moment comes only from two copies of the leading power, split without carries. For the term of $`T`$ exponent $`j>0`$, its list, apart from $`\binom Nj`$, is

```math
\tau^j(a(M+Rs)-a(M+Rt))+a(M+Rt)-a(M).
```

Let $`P=p^h`$ be the largest power of $`p`$ dividing every positive exponent of $`a`$. The polynomial $`[R^P]a(M+R)`$ is nonzero by the digit rule, and there are no positive lower powers of $`R`$. Fix $`M`$ where this coefficient is nonzero, possible since its degree is below $`q`$. The selected moment is a polynomial in $`R`$ of degree at most $`2L=q-1`$ vanishing throughout $`F`$. Its coefficient of $`R^{2P}`$ therefore vanishes. Dividing out the squared nonzero coefficient, this is the same identity with $`a(Y)=Y^P`$.

Apply inverse Frobenius on field values. This replaces $`s^P,t^P`$ by $`s,t`$ and rotates the digits of the exponents of $`\tau`$ by $`-h`$ positions, since $`\tau\ne0`$. The binomial factors are products of digit binomials and are unchanged on rotating all indices together. Relabel the digits $`n_i,k_i,l_i`$ by this same rotation for the rest of the proof. Condition (1) permits all the corresponding choices before rotation.

## The resulting scalar identity

For each choice of $`K`$ define

```math
B(X)=\sum_{j=0}^K b_j X^j
=\prod_i B_{n_i,k_i}(X^{P_i}),\qquad
B_{n,k}(X)=\sum_r\binom nr\binom n{k-r}X^r
```

where each sum uses valid indices only. Write $`b=b_0=b_K`$. The digit expansion describes exactly the products of binomials in the moment. The list for $`j>0`$ now has entries $`(s-t)(\tau^j-\tau)`$ summing to zero under $`s\mapsto-s`$. The list for index zero vanishes identically because there is no constant term in $`T`$.

We have $`B(1)=0`$. Indeed for any digit $`n_i>d`$ we have $`2n_i-p<k_i<p`$, so the corresponding factor $`\binom{2n_i}{k_i}`$ vanishes. Also $`B'(1)=0`$ by coefficient symmetry and odd characteristic. Thus $`B(X)/(1-X)`$ is a polynomial vanishing at one.

Expanding the selected moment and omitting $`j=0,K`$ gives

```math
\begin{aligned}
0&=\sum_{s\ne0}(s-t)^2\sum_{0<j<K} b_j(\tau^j-\tau)(\tau^{K-j}-\tau)\\
 &=2C\sum_{s\ne0}\left(\frac{B(\tau)}{1-\tau}+b(\tau^{K-1}-1)\right).
\end{aligned}
\tag{2}
```

Indeed summing first over $`0\le j\le K`$ inside gives $`-2\tau B(\tau)`$. Subtract the two endpoint terms and use $`(s-t)^2\tau(1-\tau)=-C`$. There is at least one large digit, so $`K\ge2`$.

For $`1\le j\le q-2`$ we have

```math
\sum_{s\ne0}\tau^j=-1+(-1)^j\binom Lj .
\tag{3}
```

Indeed the multiplicity of $`u\ne0,1`$ is $`1-((u-1)/u)^L`$ since $`\tau=1/(1-s^2/C)`$. Expand and sum powers over the field. The only contributing exponent from $`u^{j+L}(u-1)^L`$ is $`q-1`$.

## The smallest split

Take $`k_i=l_i`$ throughout and write $`K_0=\sum l_iP_i`$. For $`n>d`$ and $`l=2n-p+1`$,

```math
B_{n,l}(X)=\binom nl(1-X)^l .
```

Indeed the ratio of successive coefficients is $`-(l-r)/(r+1)`$, since $`n-l+r+1=-(n-r)`$ in the field. Hence $`B(X)=b(1-X)^{K_0}`$ with $`b\ne0`$. Using (3) and the symmetry of $`\tau,1-\tau`$, equation (2) reduces to

```math
1+2\binom L{K_0-1}=0
\tag{4}
```

because $`K_0`$ is even. In particular the binomial must be nonzero. Every digit of $`L`$ is $`d`$. If $`l_0=0`$, the units digit of $`K_0-1`$ is $`p-1`$, impossible. Consequently

```math
2\le l_0\le d+1,\qquad l_i\le d\quad(i>0).
\tag{5}
```

## Varying a single digit

We will increase a single digit $`k_i`$ beyond $`n_i`$ while keeping (1). This gives $`b=0`$. In this case (2) and (3) imply

```math
0=\sum_j b_j(-1)^j\binom{L-1}{j-1}
=-2\sum_j j b_j(-1)^j\binom Lj ,
\tag{6}
```

with the $`j=0`$ summand read as zero. In detail, the polynomial $`B(X)/(1-X)`$ vanishes at zero and one. Its coefficients are partial sums of $`b_j`$, and $`\sum_{r=j}^L(-1)^r\binom Lr=(-1)^j\binom{L-1}{j-1}`$. The last equality uses $`1/L=-2`$ in $`F`$.

By the digit rule the last sum without $`-2`$ is the product over all positions of

```math
F_{n,k}=\sum_r(-1)^r\binom dr\binom nr\binom n{k-r}
```

except that at the units position we use $`F^*_{n,k}`$ with an additional factor $`r`$ in each summand. For the smallest choices $`k=l`$ these factors are $`\binom nl\binom{d+l}{l}`$ at non-units positions, and $`\binom nl\,d\binom{d+l-1}{l-1}`$ at the units position. This follows from the formula for $`B_{n,l}`$ and binomial convolution. They are all nonzero by (5), using $`F_{n,0}=1`$ at a small digit.

If some non-units digit is large, choose it. Otherwise choose the units digit, which must have $`n_0\ge d+2`$ by the leading digit theorem. At the chosen position write $`n=d+r`$, $`r\ge1`$, $`l=2r`$. We show that the relevant factor is nonzero for some $`n<k<p`$. Every such $`k`$ satisfies (1).

Put $`P_n(X)=\sum_j(-1)^j\binom nj\binom dj X^j`$. As functions of the index $`k`$, the factors $`F_{n,k}`$ and $`F^*_{n,k}`$ are the coefficients of

```math
(1+X)^n P_n(X),\qquad (1+X)^n XP_n'(X),
```

respectively. The order of vanishing of $`P_n`$ at $`-1`$ is exactly $`r`$. Indeed the coefficient of $`Z^j`$ in $`P_n(Z-1)`$ is $`(-1)^j\binom nj\binom{n+d-j}{d-j}`$ by convolution. It is zero for $`j<r`$ and nonzero at $`j=r`$. The two displayed polynomials therefore have orders $`n+r`$ and $`n+r-1`$ there, respectively.

For the chosen non-units digit, $`2r\le d`$ and $`r\ge1`$. For the possible units choice, $`2r\le d+1`$ and $`r\ge2`$. In either case the relevant order is strictly between $`n`$ and $`p`$. If all coefficients for $`n<k<p`$ vanished, the polynomial would be $`U(X)+X^p V(X)`$ with both degrees at most $`n`$, since its degree is at most $`n+d`$. As $`X^p=(1+X)^p-1`$, the polynomial $`U-V`$ would vanish at $`-1`$ to order greater than $`n`$, so would be identically zero. But this gives order at least $`p`$, a contradiction.

Taking the resulting $`k`$ at the chosen position and all other digits minimal now makes the product in (6) nonzero. This proves the theorem.
