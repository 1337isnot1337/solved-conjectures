# Uniform positive upper coefficients of every Boros–Moll Hankel minor

Write $C_n=\binom{2n}{n}$ for $n\ge0$ and $C_n=0$ for negative integers. Set
```math
 B_n(x)=\sum_{a=0}^n\binom{n+a}{a}C_{n-a}x^a .
```
For strictly increasing nonnegative integer lists $I,J$ of length $m\ge1$, let $N=\sum_i I_i+\sum_j J_j$.

**Partial theorem.** The coefficient of $y^{N-k}$ in $\det[B_{i+j}(1+y)]_{i\in I,j\in J}$ is strictly positive whenever $0\le k\le N/(32m+1)$. In particular this gives a number of positive upper layers growing at least linearly in the order, uniformly over all minors, since $N\ge m(m-1)$. The proof controls a complex disk for the normalized determinant. It leaves coefficients further from the top unresolved.

## Normalization and reduction

Set $M_n(h)=h^n B_n(1/h)$ and $D_{I,J}(h)=\det[M_{i+j}(h)]_{i\in I,j\in J}$. Write $E_m=(0,\ldots,m-1)$. We prove
```math
 \sum_{q\ge0}\bigl\lvert [h^q]D_{I,J}(h)\bigr\rvert (32m)^{-q}
 \lt 2D_{I,J}(0). \tag{1}
```
The constant term $D_{I,J}(0)$ is a positive central-binomial minor. Indeed $C_n$ are moments of the image of $d\theta/\pi$ on $[0,\pi]$ under $s=2+2\cos\theta$, and the alternant of any increasing nonnegative exponents equals the Vandermonde times a nonzero Schur polynomial. Apply the determinant integration identity below with this measure. To conclude from (1), note
```math
 [y^{N-k}]\det[B_{i+j}(1+y)]
 =\sum_{q=0}^k\binom{N-q}{k-q}[h^q]D_{I,J}(h).
```
For $N\gt0$ the ratio of the binomial factor to $\binom Nk$ is at most $(k/N)^q$. Under the stated bound on $k$, all nonconstant terms in absolute value sum to less than the positive constant contribution. The case $N=0$ is immediate.

For a linear functional $L$ with $L(s^n)=M_n$, expansion of both determinants gives
```math
 \det[M_{i+j}]_{i\in I,j\in J}
 =\frac{1}{m!} L^{\otimes m}\left(
     \det[s_b^{i}]_{i\in I,1\le b\le m}
     \det[s_b^{j}]_{j\in J,1\le b\le m}\right).
 \tag{2}
```
The formula holds equally for Laurent polynomials if all integer moments are assigned. Factor each alternant as Vandermonde times Schur and expand the product of Schur polynomials by Littlewood–Richardson. Thus every $D_{I,J}$ is a nonnegative integer linear combination of $D_{A,E_m}$ with the same total degree parameter $N$. It suffices to prove (1) with $J=E_m$.

## Two determinant bounds

For a list $A$ of $r$ integers in the indicated order let
```math
 V_r(A)=\det[C_{a+j}]_{a\in A,\ 0\le j\lt r},
 \qquad V_0=1 .
```
It vanishes at repeated entries or if any $a\le -r$. For distinct $a\ge1-r$ we have
```math
 V_r(A)=K_r\prod_{i\lt j}(a_j-a_i)
   \prod_{a\in A}\frac{4^a\Gamma(a+1/2)}{\sqrt\pi\,\Gamma(a+r)},\qquad K_r\gt0.
 \tag{3}
```
Indeed, factoring out the single-row term leaves in column $j$ the polynomial
$`4^j(a+1/2)_j(a+j+1)_{r-1-j}`$, where $(b)_d$ is the rising factorial. This holds also at negative indices by the zero convention. The remaining determinant equals a constant times the Vandermonde, and the constant is positive by applying the identity to $E_r$.

First, for sorted distinct entries $a_i\ge1-r$,
```math
 \sum_i |V_r(A-e_i)|\le (r^2/2)|V_r(A)|.
 \tag{4}
```
Here $e_i$ denotes decreasing the indicated entry by one in $A-e_i$. By (3) the absolute ratio for a decrement is
```math
 \frac{a_i+r-1}{4|a_i-1/2|}
 \prod_{j\ne i}\frac{a_i-1-a_j}{a_i-a_j}.
```
This includes a zero when the row leaves the range or collides. The first fraction is at most $r/2$ for integers in range. The products are nonnegative with sum $r$, as seen from the coefficient of $z^{-1}$ in the partial fractions of
$\prod_j(z-1-a_j)/(z-a_j)$ at infinity. Repeated valid decrements therefore have total absolute weight at most $(r^2/2)^d |V_r(A)|$ after $d$ steps. Any sorted distinct endpoint obtained by decreasing the entries is reached by such steps, by lowering the smallest first and continuing in order.

We also need a bound for **simultaneous** decrements ignoring intermediate collisions. For sorted distinct $A$ and $r\ge1$,
```math
 \sum_{d_i\ge0,\ \sum d_i=d} |V_r(A-(d_i))|
 \le r^{2d}|V_r(A)|.
 \tag{5}
```
Indeed, sort any nonzero endpoint as $b_1\lt\dots\lt b_r$. Then $b_i\le a_i$. The number of assignments giving this endpoint is at most
$\prod_i (1+a_i-b_i)\le2^d$, since after assigning the first $i-1$ rows the number of remaining values at most $a_i$ is $`1+\#\{j\gt i:b_j\le a_i\}`$. Apply (4) to the sorted endpoints.

Second, for sorted distinct **nonnegative** $A$ and $n\in A$,
```math
 \frac{V_{r-1}( (A\setminus\{n\})+1)}{V_r(A)}
 \le (2r-1)r^{2n}.
 \tag{6}
```
The addition of 1 applies to every remaining entry. For $A=E_r$, $n=0$, this is equality. The ratio then equals the top-left inverse entry of the arcsine Gram matrix, hence the sum of squared values at zero of the first $r$ orthonormal polynomials. They are $1$ and $\sqrt2\cos(k\theta)$ for $1\le k\lt r$, giving $2r-1$. By (3) the general ratio divided by this baseline is
```math
 4^{-n}\frac{(r)_n}{(1/2)_n}
 \frac{\prod_{a\ne n}(a+1/2)/|a-n|}{\prod_{j=1}^{r-1}(j+1/2)/j}.
```
The rising-factorial quotient is at most $(2r)^n$. If $b$ entries are below $n$, their factors multiply to at most $\binom nb\le2^n$ by taking them as close to $n$ as possible. The remaining factors divided by the denominator are at most
$\prod_{j=1}^{r-1}(1+n/j)=\binom{r-1+n}{n}\le r^n$, proving (6).

## Missing columns

Let $A$ be distinct sorted row indices, initially nonnegative, of size $m$. Remove $l$ rows with indices in $F$, and $l$ columns with indices in $G\subset E_m$. Call $B=A\setminus F$, $J=E_m\setminus G$, $r=m-l$ and
$d=\sum_{j\in G}j-l(l-1)/2$. For arbitrary nonnegative decrements $b_i$ of the surviving rows write $B'=B-(b_i)$, in the original order. Then
```math
 \left|\det[C_{a+j}]_{a\in B',j\in J}\right|
 \le (m^2)^d \left|V_r(B'+l)\right| .
 \tag{7}
```
The case $r=0$ is immediate. If the left side is nonzero we can sort $B'$ and may assume its entries are at least $1-m$. The alternant with columns $J$ factors as the Vandermonde times
$`\prod s_i^l\,s_\kappa(s_1^{-1},\ldots,s_r^{-1})`$ for a partition $\kappa$ of size $d$. Indeed take the complement of the shape for $J$ inside the $r$ by $l$ rectangle, rotating the missing cells by half a turn. Multiply this last Schur polynomial in reciprocal variables into the alternant for $B'+l$. In the expansion in alternants with sorted integer exponents, the coefficients are nonnegative and dominated individually by those obtained with $(\sum s_i^{-1})^d$ instead of $s_\kappa$. To see this, put $u_i=s_i^{-1}$ and multiply the other alternant by a large common monomial $\prod u_i^T$. Reversing its rows now gives an ordinary alternant in the $u_i$. Use Littlewood–Richardson and the fact that $s_{(1)}^d$ contains every Schur polynomial of degree $d$ in $r$ variables by Pieri. Undo the monomial and row reversal, whose common signs cancel. Multiplying by $\sum s_i^{-1}$ decrements one exponent, summed over the choices, with collisions vanishing. Formula (2) with the Laurent functional $s^a\mapsto C_a$ and repeated use of (4) now give (7). Rows leaving the range below $1-r$ can never return.

For fixed total $D=\sum b_i$, sum (7) using (5), then apply (6) to the removal of the $l$ rows one by one. At the $`a`$th removal starting from zero, the deleted index is its original value plus $a$. This gives
```math
 \sum_{\sum b_i=D}\left|\det[C_{a+j}]_{a\in B',j\in J}\right|
 \le V_m(A)\,m^{2D}\,2^l\,m^{l+2\sum_{n\in F}n+2\sum_{j\in G}j}.
 \tag{8}
```
Here the exponent $l(l-1)$ from the successive row offsets cancels the same quantity in $2d$.

## Expansion of the rows

Put $s=(1+p)^2/p$ and define
```math
 R_q(1/s)=\frac{p^q+1}{2(1+p)^q}.
```
These are polynomials, with $R_0=1,R_1=1/2$ and $R_q(u)=R_{q-1}(u)-u R_{q-2}(u)$. Write $r_{q,b}=[u^b]R_q$. For $2a\ge q$ we have
```math
 [h^q]M_a(h)=C_q\sum_{b\le q/2} r_{q,b} C_{a-b}.
 \tag{9}
```
Indeed the left side is $C_q$ times the constant term in $p$ of $s^a p^q/(1+p)^q$, by the binomial formula. This is a Laurent polynomial when $2a\ge q$, so averaging with its inversion gives the right side. For $2a\lt q$ the true coefficient is zero. Use the right side nonetheless, and add its negative as a correction. Thus a row of index $n$ in the matrix coefficient of $h^q$ is a combination of two kinds of rows.

* Ordinary rows $`[C_{n-b+j}]_j`$ for $`2b\le q`$, each with scalar of absolute value at most $`7^q`$. Indeed $`\sum |r_{q,b}|\le (7/4)^q`$ follows by induction and $C_q\le4^q$.
* Unit rows in position $j$ when $2(n+j)\lt q$, with scalar of absolute value at most $10^q/4$. For $q\ge1$ we have $C_q\le4^q/2$, $4^{n+j}\le 2^{q-1}$ and $\sum_b |r_{q,b}|4^{-b}\le(5/4)^q$ by the same recurrence.

## Majorant

Expand by rows and take absolute values. Divide by $V_m(A)$ and attach weight $(t/m)^q$ to an exponent $q$ in a row. A nonzero term using $l$ unit rows has the distinct omitted rows and columns of (8).

For the ordinary rows write $q_i=2b_i+c_i$. With $D=\sum b_i$ and $c=\sum c_i$, first fix all $c_i$ and sum over the $b_i$ by (8). There are at most $m^c$ distributions of $c$. After using the factor $m^{2D}$ from (8), the net bound from the ordinary rows is $(7t)^{2D+c}$. Summing gives the factor
```math
 \frac1{(1-7t)(1-49t^2)}.
```
Each unit row with exponent $q$ has $1+2n+2j\le q$, absorbing the remaining powers of $m$ in (8). Including the factor 2 per such row, each contributes at most $(10t)^q/2$. The number of possible pairs $(n,j)$ is at most $\binom{\lfloor(q-1)/2\rfloor+2}2$. Counting even ordered lists of such choices and allowing repetitions only enlarges the bound. Their single-choice majorant is
```math
 T(t)=\frac{10t(1+10t)}{2(1-100t^2)^3}.
```
At $t=1/32$ the geometric sum converges and
```math
 \frac1{(1-7t)(1-49t^2)(1-T(t))}\lt 2.
```
This proves (1).
