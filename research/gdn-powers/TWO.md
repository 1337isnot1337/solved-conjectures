# Cycles omitting at most two vertices

OpenAI Codex and Cinna Davis · 27 December 2026 · [Question 4.7](https://github.com/1337isnot1337/solved-conjectures/issues/1587)

**Theorem.** Let $A$ be an entrywise nonnegative matrix of order $n\ge6$ with real nonnegative spectrum. Suppose every simple directed cycle other than a loop has length at least $g=n-2$. Then
```math
                         A^{2n-3}(A+uI)^{-1}\ge0
                         \qquad (u>0)
```
entrywise. Thus the sharp conventional power threshold on the diagonalizable matrices in this class is $2n-4$, by the beta integral and the lower-bound examples in the [cycle test](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/gdn-powers/README.md).

The test there can fail with two omitted vertices. Here we keep the quadratic numerators, comparing the full determinant with the product of its diagonal factors. The comparison first changes a coefficient in degree $g$ in the reciprocal variable. We will need the terms on either side of this degree.

## Notation and the path reduction

Keep the notation $V,p,p_B,b_B,\lambda_i,d_i$ of the cycle test. Write $d$ for the list of all diagonals and $d_B$ for its restriction to $B$. For a list $X$ of nonnegative numbers let $e_j(X), h_j(X)$ denote its elementary and complete homogeneous symmetric polynomials. Write
```math
   E_X(z)=\prod_{x\in X}(1+xz),\qquad E=E_\lambda,\qquad D=E_d.
```
Juxtaposed lists inside parentheses are concatenated, with multiplicities.

Since $2g>n$, there are no disjoint cycles. Thus
```math
   H(x)=b_V(x)-p(x)=\sum_C w(C)b_{V\setminus C}(x)=a x^2-bx+c,
```
where a cycle in a set operation stands for its vertex set. In particular $a$ is the sum of the weights of the $g$-cycles. Write $w$ for the sum for the $n$-cycles. Comparing coefficients gives
```math
 \begin{aligned}
  D(z)-E(z)&=(-z)^g(a+bz+cz^2), & e_j(d)&=e_j(\lambda)\quad (j\lt g),\\
  b&\le a e_1(d), & c&\le a e_2(d)+w.                       \tag{1}
 \end{aligned}
```
Indeed, cycles of length $n-1$ contribute nonpositively to both $b$ and $c$.

Set $m=2n-3$, $z=1/u$. For a rational function $R$ with poles among the eigenvalues and diagonals, let
```math
      J(R)=\frac{1}{2\pi i}\int_\Gamma \frac{x^m R(x)}{1+zx}\,dx,
```
enclosing these nodes and excluding $-1/z$. We check the path formula one path at a time, with vertex set $S$ and $s=|S|$. This normalization multiplies the integral in the cycle test by $u>0$. If $s\ge n-1$, the complement has size at most one and the test applies. Otherwise,
```math
 \begin{aligned}
  G_S &= b_S p_{V\setminus S}-p=\sum_{C\cap S\ne\varnothing} w(C)b_{V\setminus C},\\
  J(p_{V\setminus S}/p)
   &=J(1/b_S)+\sum_{C\cap S\ne\varnothing}w(C) J_C,\qquad
  J_C=J\left(\frac{b_{V\setminus C}}{p b_S}\right).           \tag{2}
 \end{aligned}
```
The first term is nonnegative by divided differences. So are the $J_C$ for cycles of length at least $n-1$, since the numerator is $1$ or $x-d_i$ and $n+s\le m+1$.

## A comparison formula

For $k\ge1$ define
```math
    Q_k(X;z)=E_X(z)\sum_{j\ge0}(-z)^j h_{k+j}(X).
```
Read the identity at zero as a power series. The result is a polynomial with nonnegative coefficients. Indeed, a monomial of total degree $k+r$ in the entries of $X$, involving $l$ distinct positions, has coefficient in $[z^r]Q_k$ equal to
```math
        \sum_{j=0}^r(-1)^j\binom l{r-j}=\binom{l-1}r.
```
In particular $Q_k(X;z)\ge h_k(X)$ for positive $z$.

Fix a $g$-cycle $C$ meeting $S$. Put $W=(d_C,d_S)$, $k=n-s$ and
```math
       T(z)=\frac{a+bz+cz^2}{E(z)E_W(z)}.
```
Then
```math
 J_C=\frac{Q_k(W;z)}{E_W(z)}
       +\begin{cases}
          (-z)^{g-k}T(z), & k\le g,\\
          (a-T(z))/z, & k=g+1.
         \end{cases}                                         \tag{3}
```
To see this, expand $(1+zx)^{-1}$ on the contour for small $z$. In the $j$th term the integral against $x^{m+j}$ extracts the coefficient of $x^{-1}$ at infinity. As $b_{V\setminus C}$ has degree two, the resulting series is $\sum_{j\ge0}(-z)^j r_{k+j}$, where
```math
     \sum_{i\ge0}(-z)^i r_i
       =\frac{E_{d_{V\setminus C}}(z)}{E(z) E_{d_S}(z)}
       =\frac{D(z)}{E(z)E_W(z)}
       =\frac1{E_W(z)}+(-z)^g T(z).
```
Removing the first $k$ terms gives (3). Rational identity extends it to all positive $z$. For an $n$-cycle the same extraction with numerator one gives
```math
                 J_C=\frac{Q_{g-s}((\lambda,d_S);z)}
                                 {E(z)E_{d_S}(z)}                   \tag{4}
```
when $s\lt g$.

## Single vertices

Here $k=g+1$. By (1) and the positivity of the coefficients of $E E_W$,
```math
    a E E_W\ge a+bz+(c-w)z^2 .
```
Thus for each $g$-cycle in (2), equation (3) gives $J_C\ge -wz/(E E_W)\ge -wz/(E E_{d_S})$. After multiplication by the cycle weights this costs at most $awz/(E E_{d_S})$.

The $n$-cycles pay this amount. Indeed,
```math
 a\le\max(e_g(d),e_g(\lambda))\le\frac{e_1(\lambda)e_{g-1}(\lambda)}g
                    \le [z]Q_{g-1}((\lambda,d_S);z).
```
The middle bound uses (1) and $g e_g\le e_1 e_{g-1}$. For the last bound, monomials of $e_1 e_{g-1}$ have either $g$ distinct positions and coefficient $g$, or $g-1$ distinct positions and coefficient one. In the coefficient of $z$ their respective coefficients are $g-1$ and $g-2$. Apply (4) and sum over the $n$-cycles.

## At least two vertices

Assume $2\le s\le n-2$. If $G_S$ is admissible in the cycle test, (2) is already nonnegative. Otherwise, writing $G_S=a' x^2-b'x+c'$, we have
```math
     a'>0,\qquad b'>a'(\lambda_1+\lambda_2),\qquad
     c'\ge b'\lambda_1-a'\lambda_1^2 .
```
Indeed the value at $\lambda_1$ is nonnegative by the cycle sum, and a polynomial with $a'=0$ in that sum is admissible. The displayed strict inequality is precisely negativity of the linear Newton coefficient. Also $b'\le a' e_1(d)$, so $\lambda_2>0$. In particular $G_S(-u)>0$. If $s=2$, the cycles missing $S$ contribute only nonnegative multiples of $b_S(-u)$ to $H(-u)$. For $s\ge3$, $G_S=H$. Therefore $T(z)\ge0$ in either case. By (3) this suffices for even $s$ since $g-k=s-2$.

It remains to consider odd $s\ge3$. Now $G_S=H$, and $2\le k\le g-1$. Set $r=g-k=s-2$. By (3) it is enough to show
```math
      a\le e_r(\lambda)h_k(W),\quad
      b\le e_{r+1}(\lambda)h_k(W),\quad
      c\le e_{r+2}(\lambda)h_k(W).                              \tag{5}
```
We have $c\ge a\lambda_1\lambda_2>0$ and
```math
    b\le c/\lambda_1+a\lambda_1\le c(1/\lambda_1+1/\lambda_2).
                                                                    \tag{6}
```
Use (1) in degree $n$ to distinguish two cases.

**Even $n$.** Then $c\le e_n(d)$. Let $v_1,v_2$ be the two largest diagonal entries and $Y$ the list of the other $g$. Write $P$ for the product of $Y$. Since $v_1v_2\le e_2(d)=e_2(\lambda)\le\binom n2\lambda_1\lambda_2$,
```math
    a\le\binom n2 P,\qquad b\le a(v_1+v_2),\qquad c\le P v_1v_2.
```
The middle inequality follows from the cycle sum. Here $k$ is odd, so $k\ge3$ and $e_{r+i}(\lambda)=e_{r+i}(d)$ for $i=0,1,2$. Also $h_k(W)\ge h_k(Y)$. The arithmetic-geometric mean inequality on the two monomial sums gives
```math
    e_r(Y)h_k(Y)\ge \binom gk\binom{g+k-1}{k}P
     \ge g^2 P\ge\binom n2 P.
```
For the last two bounds use $1\le k\le g-1$ and $g\ge4$. Selecting zero, one or both of $v_1,v_2$ in $e_{r+i}(d)$ now proves (5).

**Odd $n$.** Then $c\le e_n(\lambda)$. Write $Y=(\lambda_3,\ldots,\lambda_n)$ and $P$ for its product. By (6),
```math
      a\le P,\qquad b\le(\lambda_1+\lambda_2)P,\qquad
      c\le \lambda_1\lambda_2 P.
```
Here $P>0$. Put $l=e_1(Y)$, $t=e_1(d_C)$. Removing any two entries from $\lambda$ leaves sum at least $l$, and every triple of diagonals includes one in $C$. Consequently
```math
       l e_2(\lambda)\le3 e_3(\lambda)=3e_3(d)\le3t e_2(d).
```
Thus $l\le3t$. The arithmetic-geometric mean bound on the monomials of $e_r(Y)$ gives $e_r(Y)\ge \binom gk P^{r/g}$. Also
```math
      h_k(W)\ge h_k(d_C)\ge\binom{g+k-1}k(t/g)^k.
```
For this last inequality, replacing two variables by their mean decreases $h_k$ weakly. Indeed their two factors in the generating function have denominator $1-(x+y)z+xy z^2$, and the difference of the two reciprocal products is $( (x-y)^2 z^2/4 )$ times the product of both reciprocal products. Repeated averaging of the largest and smallest variables converges to the constant list, since each step decreases the sum of squared deviations by half the square of the range.

Since $P^{1/g}\le l/g\le 3t/g$, we obtain
```math
       e_r(Y) h_k(W)\ge \binom gk\binom{g+k-1}k 3^{-k}P\ge P.
```
Indeed $g\ge k+1$ gives a product of binomial coefficients at least $(k+1)\binom{2k}k\ge3^k$, the latter by induction. Selecting zero, one or both of $\lambda_1,\lambda_2$ in $e_{r+i}(\lambda)$ proves (5) also in this case. This finishes the path comparison and the proof.
