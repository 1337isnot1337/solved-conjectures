# A quarter-density theorem for odd Möbius ladders

**Theorem.** Let $W$ be a nonnegative kernel on the product of
two probability spaces, with row and column means one and
$`W\le4`$ almost everywhere. Let $H_k$ have rows and columns
indexed cyclically modulo $k$, row $i$ adjacent to columns
$`i-1,i,i+1`$. Then for every odd $`k\ge5`$,

```math
 t(H_k,W)\ \ge\ 1 ,
```

strictly unless $W=1$ almost everywhere. Here $t$ is the expectation
of the product over edges, with all vertex labels sampled independently.

Thus every biregular bipartite host of density $`p\ge1/4`$ satisfies
Sidorenko's inequality for these ladders, by dividing its adjacency
matrix by $p$. This includes all subsets of this density in
[Green's Problem 12](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=9),
using $`W(a,b)=1_A(a+b)/p`$, $k=5$, and a cyclic shift of the columns.
The unrestricted problem remains open.

[Peng and Wu, Theorem 4.4](https://doi.org/10.5281/zenodo.25032663)
give the conclusions for $`W\le13/5`$ from length five, $`W\le3`$
from length seven, and $`W\le4`$ from length 25. We use their
transfer representation, swap decomposition and rectangle positivity.
We introduce a joint estimate on the two negative blocks at small
fourth spectral moment. Above the cutoff, a quadratic test against
their positive operator retains the varying local degree inside
the trace. This controls the fifth trace without replacing that
degree by its maximum. The [audit](QUARTER-CHECKS.md) gives exact
scalar checks and details of the scope.

## 1. Setup and two uses of rectangle positivity

Work first on finite probability spaces. A rung $i=(a,b)$ has law
$`d\pi=W\,d\mu\,d\nu`$. On $`L^2(\pi)`$ let

```math
 T((a,b),(c,d))=W(a,d)W(c,b),\qquad h=T1,\quad D=M_h .
```

Here $D$ is the operator of multiplication by $h$. Write $T^j(i,i)$
for a diagonal kernel value relative to $`\pi`$, so the trace
integrates those values. Expanding around the cycle of rungs gives
$`t(H_k,W)=\mathop{\mathrm{tr}} T^k`$.

Let $`s_i`$ be the singular values of $`G=W-1`$ as a kernel from
columns to rows with the original probability measures. Put

```math
 x=\sum_i s_i^4,\qquad y=1+x=\mathbb E_\pi h,\qquad
 m_j=\mathbb E_\pi h^j .
```

The equality for $y$ follows by expanding a four-cycle. Every
$`s_i\le1`$ by the conditional expectation contraction for $W$,
and $`\sum s_i^2=\int G^2\le3`$. Write $`\rho`$ for the largest
eigenvalue of $T$ and $`-n_j`$ for its negative eigenvalues.
Nonnegativity of the kernel gives $`n_j\le\rho`$ by testing
absolute values. Also $`\rho\ge y`$ and $`\rho^2\ge m_2`$.
If for $l=5$ or 7 we prove $`\rho^l-\sum_j n_j^l\ge1`$, it
follows for every odd $`k\ge l`$ by multiplying by $`\rho^{k-l}`$.

We use $`S=T+D/3\succeq0`$ from Peng and Wu, Theorem 3.1.
For clarity, in the unnormalized law on a rectangle weighted by all
four $W$'s, put a real test function on each of the four corners.
Let $M$ be its mean square, $O$ the product integral at opposite
corners, and $R,C$ the product integrals along rows and columns.
Integrating the squared alternating sum gives $`M+O\ge R+C`$.
Holding the two rows fixed makes the columns independent with the
same weight, giving $`R\ge|O|`$ by twice the product bound.
Similarly $`C\ge|O|`$, whence $`M+3O\ge0`$.

In particular a unit negative eigenvector $v_j$ satisfies
$`3n_j\le\langle v_j,Dv_j\rangle`$. We also have

```math
 \langle h,Th\rangle
 \ \ge\ \frac43\frac{m_2^2}{y}-\frac13m_3.
 \tag{1}
```

Indeed apply Cauchy in the form $S$ to $h,1$, using $`S1=4h/3`$.

## 2. A common small-moment estimate

Suppose $`x\le x_0=141/5000`$. Take real orthonormal singular
systems $u_i,v_i$ for the nonzero modes of $G$, and adjoin
$`s_0=1`$ and $`u_0=v_0=1`$ for the separate constant mode of $W$.
Write

```math
 q_{ij}(a,b)=\frac{u_i(a)v_j(b)-u_j(a)v_i(b)}{\sqrt2},
 \qquad 0\le i\lt j .
```

These functions are orthonormal in product law. In rung law,
discarding the positive part of the swap expansion gives

```math
 -T\ \preceq\ \sum_{i\lt j}s_i s_j q_{ij} q_{ij}^* .
```

Indeed expanding the two entries of $W$ in the kernel pairs each
cross product with its transpose, and the difference of the symmetric
and antisymmetric rank-one terms is that pair. The diagonal terms
are positive. The functions $`q_{0i}`$ are orthogonal in rung law,
with squared norm $`1-s_i`$, by the singular equations and the two
marginals. Denote their normalizations by $e_i$. No nonconstant
$s_i$ here can equal one.

For a unit vector $v$ in rung law, put
$`p_i=|\langle e_i,v\rangle|^2`$ and
$`w_{ij}=|\langle q_{ij},v\rangle|^2`$ for $`0\lt i\lt j`$.
The joint constraint is

```math
 \sum_{i\gt0}(1-s_i)p_i+\sum_{0\lt i\lt j}w_{ij}\le4 .
```

This is Bessel's inequality applied to $Wv$ in product law, using
$`W^2\le4W`$. Add an auxiliary index with mass
$`1-\sum p_i`$, first-block coefficient zero, and squared norm
parameter zero. For real indices set
$`a_i=s_i(1-s_i)`$ and $`D_i=4-(1-s_i)=3+s_i`$.
Use $`a_i=0,D_i=4`$ at the auxiliary index.
Then $`\sum w_{ij}\le\sum_i D_i p_i`$.

Fix $`b=109/20`$. The nonnegative weights
$`p_i(1-D_i/b)`$ and $`w_{ij}/b`$ now sum to at most one.
For $v$ a negative eigenvector of magnitude $n$, applying Jensen
with any missing mass at zero gives

```math
 n^5\le
 \sum_i p_i\frac{a_i^5}{(1-D_i/b)^4}
 +b^4\sum_{0\lt i\lt j}w_{ij}s_i^5s_j^5 .
```

Summing over an orthonormal family of all negative eigenvectors
costs at most one per real $p_i$, and at most
$`\|q_{ij}\|_\pi^2\le4`$ per $w_{ij}$. Using
$`2s_i s_j\le s_i^2+s_j^2`$ on the second sum gives

```math
 \sum_j n_j^5
 \le \sum_{i\gt0} s_i^4
 \left[
    \frac{s_i(1-s_i)^5}{(1-(3+s_i)/b)^4}
    +2b^4 s_i^2(x-s_i^4)
 \right]
 \ \le\ x(5+10x).
 \tag{2}
```

For the last inequality the bracket with $s_i=s$ is at most
$`5+10x`$ on $`0\le s\le1`$.
Here is a short polynomial certificate. Subtract the bracket
from $`5+10x`$ and multiply by $`(b-3-s)^4`$. The result is
affine in $x$, so use just $0,x_0$. At each endpoint substitute
$`s=(a+c t)/(10+10t)`$ for $`(a,c)=(0,3),(3,10)`$.
Multiplication by $`(10+10t)^{10}`$ yields polynomials with all
coefficients positive, as detailed in the [certificate](QUARTER-CHECKS.md).
This covers both closed intervals by including the limiting endpoint.
Hence $`\rho^5-\sum n_j^5\ge y^5-5x-10x^2\ge1`$, strictly for $x>0$.


## 3. The fifth trace above the cutoff

We now prove, without any transitivity assumption, that

```math
 \mathop{\mathrm{tr}}T^5\ \ge
 \frac{25}{27}y^5+\frac1{36}y^6-\frac4{27}y^4
 +\frac1{18}y^2(1+3x)^2 .
 \tag{3}
```

The right side increases for $`y=1+x\ge1`$ and exceeds one at
$`x=x_0`$. This suffices for length five when $`x\ge x_0`$.

### A quadratic test

Use $`A=T^2-DT/6`$. Cyclically expanding the trace gives

```math
\begin{aligned}
 \mathop{\mathrm{tr}} A^* S A
 &= \mathop{\mathrm{tr}}T^5
 +\tfrac1{36}\mathop{\mathrm{tr}}DTDT^2
 -\tfrac19\mathop{\mathrm{tr}}D^2T^3
 +\tfrac1{108}\mathop{\mathrm{tr}}D^3T^2
 \\ &\le \mathop{\mathrm{tr}}T^5
 -\tfrac1{12}\mathop{\mathrm{tr}}D^2T^3
 +\tfrac4{27}m_4 .
\end{aligned}
```

Indeed $`T(i,j)T^2(j,i)`$ is symmetric nonnegative, so in its
integral we can bound $`h(i)h(j)`$ by the mean of the two squares.
Also $`T^2(i,i)\le16h(i)`$ since the kernel of $T$ is in $[0,16]$.
No commutation of $D$ and $T$ is used.

On the other hand $`\mathop{\mathrm{tr}}A^* S A\ge\langle A1,S A1\rangle`$.
Subtract $`(5/6)y^2 1`$ from $A1$ in the positive quadratic form
and expand. Since $`A1=Th-h^2/6`$, (1) and
$`m_2^2/y\ge2y m_2-y^3`$ give

```math
\begin{aligned}
 \mathop{\mathrm{tr}}A^* S A
 &\ge \tfrac{20}9 y^2
       \left(\langle h,Th\rangle-\tfrac16m_3\right)
        -\tfrac{25}{27}y^5
 \\ &\ge \tfrac{25}{27}y^5+
 \tfrac{20}9 y^2\left(
    \tfrac83 y(m_2-y^2)-\tfrac12(m_3-y^3)
 \right).
\end{aligned}
 \tag{4}
```

### Local and global estimates for the cubic trace

Put $`k(i)=T^3(i,i)`$. For a rung $`i=(a,b)`$ the measures
$`W(c,b)\,d\mu(c)`$ and $`W(a,d)\,d\nu(d)`$ are probabilities.
With these measures the mean of $W$ is $`h(i)`$ and its
four-cycle density is $`k(i)`$, by expansion. Two applications
of Cauchy, and separately bounding two opposite edges by four, give

```math
 h(i)^4\le k(i)\le16h(i)^2 .
```

Moreover $`\mathbb E_\pi k=\mathop{\mathrm{tr}}T^3=t(K_{3,3},W)`$.
Write $R$ for the common-neighbor density of three independent rows,
and $P$ for that of two independent columns. Then

```math
 \mathbb E_\pi k=\mathbb E R^3
 \ge(\mathbb E R^2)^2=(\mathbb E P^3)^2\ge(1+3x)^2.
```

Here $`\mathbb E R=\mathbb E P=1`$,
$`\mathbb E(P-1)^2=x`$, and $`\mathbb E(P-1)^3\ge0`$.
For the last sign, $P-1$ is the Gram kernel of the columns of $G$,
so the integral of its pointwise cube is the integral of the square
of the triple product average of $G$ over a column.

Set $`r=h/y`$ and write $`t_+=\max(0,t)`$ for the positive part.
Apply the local bounds to the nonnegative excess $`k-h^4`$,
using the global bound on its integral. This gives

```math
\begin{aligned}
 \mathop{\mathrm{tr}} D^2 T^3
 &=m_6+\mathbb E_\pi h^2(k-h^4)
 \\ &\ge m_6+\tfrac23 y^2\left((1+3x)^2-m_4\right)
 -16 y^4\mathbb E_\pi r^2(\tfrac23-r^2)_+ .
\end{aligned}
 \tag{5}
```

### Variation of the local degree

Combine the upper trace expansion with (4) and (5). Substitution
of $`m_j=y^j`$ in the resulting bound gives the right side of (3).
To justify that substitution, divide the difference by $`y^5`$.
Use $`\mathbb E_\pi r=1`$ to replace each
$`r^j-1`$ inside the averages by $`r^j-1-j(r-1)`$.
The difference after division is

```math
 \mathbb E_\pi\left[
  (r-1)^2 F_y(r)-\frac4{3y}r^2(\tfrac23-r^2)_+
 \right],
```

where

```math
\begin{aligned}
 F_y(r)&=\tfrac{20}9(\tfrac53-\tfrac12r)
 +\tfrac{y}{12}\left(r^4+2r^3+\tfrac73r^2+\tfrac83r+3\right)
 -\tfrac4{27y}(r^2+2r+3).
\end{aligned}
```

For $r\ge0$ this is at least $`F_1(r)\gt16/9`$ because

```math
 108(F_1(r)-16/9)=9r^4+18r^3+5r^2-128r+187>0.
```

For instance use $`r^3\ge(27/4)(r-1)`$ by the tangent at $3/2$,
then complete the square in the remaining quadratic.
Finally $`2/3-r^2\le2(1-r)^2`$ by completing a square, and
the positive part vanishes unless $`r^2\lt2/3`$.
This proves (3).

## 4. Odd lengths from seven

The eigenvector estimate from Section 1 and scalar Jensen give

```math
 \sum_j n_j^7
 \le\tfrac1{243}\sum_j n_j^2\langle v_j,D^5 v_j\rangle
 \le\tfrac1{243}\mathop{\mathrm{tr}} D^5 T^2
 \le\tfrac{16}{243}m_6 .
```

We show $`m_2^{7/2}-16m_6/243\gt1`$ for $`x\ge x_0`$.
Since $`h\le4`$ by its interpretation as a local mean,
if $`x\ge1`$ then $`m_6\le4^4m_2`$ and $`m_2\ge4`$ suffice.

For $`x_0\le x\le1`$ let $`t=x^{1/4}`$, so $`2/5\le t\le1`$.
Then $`h\le U=1+3t`$ by the local estimate in Peng and Wu,
Lemma 4.3. Indeed $h-1$ is the kernel of $`GG^*G`$, each section
of $G$ has squared norm at most three, and the operator norm is
at most $t$. Put $`w=m_2-y^2`$ and

```math
 B=U^4+2U^3 y+3U^2 y^2+4U y^3+5y^4 .
```

Subtracting the tangent of the sixth power at $y$ and factoring
$`(h-y)^2`$ gives $`m_6\le y^6+B w`$. The quadratic Taylor
lower bound for $`(y^2+w)^{7/2}`$ now gives

```math
 m_2^{7/2}-\tfrac{16}{243}m_6-1
 \ge a w^2+b w+c ,
```

where

```math
 a=\tfrac{35}8 y^3,\qquad b=\tfrac72 y^5-\tfrac{16}{243}B,\qquad
 c=y^7-1-\tfrac{16}{243}y^6.
```

For $`y=1+t^4`$ the polynomial $`4ac-b^2`$ is positive on this
interval. Substituting $`t=(2+5z)/(5+5z)`$ and multiplying by
$`(5+5z)^{40}`$ gives 41 positive coefficients
([exact arithmetic](QUARTER-CHECKS.md)). This proves the claim and
hence all longer odd lengths by Section 1.

## 5. Passage to probability spaces

Approximate the bounded kernel in $L^1$ by its averages on finite
product partitions. Such approximations exist by density of
rectangle-simple functions, using the two partitions generated by
the finitely many row and column sets. The averages preserve the
two marginals and the bound. Every fixed graph density converges
by telescoping the product with the remaining factors bounded, so
$x$ converges too. For $x>0$ the estimates have positive slack
locally uniform in $x$, including from either side of the cutoff.
For Section 4 this follows from the positive discriminant margin
on the compact interval and the bound for $`x\ge1`$. Thus strictness
passes to the limit. Finally $x=0$ means $`G^*G=0`$ and hence
$W=1$ almost everywhere.
