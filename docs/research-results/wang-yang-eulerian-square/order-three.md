# Every minor of order three in the Eulerian square is positive

**Theorem.** Let $E(a,b)$ count permutations with $a$ ascents and $b$ descents. For every $0\le a_1\lt a_2\lt a_3$ and $0\le b_1\lt b_2\lt b_3$,

```math
\det [E(a_i,b_j)]_{i,j=1}^3>0.
```

Thus the Eulerian square in [Wang and Yang, Conjecture 4.3](https://cfc.nankai.edu.cn/_upload/article/files/ca/07/264e89bc4d9bb418a6d91d482b90/ef62459f-bec2-470d-8199-b57a790de20a.pdf#page=9) is strictly totally positive through order three. Their entry is $A(n+k,k)=E(n,k-1)$ for $n,k\ge1$. We include the extra constant row. There are no conditions on the size or separation of the indices. The unrestricted conjecture remains open.

The proof first controls the variation of adjacent minors of the [normalized square](normalized.md) along each antidiagonal. The estimate allows the factorials to be restored in the order-three test even though that operation can reverse the sign for a general matrix.

## 1. An averaging recurrence

Use positive coordinates $x,y$ and write

```math
n=x+y,\qquad F_{xy}=E(x-1,y-1),\qquad K_{xy}=\frac{F_{xy}}{n!}.
```

The boundary values on either zero axis are zero. Starting with $F_{11}=1$, the Eulerian recurrence for $n>2$ is $F_{xy}=yF_{x-1,y}+xF_{x,y-1}$. Put

```math
u=\frac1x+\frac1y,\qquad v=\frac1{x+1}+\frac1{y+1},\qquad \alpha=v/u.
```

For $n>2$ the normalized recurrence is $uK_{xy}=K_{x-1,y}/x+K_{x,y-1}/y$. The first term on its right has proportion

```math
p_{xy}=y F_{x-1,y}/F_{xy}.
```

On any antidiagonal with $n>2$, the proportions increase with $x$. Moreover

```math
p_{xy}\le\frac{x-1}{n-2}\quad (x\le y).
\tag{1}
```

Indeed they run from zero to one and $p_{yx}=1-p_{xy}$. For $x,y\ge2$ their odds are

```math
\frac{p_{xy}}{1-p_{xy}}=\frac{(x-1)y}{x(y-1)}
   \frac{p_{x,y-1}}{1-p_{x-1,y}}.
```

Induct from $n=3$. Both factors increase weakly as $x$ increases at fixed $n$. At $x=y$ symmetry gives equality in (1). For $2\le x\lt y$, the first factor is at most one and by induction the second is at most $(x-1)/(y-1)$, giving (1).

Measure the adjacent minor of $K$ relative to its diagonal product by

```math
c_{xy}=1-\frac{K_{x+1,y}K_{x,y+1}}{K_{xy}K_{x+1,y+1}}.
```

By [the cofactor identity](normalized.md#a-determinant-identity), $0\lt c_{xy}\lt 1$ and $c_{11}=2/3$. For $n>2$ set $p=p_{xy}$ and omit terms with zero weight. Then

```math
t=p c_{x-1,y}+(1-p)c_{x,y-1},\qquad
c_{xy}=\frac{t}{\alpha+t}.
\tag{2}
```

To see this, apply the cofactor identity to the two adjacent rows and columns. Lowering the second row or second column gives zero. For the lowered first row the relative minor is
$1-(1-c_{x-1,y})(1-c_{xy})$ by cancellation. The lowered first column has the analogous expression. Divide by $K_{xy}K_{x+1,y+1}$ to obtain $(u+v)c_{xy}=u(c_{xy}+(1-c_{xy})t)$, proving (2).

## 2. Variation along the antidiagonal

We prove two estimates, with $f=5/8$.

```math
fv\le c_{xy}\le u,\qquad
0\le c_{xy}-c_{x+1,y-1}\le\frac{4}{x(x+1)}\quad(y\ge x+2).
\tag{3}
```

Three elementary rational inequalities used here are expanded in section 4. For the first estimate assume $x\le y$ by symmetry and induct on $n$, starting at $(1,1)$. The previous lower bounds in (2) give

```math
t\ge f\left(v+\frac1{y(y+1)}\right).
```

The previous upper bounds give

```math
t\le u+\frac p{x(x-1)}+\frac{1-p}{y(y-1)}
   \le u\frac{n-1}{n-2}.
```

At $x=1$ omit the zero-weight fraction. Otherwise use (1) to bound the weight on the larger reciprocal, since $x(x-1)\le y(y-1)$. Now (2) gives $c_{xy}\ge fv$ by inequality (L) below. It gives $c_{xy}\le u$ immediately if $u\ge1$, and by (U) below if $u\lt 1$.

For the difference estimate use primes to denote evaluation at $(x+1,y-1)$. Suppose $y\ge x+2$. Here $\alpha'\ge\alpha$ since

```math
\frac{\alpha'}{\alpha}-1
   =\frac{y^2-(x+1)^2}{x(x+2)y^2}.
```

On the previous antidiagonal the three consecutive values with first coordinates $x-1,x,x+1$ are weakly decreasing by induction and symmetry. Omit the first at $x=1$. In the case $y=x+2$ the last two are equal. Thus

```math
t-t'=p(c_{x-1,y}-c_{x,y-1})
  +(1-p')(c_{x,y-1}-c_{x+1,y-2})\ge0.
```

This proves the sign in (3). For $x=1$ the upper bound is immediate from $c_{xy}\lt 1$. For $x=2$ use $c_{xy}\le3/4$ and $c_{x+1,y-1}\ge f/4$, giving a difference less than $2/3$.

For $x\ge3$ the previous difference bounds, $p'\ge p$ and (1) give

```math
t-t'\le\frac4{x(x+1)}
   \left(p\frac{x+1}{x-1}+1-p'\right)
   \le\frac4{x(x+1)}\left(1+\frac2{n-2}\right).
```

Using $t\ge fv$, $t'\ge fv'$ and (2),

```math
c_{xy}-c_{x+1,y-1}
=\frac{\alpha(t-t')+(\alpha'-\alpha)t}{(\alpha+t)(\alpha'+t')}
\le\frac{t-t'+(\alpha'/\alpha-1)t}{\alpha'(1+fu)(1+fu')}.
```

Insert the bounds for $t-t'$ and $t$. Inequality (D) below gives exactly the required upper bound, completing the induction.

It follows for every adjacent pair on an antidiagonal that

```math
\left|\frac1{\sqrt{c_{xy}}}-\frac1{\sqrt{c_{x+1,y-1}}}\right|\le 2.
\tag{4}
```

By symmetry it suffices to consider $y\ge x+2$. For $1\le x\le6$ the difference is at most $\sqrt{(x+2)/f}-\sqrt{x/2}\lt 2$ by (3), as checked at these six integers. For $x\ge7$ both values of $c$ are at least $f/(x+2)$. By the mean value theorem and (3) the difference is at most

```math
\frac{2}{x(x+1)}\left(\frac{x+2}{f}\right)^{3/2}\le 2.
```

Indeed $x^2(x+1)^2/(x+2)^3$ is increasing and at seven exceeds $1/f^3$.

## 3. Restoring the factorial

For a contiguous three-by-three block of a positive matrix, let $X_{ij}$ denote the four ratios of diagonal product to off-diagonal product of the adjacent two-by-two blocks, now using local origins $i,j=0,1$. Set

```math
a=X_{00}-1,\quad b=X_{11}-1,\quad
c=1-1/X_{01},\quad d=1-1/X_{10}.
```

Scale the middle row and column to ones using positive diagonal scalings on both sides. The corner entries are then $1+a,1-c,1-d,1+b$ in row-major order. The determinant has the sign of $ab-cd$.

Start with a block of $K$ at $(x,y)$. By strict total positivity of $K$ the four quantities are positive and $ab>cd$. Also $c=c_{x,y+1}$ and $d=c_{x+1,y}$. With $N=x+y+1$, restoring the factorial multiplies the four ratios by $(N+i+j+1)/(N+i+j)$. Thus all adjacent order-two minors of $F$ are positive. The order-three test for $F$ becomes

```math
(N+2)((N+1)a+1)((N+3)b+1)
  >N((N+1)c+1)((N+1)d+1).
```

Using $ab>cd$ and $a+b\ge 2\sqrt{ab}$, the left side minus the right side strictly exceeds

```math
(N+1)\left((4N+6)cd-N(\sqrt c-\sqrt d)^2+4\sqrt{cd}\right)+2.
```

This is positive by (4), since $(\sqrt c-\sqrt d)^2\le4cd$.

To allow gaps, first multiply consecutive ratios to obtain positivity for all minors of order two. Fix three consecutive rows and divide each column by its first entry in the triple. The two remaining entries form a point in the plane, with first coordinate strictly increasing. Positivity for consecutive triples means the successive slopes are strictly increasing. A secant slope is a weighted mean of the successive slopes in its interval, so every triple of columns gives positive determinant. Fix any three columns and apply the same argument to rows. This proves the theorem.

## 4. Exact polynomial checks

For $1\le x\le y$ and $n>2$ the needed inequalities are

```math
\left(v+\frac1{y(y+1)}\right)(1-fv)-\alpha v\ge0,
\tag{L}
```

```math
\alpha-(1-u)\frac{n-1}{n-2}\ge0.
\tag{U}
```

For $x\ge3$ and $y\ge x+2$ the third is

```math
4\left(\alpha'(1+fu)(1+fu')-1-\frac2{n-2}\right)
-\left(\frac{\alpha'}\alpha-1\right)x(x+1)u\frac{n-1}{n-2}\ge0.
\tag{D}
```

Here $u'=n/((x+1)(y-1))$, $v'=(n+2)/((x+2)y)$ and $\alpha'=v'/u'$. Clear positive denominators by multiplying the three left sides respectively by

```math
8y(x+1)^2 n(y+1)^2,\qquad
xy(x+1)n(y+1)(n-2),\qquad
16xy^3(x+2)n(n-2).
```

The following table gives the expansion check in nonnegative $k,l$. For (L) the two cones cover $y\ge 2x$ and $x\le y\le 2x$.

| Expression | $x$ | $y$ | Total degree | Nonzero coefficients | Least nonzero coefficient |
| --- | --- | --- | ---: | ---: | ---: |
| (L) | $1+k$ | $2+2k+l$ | 4 | 15 | 3 |
| (L) | $1+k+l$ | $1+2k+l$ | 4 | 15 | 8 |
| (U) | $1+k$ | $1+k+l$ | 5 | 19 | 1 |
| (D) | $3+k$ | $5+k+l$ | 6 | 25 | 16 |

All coefficients are nonnegative. The table can be reproduced by multiplication, or by [the exact checker](check_order_three.py), which interpolates the cleared expressions over the rationals and tests the recurrences independently against Eulerian counts.

## Source and scope

This continues [issue 804](https://github.com/1337isnot1337/solved-conjectures/issues/804) and the [source screen](https://github.com/1337isnot1337/solved-conjectures/blob/bc422e0cd4792ece97a623f3d35de4f5bf3a20b3/research/wang-yang-eulerian-square/source-screen.md). The [constant-margin argument](differences.md) required both constant margins. The [tail theorems](tail-minors.md) allowed arbitrary gaps at each fixed order with thresholds depending on the order. The order-three result above has no threshold. [Mao's order-three theorem](https://arxiv.org/abs/2608.29224) concerns Brenti's ordinary triangle, in which the permutation length is constant across a row. The square varies the length in both directions.

The 12 December 2026 search for this step included the [normalized-square checks](normalized.md#reproducibility-and-scope) and targeted searches for order three, TP3, Eulerian square, ascents and descents, and Wang and Yang. I found no prior proof of the square assertion at this order in the sources inspected. This bounded search can miss differently phrased or unindexed work. The proof and checks were reviewed by the authoring session. No independent review or Lean verification is claimed.
