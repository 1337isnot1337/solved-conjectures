# Real-rooted integer polynomials as face polynomials

**Theorem (Bell–Skandera conjecture).** Let $`f(z)=1+a_1z+\cdots+a_dz^d\in\mathbb Z_{\ge0}[z]`$ have only real zeros. There is a finite simplicial complex having exactly $a_j$ faces of cardinality $j$ for every $j$, with $`a_0=1`$ counting the empty face.

This is [Bell and Skandera, Question 1.1 and Conjecture 4.1](https://www.lehigh.edu/~mas906/papers/logc.pdf#page=8). The proof uses two bounds for different parts of the Kruskal–Katona inequalities. When the normalized coefficients decrease fast enough, a family of subsets of a single simplex controls the rounding loss. For the other ratios, two integer resultants strengthen the lower bound on $f(1)$ enough to apply a discrete binomial estimate. The [source and check record](CHECKS.md) gives attribution, scope and the status of the proof.

## Reduction to adjacent ranks

The polynomial one is realized by the complex consisting only of the empty face. Every root of a nonconstant input is negative. Factor over the integers, normalizing each irreducible factor to have constant term one. This is possible since the constant terms multiply to one. Each factor has positive coefficients since its roots are negative. Joins on disjoint vertex sets multiply face polynomials, so it suffices to treat an irreducible factor. Use $d$ for its degree and write
```math
 f(z)=\prod_{i=1}^d(1+\lambda_i z),\qquad
 A=a_d=\prod_i\lambda_i,\qquad
 b_j=\frac{a_j}{\binom dj}.
```
The $`\lambda_i`$ are positive conjugate algebraic integers with monic irreducible polynomial $`X^d f(-1/X)`$. In particular $A\ge1$. Newton's inequalities make the successive ratios of the $b_j$ nonincreasing. Maclaurin's inequalities give $`b_j\ge A^{j/d}\ge1`$.

Let $`\partial_h(n)`$ denote the minimum number of distinct $(h-1)$-subsets contained in a family of $n$ distinct $h$-sets. Write $K_p(m)$ for the largest $n$ with $`\partial_{p+1}(n)\le m`$. By [Kruskal–Katona, in the form of Bell and Skandera, Theorem 2.2](https://www.lehigh.edu/~mas906/papers/logc.pdf), we need precisely
```math
 a_{p+1}\le K_p(a_p),\qquad 1\le p\lt d. \tag{1}
```
Families used to certify different pairs may be chosen separately.

For $p=1$, the sum of the squares of the $`\lambda_i`$ is at least $`a_1^2/d\ge a_1`$, so $`a_2\le\binom{a_1}2`$. For $`p=d-1`$ and $d\ge2$, the [terminal shadow bound of 30 October 2026](https://github.com/mdlinde-sketch/Bell_Skandera_conjecture_progress/blob/b96084aff7886f31b593496439d7c92616f90f6e/bell-skandera-research/audits/2026-10-30/TERMINAL_KK_PROOF_2026-10-30.md) gives
```math
 \partial_d(A)\le\left\lceil d A^{(d-1)/d}\right\rceil\le a_{d-1}
```
by Maclaurin and integrality. This settles all degrees at most three. Henceforth put
```math
 p\ge2,\qquad k=d-p\ge2,\qquad
 U=\binom dp,\quad V=\binom d{p+1},\quad B=b_p,\quad q=\frac{b_{p+1}}{b_p}.
```

## Two arithmetic estimates

Put $`R=7/4`$ and $`c=1159/500`$. We first prove
```math
 b_j\ge R\quad(1\le j\lt d),\qquad f(1)\gt c^d. \tag{2}
```

By [Smyth's trace theorem, p. 2](https://aif.centre-mersenne.org/item/10.5802/aif.975.pdf#page=3), a totally positive algebraic integer of degree $d\ge4$ has trace at least $7d/4$. The two quartic exceptions to his stronger bound have trace seven. This applies both to $`\lambda_i`$ and to $`A/\lambda_i`$. The latter is the product of the other roots, hence integral, and generates the same field since $A$ is a nonzero integer. Its conjugates are the $`A/\lambda_j`$. Thus $`b_1,b_{d-1}\ge R`$. Log-concavity gives the entire first assertion.

For $`t\gt0`$, $`t\ne1`$, one has
```math
 (4+t)^{40}\gt c^{80}t^6|t-1|^5. \tag{3}
```
Indeed the quotient of the left side by $`t^6|t-1|^5`$ tends to infinity at zero, one and infinity. Its logarithmic derivative has numerator $`29t^2-78t+24`$ over $`(4+t)t(t-1)`$. The two roots lie in the intervals with endpoints
```math
 (l,u)=(35438,35439)/10^5,\qquad (233526,233527)/10^5.
```
Substituting the endpoints gives opposite signs for the quadratic on each pair and
```math
 (4+l)^{40}\gt c^{80}u^6\max(|1-l|,|1-u|)^5
```
in each interval. These are rational comparisons.

Use $`t_i=(\lambda_i-1)^2/\lambda_i`$. None equals zero or one, since $d\ge4$. The two resultants give
```math
 \prod_i t_i=\frac{f(-1)^2}{A}\ge\frac1A,
 \qquad
 \prod_i |t_i-1|
 =\frac{\left|\prod_i(\lambda_i^2-3\lambda_i+1)\right|}{A}\ge\frac1A.
```
Indeed each numerator is a nonzero integer by symmetry and integrality. As $`4+t_i=(1+\lambda_i)^2/\lambda_i`$, multiplication of (3) yields $`f(1)^{80}\gt c^{80d} A^{29}`$, proving (2).

## Rounding a fractional simplex

We claim that for all $p,k\ge2$, $d=p+k$ and $0\le n\le V$ one has
```math
 \frac{\partial_{p+1}(n)}{U}-\frac nV\le\frac13. \tag{4}
```
The proof uses families on at most $d$ vertices. By Kruskal–Katona the minimum is attained by the initial colexicographic family, so the same restriction is available at every smaller rank and degree.

First let $k=2$. Any $n$ of the $d$ facets of size $d-1$ have shadow size $`n(d-1)-\binom n2`$. The difference on the left of (4) is
```math
 \frac{n(d-n)}{d(d-1)}\le\frac d{4(d-1)}\le\frac13.
```

For $k\ge3$ proceed by induction on $d$. If $`n\le\binom{d-1}{p+1}`$, take the family on $d-1$ vertices. Denote its fraction of available sets by $x$ and the fraction of available $p$-sets in its shadow by $y$. By induction $y-x\le1/3$. The difference in (4) is at most
```math
 \frac{k y-(k-1)x}{d}
 =\frac{y+(k-1)(y-x)}d\le\frac{k+2}{3d}\le\frac13.
```
Otherwise take all the $(p+1)$-sets on $d-1$ vertices and adjoin a new vertex to each member of a family of $`m=n-\binom{d-1}{p+1}\gt0`$ many $p$-sets on the old vertices. Now let $x,y$ be the corresponding fractions for that family of $m$ sets and its minimum shadow. All old $p$-sets occur in the combined shadow. Thus the difference in (4) is at most
```math
 \frac{1-x+p(y-x)}{d}. \tag{5}
```
For $p\ge3$ induction bounds this by $`(p+3)/(3d)\le1/3`$.

When $p=2$, put $N=d-1$ and let $h$ be least with $`\binom h2\ge m`$. Then $y=h/N$, and $`m\ge\binom{h-1}2+1`$. Completing the square gives
```math
 y-x\le\frac{-h^2+(N+2)h-4}{N(N-1)}
 \le\frac{(N+2)^2-16}{4N(N-1)}\le\frac12.
```
This suffices in (5) for $d\ge6$. For $d=5$, the middle bound is $5/12$ and $x\ge1/6$, which again suffices. This proves (4).

Put $`s=21/25`$. If $q\le s$, (2) yields
```math
 B-b_{p+1}=b_{p+1}(1/q-1)\ge R(1/s-1)=1/3.
```
Divide $a_{p+1}$ by $V$ with integer quotient and remainder. For each full block of $V$ sets use a fresh simplex on $d$ vertices. For the remainder use (4) on another disjoint set of vertices. The resulting shadow has size at most $`U(b_{p+1}+1/3)\le a_p`$. This proves (1) throughout the range of small ratios.

## Interpolating the other ratios

For $z\gt0$ write
```math
 T(z)=\frac{\binom{p+1+kz}p}{U}
     =\prod_{i=1}^p\frac{kz+i+1}{k+i},
 \qquad H(z)=z^p\left(\frac{c}{1+z}\right)^d.
```
Binomials with real top argument use the falling factorial. If $`B\ge T(q)`$, then (1) holds. In fact, writing $`a_p=\binom xp`$ with $x\ge p$, we have $`x\ge p+1+kq`$. By [Shing and Xie, Theorem 3.1](https://hexagonmath.org/pdf/2611.00919v1#page=4),
```math
 K_p(a_p)\ge a_p\frac{x-p-1}{p+1}
            \ge a_p\frac{kq}{p+1}=a_{p+1}. \tag{6}
```

Newton's inequalities give $`b_j\le Bq^{j-p}`$ on both sides of the cut. At $j=0,1$ and on summing with binomial weights, respectively, we get
```math
 B\ge q^p,\qquad B\ge R q^{p-1},\qquad B\gt H(q). \tag{7}
```
The last inequality uses $`c^d\lt f(1)\le B q^{-p}(1+q)^d`$. As functions of $`\log z`$, $`\log T(z)`$ is convex and $`\log H(z)`$ is concave by the convexity of $`u\mapsto\log(a+b e^u)`$ for $a,b\gt0$. Thus to majorize $T$ on an interval by $H$ or by a positive monomial we need only check the two endpoints.

### The lower endpoint

We have $`H(s)\ge T(s)`$ for every $p,k\ge2$. For fixed $d$, $`H(s)=s^{-k}(cs/(1+s))^d`$ increases with $k$. In $T(s)$ each factor is
```math
 1+\frac{1-4k/25}{k+i}.
```
It decreases with $k$, and the corresponding factors for $k=2$ exceed one. Thus it suffices to take $k=2$. When $d$ increases by one at $k=2$, $H(s)$ is multiplied by $`L=cs/(1+s)`$ and $T(s)$ by $`1+17/(25(d+1))`$. Since
```math
 1+\frac{17}{25\cdot12}\lt L\lt 1+\frac{17}{25\cdot11},
```
the ratio is smallest at $d=11$. There the required rational comparison is
```math
 s^{-2} L^{11}\gt\prod_{j=3}^{11}\left(1+\frac{17}{25j}\right).
```

### The upper endpoints

We use $r=7/6$ when $k\ge3$, and $r=5/4$ when $k=2$. First we verify
```math
 T(r)\le R r^{p-1},\qquad T(R)\le R^p. \tag{8}
```
Indeed,
```math
 \frac{T(z)}{z^p}=\prod_{i=1}^p\left(1+\frac{1-(z-1)i}{z(k+i)}\right)
```
decreases in $z$. At $R$ the product of the first two factors is at most one, since $`(Rk+R)(Rk+2R)\ge(Rk+2)(Rk+3)`$ by $3R\ge5$ and $2R^2\ge6$. Each later factor is at most one.

At $r$ keep all factors greater than one, extending the product through the last such index if necessary. For $k\ge3$ and $k=2$, respectively, this gives
```math
 \frac{T(7/6)}{(7/6)^p}
 \le\prod_{i=1}^5\left(1+\frac{6-i}{7(3+i)}\right)
 =\frac{11223927}{7529536}\lt\frac32,
```
```math
 \frac{T(5/4)}{(5/4)^p}
 \le\prod_{i=1}^3\left(1+\frac{4-i}{5(2+i)}\right)
 =\frac{858}{625}\lt\frac75.
```
The two upper bounds are $R/r$. By (7), (8) and interpolation with $`R z^{p-1}`$ this proves (1) on $`[r,R]`$. For $q\ge R$ use the decreasing ratio and $`B\ge q^p`$.

It remains to check $H(r)\ge T(r)$ for interpolation on $`[s,r]`$.

* For $k\ge3$ and $d\ge6$ we have $`(6c/13)^d\ge(6c/13)^6\gt11223927/7529536`$. For $d=5$ the only such case has $k=3$ and $p=2$, with $`T(r)/r^p=1287/980\lt(6c/13)^5`$.
* For $k=2$ and $d\ge8$ we have $p\ge6$. The factors after the sixth are less than one, so
```math
 \frac{T(5/4)}{(5/4)^p}\le
 \prod_{i=1}^6\left(1+\frac{4-i}{5(2+i)}\right)
 =\frac{138567}{109375}\lt(4c/9)^8\le (4c/9)^d.
```

This finishes the interpolation except for $k=2$ in degrees four through seven.

## The short last table

Let $k=2$, $4\le d\le7$ and $s\le q\le5/4$. Suppose (1) fails. Write $n=a_{p+1}$, so $V=d$. By (2), (6) and the fact that $T$ increases,
```math
 dR\le n=dqB\lt d(5/4)T(5/4).
```
For each integer in this range put
```math
 m=\partial_{p+1}(n)-1,\qquad
 w=\frac{nU}{dm}.
```
Failure would give $`a_p\le m`$, hence $`w\le q\le5/4`$. But $`zH(z)=c^d z^{d-1}/(1+z)^d`$ is increasing up to $z=d-1$, so (7) would imply $`n/d=qB\gt w H(w)`$.

The table lists all survivors of $`w\le5/4`$ as consecutive lists of $m$ in increasing order of $n$. In every listed pair the reverse inequality holds, even with a factor $5/4$ to spare.

| $d$ | Initial $n$ | Surviving $n$ | Values of $m$ |
| --- | --- | --- | --- |
| 4 | 7 to 10 | none | none |
| 5 | 9 to 16 | 9 to 11 | 15, 17, 18 |
| 6 | 11 to 25 | 11 to 16 | 24, 27, 29, 30, 30, 32 |
| 7 | 13 to 35 | 13 to 21 | 35, 39, 42, 44, 45, 45, 48, 50, 51 |

For clarity, the table uses the colex recursion $`\partial_h(0)=0`$ and, for $u\gt0$ and maximal $j$ with $`\binom jh\le u`$,
```math
 \partial_h(u)=\binom j{h-1}+\partial_{h-1}\left(u-\binom jh\right).
```
The terminal call at rank one has zero remainder. To check the comparison set $`a=nU`$, $`b=dm`$. For each of the eighteen pairs, direct integer multiplication gives
```math
 4d\cdot1159^d a^{d-1} b \gt 5n\cdot500^d(a+b)^d,
```
which is $`d w H(w)\gt5n/4`$. The [exact checker](check_constants.py) includes the range endpoints, every colex value and these multiplications.

This contradiction proves (1) in the remaining cases. Kruskal–Katona and the join reduction now give the claimed complex. $`\square`$

## The equivalent Mu–Welker inequalities

The same result answers [Mu and Welker, Conjecture 3.8](https://arxiv.org/pdf/2503.24076v2#page=7) affirmatively by [Genkin, Proposition 5.1](https://doi.org/10.5281/zenodo.24827064). Indeed take the colex complex realizing these counts. At each size $i$, the number of faces omitting the first vertex is $g_i$ in their recursive decomposition, and the number of faces of size $i+1$ containing that vertex is $h_i$. This identification follows term by term in the binomial expansions by splitting each complete block according to membership of the first vertex. Removing the first vertex injects the second collection into the first, so $`h_i\le g_i`$. This conclusion concerns the coefficient inequalities. It asserts no preservation of real-rootedness by the decomposition.
