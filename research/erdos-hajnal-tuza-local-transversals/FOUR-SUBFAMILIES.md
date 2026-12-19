# Four subfamilies with large transversal number

A necessary condition for counterexamples to the proposed sharp bound in
[Erdős problem 616](https://www.erdosproblems.com/616).
This is a partial result for [issue 1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019).
The optimum for general families remains open.

## Theorem

Suppose $\mathcal F$ is an $r$-uniform family in which every nonempty
subfamily of span at most $3r-3$ has a common point. Write
$\tau$ for the minimum number of points meeting all edges. Assume
```math
 \tau(\mathcal F)\gt t,\qquad
 r=5t+z,\qquad 1\le z\le b=\lfloor(t-1)/3\rfloor .
```
Let $m$ be the minimum size of a pair intersection in $\mathcal F$, and put
```math
 L=r+2,\qquad
 K=\left\lceil\frac{L-m-1}{6}\right\rceil
 \le \left\lceil\frac{4t+z}{6}\right\rceil .
```
Then the following statements hold.

1. From **any four subfamilies** of $\mathcal F$ of transversal number
   greater than $K$, one can choose one edge each with empty common
   intersection. The subfamilies need not be distinct or disjoint.
   In particular, every subfamily in which any four edges intersect
   has transversal number at most $K$.
2. If $\mathcal G_i$ for $i=1,2$ have transversal numbers greater than
   $k_i$ with $K\le k_1\le k_2\le t$, some pair, one from each, has
   intersection size at most
   $\lfloor(2L-k_1-3k_2)/6\rfloor$. For a single subfamily with
   $\tau\gt k\ge K$ and $k\le t$ the bound is $\lfloor(L-2k)/3\rfloor$.

In particular, prescribe **four arbitrary forbidden sets**, each
of size at most $\lfloor(2t-z)/6\rfloor$. One can find four edges
of empty intersection with each edge avoiding its assigned set.
Indeed the subfamily avoiding a set of size $u$ has transversal number
greater than $t-u$, by adjoining those $u$ points to any transversal.
Even at the largest offset this allows at least $\lfloor 5t/18\rfloor$
forbidden points per edge. The four edges have to span at least $3r-2$
points. Taking all four forbidden sets equal thus also bounds the size
of the full ground set from below by $3r-2+t-K$.

The single-family pair estimate is the
[minimum-pair inequality](NEAR-THRESHOLD-PETALS.md) applied with a
smaller avoidance budget. Its usual proof requires ruling out a minimum
intersection **larger than twice the new budget**. The ambient family
provides this step even when $r$ is too large relative to that budget
for the original argument.

## Proof

Every two edges meet, since $2r\le 3r-3$. Every three edges meet too.
Otherwise, the three pair intersections are disjoint and nonempty,
so the span is at most $3r-3$. In particular, any pair intersection
is a transversal of the full family. By
[the minimum-pair bound, Section 1](NEAR-THRESHOLD-PETALS.md),
```math
 t+1\le m\le t+\lfloor(z+2)/3\rfloor\le t+b.
```
Since $L-m-1\ge 4t+1$, we have $K\ge t-b$. Also $K\le t$,
$m\le 2K$ and $L\le 8K-1$, the last inequality following from
$3b\le t-1$. In particular $L-m\le 6K+1$.

For four edges $A,B,C,D$ with empty intersection, the number of
incidences beyond the first incidence at each point is at most
$4r-(3r-2)=L$. Write $X=A\cap B$ and $p=|X|$. Counting first $A,B$,
then $C$, then $D$, gives
```math
 p+|C\cap(A\cup B)|+|D\cap(A\cup B)|
       +|(C\cap D)\setminus(A\cup B)|\le L .                 \qquad (1)
```
Suppose $p\ge k$ and $p\le 2k$, and $\mathcal G$ has transversal
number greater than $k$. Choose two $k$-subsets of $X$ whose union
is $X$. Choose $C,D$ in $\mathcal G$ each avoiding its respective
subset. This ensures empty intersection, and
```math
 |C\cap(A\cup B)|\ge |C\cap A|+|C\cap B|-p+k,              \qquad (2)
```
and likewise for $D$. The four selected edges are distinct, since
three or fewer edges cannot have empty intersection.

**A pair involving the full family.** Fix $K\le k\le t$ and
$\tau(\mathcal G)\gt k$. Let $p_0$ be the smallest intersection
size between an edge of $\mathcal F$ and one of $\mathcal G$.
Start with a minimum pair in $\mathcal F$. Applying (1) and (2)
with $p=m$ gives
```math
 4p_0\le L+m-2k\le 8K-1.
```
Thus $p_0\lt 2K$. Here and below, minimization over overlapping
families permits equal edges. The upper bounds on these minima
are strictly below $r$.

**A pair inside the subfamily.** Let $a$ be the minimum pair
intersection size in $\mathcal G$. Start this time with an edge
of $\mathcal F$ and one of $\mathcal G$ meeting in $p_0$ points.
In (2) the first intersection is at least $p_0$ and the second
at least $a$. Thus
```math
 p_0+2a+2k\le L,\qquad
 2a\le L-m-2k\le 4K+1 .
```
Integrality gives $a\le 2K$. A third application, starting with
a minimum pair inside $\mathcal G$, now gives
```math
 3a+2k\le L.                                                \qquad (3)
```

**Two different subfamilies.** Start with a minimum pair in
$\mathcal G_1$, of intersection size $a_1\le 2K$. Choose the other
two edges from $\mathcal G_2$ using budget $k_2$. Writing $d$ for
the minimum intersection size across the two subfamilies, (1)–(3)
give
```math
 4d\le L+a_1-2k_2\le L+(L-2k_1)/3-2k_2 .
```
This is the asserted bound. In particular $d\le 2K$, since
$L\le 8K-1$.

**Four choices.** Take $k_1=k_2=K$ for the first two subfamilies.
Choose an edge in each realizing $d\le 2K$. Cover their intersection
by two $K$-subsets and take an edge avoiding the first in the third
subfamily, one avoiding the second in the fourth. This proves the result.

## Checks and scope

The [integer checker](check_four_subfamilies.py) tests the cutoffs
and the three successive pair bounds. It also compares them with the
[classical construction](MINIMUM-RANK-RIGIDITY.md) at the first
permitted rank in the residue class $t=3b+1$. In that construction
each prescribed set of $b$ omitted core points leaves transversal
number $t-b+1$ and minimum pair intersection $2(t-b)$. One more
prescribed core point makes any four remaining edges intersect.

The proof uses the span condition only on collections of at most
four edges. It restricts the subfamilies that could occur below the
construction threshold. It does not exclude all such families.
Written 12 December 2026 on homelab, without independent review or
Lean verification. See [the preceding source audit](GAP-AUDIT.md).
