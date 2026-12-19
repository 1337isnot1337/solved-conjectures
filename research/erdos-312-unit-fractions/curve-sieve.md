# A simultaneous residue estimate from curves

This estimate is the new counting step in the [partial theorem for Erdős 312](cube-threshold.md). It bounds frequencies which pass nearly all of a family of congruence tests. Different frequencies may fail different tests.

## Statement

Let $x$ tend to infinity. Put

```math
 u=\log x,\qquad L=x^{1/3}u^8,\qquad D=x/L,\qquad k=\lceil\sqrt D\rceil .
```

Suppose $x\le T\le x^2$ distinct primes $p\ge e^L$ are given. For an integer $n$ let $r_p(n)$ be its representative in $[-p/2,p/2)$. Then

```math
 \#\left\{n\in\mathbb Z:0\le n\le e^{3x},\quad
    \#\{p:|r_p(n)|\le x^2\}\ge (1-1/(4k))T
 \right\}\le \exp(O(k u)).
 \tag{1}
```

All implied constants are absolute. In the application $T$ is a constant multiple of $x$. The exponent $ku$ is $o(L)$. For comparison, the [linear rank and volume argument](prime-spectrum.md#1-packing-almost-simultaneous-residues) at this prime size gives an exponent of order $Du$.

Here is the idea. Select $k$ frequencies and regard each prime as giving a **point** in a $k$-dimensional box. Monomials at these points are congruent modulo their primes to the same monomials at the selected frequencies. Determinants then bound the Hilbert function. Low-degree equations cut the points down to curves, apart from one hyperplane and a controlled number of exceptions. A real-variable determinant on the curves finishes the count. A key issue is that $k$ grows. All bounds below keep their constants independent of the ambient dimension.

## 1. Selecting columns

Call the integers in (1) admissible. For $j\le k$ chosen admissible integers $n_1,\ldots,n_j$, keep the primes passing all $j$ tests. There are at least $3T/4$. Write

```math
 n=(n_1,\ldots,n_j),\qquad v_p=(r_p(n_1),\ldots,r_p(n_j))
```

on these primes. We count rows with their prime labels, even when some points coincide.

**Hyperplanes.** If these points affinely span $`\mathbb C^j`$, every proper affine hyperplane contains at most $5D$ rows. Indeed, a nonempty subset in such a hyperplane satisfies a nonzero integer affine equation $F=0$ with coefficients of size at most $`(j+1)!(1+x^2)^{j+1}`$. Take a maximal independent set of augmented rows $`(1,v_p)`$ from the subset and solve using a nonzero maximal minor and one more column. Thus

```math
 |F(n)|\le e^{4x},\qquad
 |F(v_p)|\le\exp(O(k u))\lt e^L
```

for every kept row. If more than $5D$ primes divide $F(n)$, then $F(n)=0$. In that case $p\mid F(v_p)$ for every kept prime, so all rows lie on this hyperplane, a contradiction.

**Greedy selection.** Start in dimension zero and keep adjoining columns while maintaining affine span on the currently kept primes. If this stops at $j\lt k$, then for every admissible next integer, on the new common rows its column is an affine function of the first $j$ columns. The first $j$ columns still affinely span there by the hyperplane bound (trivial at $j=0$). Thus each such function is specified by $j+1$ row labels and the new residues on them. There are at most

```math
 \big(T(2x^2+1)\big)^{j+1}=\exp(O(k u))
```

possibilities. Two integers giving the same function are congruent at at least $T/2$ primes. Their product of moduli exceeds $e^{3x}$, so the integers agree. This proves (1) if selection stops early.

Suppose henceforth that $k$ columns were selected. We will contradict the number of kept rows.

## 2. Hilbert functions from congruences

Group the distinct points by their multiplicity among the rows, in dyadic ranges $[w,2w)$. Fix one nonempty group $V$. By Section 1 we have $w\le 5D$. Put $E=D/w$, and for each $v\in V$ let $q_v$ be the product of the primes giving that point. Thus $q_v\ge e^{wL}$ and $`v\equiv n\bmod q_v`$ coordinatewise.

For an affine set $S$, write $h_S(t)$ for the dimension over $`\mathbb C`$ of the space of restrictions to $S$ of polynomials of degree at most $t$. This is the homogeneous Hilbert function of its projective closure in degree $t$. Set

```math
 d=\lceil\sqrt D\,u^2\rceil .
```

For $1\le t\le d$ we claim

```math
 h_V(t)\le 16Et . \tag{2}
```

Form the matrix of monomials $`v^I`$ of total degree at most $t$, and the integer matrix with entries $`(n^I-v^I)/q_v`$. In a square minor of order $`b=\lceil 10Et\rceil`$ of the latter, multiply the rows by their moduli. Each becomes a common row minus a small row. By multilinearity at most one common row contributes to any nonzero determinant. Hadamard's bound therefore gives, before scaling,

```math
 |\det|\le (1+b e^{3xt})\big(\sqrt b\,x^{2t} e^{-wL}\big)^b\lt1.
```

Indeed $b$ is polynomial in $x$, $du=o(L)$, and $bwL\ge 10xt$. This minor vanishes. The monomial matrix has rank at most $b$ by row scaling and addition of a rank-one matrix. Since $E\ge1/5$, this proves (2).

Write $Z_a$ for the common complex zero set of all polynomials of degree at most $a$ vanishing on $V$, and put $Z=Z_d$. We have $h_{Z_a}(a)=h_V(a)$. We will also use

```math
 h_Z(6d)\ll Ed. \tag{3}
```

For clarity, [Eliahou, Theorem 5.10](https://arxiv.org/pdf/1703.01761#page=16), a form of Macaulay's growth theorem, says that for a standard graded algebra, $h(i)=\binom{y}{i}$ with real $y\ge i-1$ implies $h(i+1)\le\binom{y+1}{i+1}$. Here $h_Z(d)\le16Ed\lt\binom{d+3}{d}$ for large $x$. Iteration in the homogeneous coordinate ring gives growth by at most $`\prod_{i=d+1}^{6d}(1+3/i)=O(1)`$.

## 3. Cutting to curves

We work with reduced sets over $`\mathbb C`$. The irreducible components of $Z$ of dimension at least two are all contained in **one** proper affine hyperplane $P$.

Here are details. For an irreducible variety $Y$ of dimension at least two and affine span of dimension $a$,

```math
 h_Y(t)\gg (a+1)t^2 \qquad (t\ge4). \tag{4}
```

At a smooth point choose local analytic coordinates given by translated linear forms. Take the leading Taylor monomial in order of increasing total degree, breaking ties lexicographically. In the restrictions of affine linear forms one can choose a basis with distinct leading exponents. Indeed each successive elimination of a leading coefficient lowers the dimension by one. The resulting set $B$ of $a+1$ exponents includes zero and the unit vectors of the local coordinates. Products show that $h_Y(t)$ is at least the size of the $t$-fold sumset of $B$. Project $B$ linearly to the plane, preserving distinctness and a noncollinear triple. A triangulation using every projected point has at least $|B|-2$ triangles. Each triangle contributes $`\binom{t-1}{2}`$ distinct averages of $t$ vertices in its interior, using each vertex at least once. Their interiors are disjoint, proving (4).

If the indicated components together spanned the ambient space, successively choose components increasing the span until it is full. If their individual span dimensions are $a_i$, then $`\sum_i(a_i+1)\ge k+1`$. For each new component take an affine linear form vanishing on all earlier ones but nonzero on it, using 1 for the first. Multiplying by it shows that adjoining the component increases the Hilbert function in degree $d$ by at least its own Hilbert function in degree $d-1$, since each component is irreducible. By (4) this gives $`h_Z(d)\gg k d^2`$, contradicting (2) since $kd/D$ tends to infinity. This proves the assertion about $P$. We choose $P$ real since the union of those components is invariant under conjugation, as is its span. Take any real hyperplane if no such components occur.

We next need equations cutting the dimension to at most one off $P$ with **sum of degrees** at most $2d$. Put $`r=\lceil 10u\rceil`$ and $`b=\lceil 20\sqrt D\rceil`$. For large $x$, $r\lt b\lt d$ and

```math
 \dim Z_r\lt r,\qquad \dim Z_b\le 2 .
```

Indeed, on an irreducible component of dimension $m$, some $m$ coordinate functions are algebraically independent, giving at least $`\binom{a+m}{m}`$ independent restrictions in degree $a$. Now $`\binom{2r}{r}>16Dr`$ and $`\binom{b+3}{3}>16Db`$, so (2) suffices.

Take $k-r$ equations of degrees at most $r$, then $r-2$ of degrees at most $b$, then one of degree at most $d$, all vanishing on $V$. At each step choose a polynomial avoiding identical vanishing on every current irreducible component outside the relevant base locus, meaning every component not contained in that locus. Such a choice avoids a finite union of proper linear subspaces. The dimension drops by at least one on each such component. Thus the successive dimension bounds are $r$, then 2, then 1 off $P$. The total degree is bounded by

```math
 (k-r)r+(r-2)b+d\le 2d
```

for sufficiently large $x$. Denote the common zero set of these $k-1$ equations by $W$.

## 4. Interpolation and the complexity of the curves

We use an elementary separator fact. If $k$ polynomials in $k$ variables, of positive degrees $d_i$, have isolated common zeros, then arbitrary values on those isolated zeros can be interpolated in degree at most $`\sum_i(d_i-1)`$. Other positive-dimensional components and local multiplicities are allowed.

In fact, write the vector of polynomials as $f$ and telescope one variable at a time to obtain

```math
 f(X)-f(Y)=A(X,Y)(X-Y),\qquad B(X,Y)=\det A(X,Y)
```

with row $i$ of degree at most $d_i-1$. At an isolated zero $a$, let $R_a$ be the local algebra of the equations in $Y$. In the regular local ring before quotienting, the $k$ equations are a system of parameters, hence a regular sequence. The determinant $B(a,Y)$ is nonzero in $R_a$ by [Simon and Strooker, Corollary 1.5](https://arxiv.org/pdf/math/0703880#page=6), applied to the expression of $f(Y)$ in the parameters $Y-a$. For a different common zero $b'$, $B(b',Y)$ kills every coordinate of $b'-Y$ in $R_a$ by the adjugate identity. Some coordinate is a unit, so this determinant is zero there. Apply a complex linear functional on $R_a$ taking $B(a,Y)$ to 1 to the coefficients of $B(X,Y)$ in $X$. This gives the required separator at $a$.

Add to $W$ one more equation of degree at most $d$ vanishing on $V$, chosen to cut every component not contained in $Z$. Off $P$, the only curves that can remain lie in $Z$. Every isolated point of $Z$ off $P$ is therefore isolated in the resulting system. By interpolation and (3) there are $O(Ed)$ such points.

Let $C$ be the reduced projective union of the closures of the curve components of $Z$ not contained in $P$. If it is nonempty write $m=\deg C$. Intersect $W$ instead with a general affine hyperplane. Its section of $C$ consists of $m$ distinct points, avoiding $P$ and infinity, isolated in this new system since $W$ has dimension at most one off $P$. Hence they admit interpolation in degree $3d$ by the separator fact. We only use standard general hyperplane facts here. A general hyperplane avoids the finite exceptional points of each projective curve and cuts transversely at its smooth points.

Let $h_C$ be the homogeneous Hilbert function. The cutting linear form is a non-zero-divisor on the reduced homogeneous ring of $C$, so $h_C(i)-h_C(i-1)$ is the dimension in degree $i$ after quotienting by that form. This quotient maps onto the coordinate ring of the section. By homogenizing the interpolants and multiplying by powers of the affine chart coordinate, the difference is at least $m$ for every $i\ge3d$. Since $h_C(6d)\le h_Z(6d)$, we obtain

```math
 m\ll E,\qquad h_C(i)\ge (i-3d)m\quad(i\ge 3d). \tag{5}
```

For each irreducible component $C_i$, let $m_i$ be its degree and $g_i$ the genus of its smooth projective normalization. Let $\delta$ be the length of the cokernel of the structure sheaf of $C$ in the pushforward from its normalization. It bounds the number of singular points, including intersections of different components. The normalization exact sequence and Riemann–Roch on each normalized curve give for large $a$

```math
 h_C(a)=ma+\sum_i(1-g_i)-\delta .
```

These are standard [facts about curves](https://stacks.math.columbia.edu/download/curves.pdf). In particular, each pulled-back hyperplane bundle has degree $m_i$, and the finite cokernel contributes $\delta$ independently of the twist. Comparing with (5) yields

```math
 \delta+\sum_i g_i\le (3d+1)m\ll Ed. \tag{6}
```

The use of the whole reduced union here allows for nonreal components meeting their conjugates.

## 5. Counting integer points on the curves

First handle components whose affine spans have dimension less than $k/2$. For each charge its span dimension plus one. The sum of these charges is at most $2m$: on a normalized component a line bundle of degree $m_i$ has at most $m_i+1$ independent sections, by evaluation at $m_i+1$ distinct points. Group the components greedily with total charge at most $k$ per group. Each two consecutive groups have combined charge greater than $k$, so there are $O(1+m/k)$ groups. Each group lies in a proper affine hyperplane and accounts for at most $5D$ prime labels by Section 1.

There are at most $\delta$ singular points in the whole union. Every remaining real point belongs to a unique component, which must be invariant under complex conjugation since $Z$ is defined over the reals. Indeed the full space of degree at most $d$ equations on the real points $V$ is closed under conjugation.

For a real component of span dimension at least $k/2$ we prove the following bound on its nonsingular integer points in the box:

```math
 O\big((m_i+g_i)u^7\big). \tag{7}
```

We give the details to control both the degree dependence and the growing dimension. On the smooth projective normalization, choose $r=\lceil10u\rceil$ linearly independent functions

```math
 f_1=1,\quad f_2=t,\quad f_3,\ldots,f_r
```

from 1 and the affine coordinates. This is possible since $k/2>r$. In particular $t$ is nonconstant. They are real meromorphic functions with poles bounded by the pullback of the divisor at infinity, of degree $m_i$. Write $\partial f=df/dt$.

**Subdivision.** The pole divisor of $dt$ has degree at most $2m_i$, so its zero divisor has degree at most $2m_i+2g_i$ by the [degree of the canonical divisor](https://stacks.math.columbia.edu/tag/0C1B). Let $S$ consist of the points at infinity and the zeros of $dt$. The poles of each $\partial^j f_l$ are supported on $S$ and their total order is $O((j+1)(m_i+g_i))$. Indeed each differentiation of a meromorphic function adds at most one to the pole order at each pole before division by $dt$, which adds at most its zero divisor. Each nonzero derivative has as many zeros as poles counting multiplicity.

Cut the real normalization at the real points of $S$, the zeros of the nonzero derivatives of orders $1,\ldots,r$, and the zeros of all initial Wronskians

```math
 W_h=\det(\partial^{a-1}f_l)_{1\le a,l\le h},
 \qquad 1\le h\le r .
```

These Wronskians are nonzero as functions. At an ordinary point of $t$, row reduction of analytic germs gives a basis with distinct vanishing orders. Its Wronskian has a nonzero leading coefficient by the Vandermonde determinant on those orders. For each $W_h$ the pole degree is at most the sum over its entries, hence $O(r^3(m_i+g_i))$. Also cut where a nonconstant selected function takes either value $\pm x^2$. There are in total $O(r^4(m_i+g_i))$ cuts and at most that order of open arcs. Indeed each compact real circle has a pole of $t$ or a critical point, since a nonconstant meromorphic function cannot be constant on an arc. Count cut points separately.

On any arc meeting the box the selected functions are bounded by $x^2$, the coordinate $t$ parametrizes the arc by an interval, and the derivatives through order $r-1$ are monotone there. Any $r$ distinct parameter values give a nonsingular evaluation matrix of the $r$ functions. To see this, a nontrivial linear combination of the first $h$ functions has at most $h-1$ distinct zeros. Divide by the first function, which never vanishes, then differentiate and use Rolle's theorem and induction. The new initial Wronskians of length $j$ are the old ones of length $j+1$ divided by the first function to power $j+1$, by the product rule. A combination giving a constant after division is immediate.

**Integral determinant.** Any parameter interval of length less than 1 contains at most one integer value. Set aside the parts within distance 1 of either endpoint, costing at most four integer points per arc. On the remainder subdivide dyadically according to distance from the nearer endpoint, with that distance in $[a,2a]$ on each piece. Split the two sides at the midpoint. There are $O(u)$ pieces, each of length at most $a$. At any parameter $s$ in such a piece and $1\le j\le r-1$,

```math
 |\partial^j f_l(s)|\le x^2(4j/a)^j.
```

Indeed take the finite difference of order $j$ with step $a/(2j)$ forward or backward, choosing the side where the monotone derivative has magnitude at least its value at $s$ and constant sign. The mean value formula for finite differences gives the bound.

Subdivide each piece further into $O(r)$ intervals of length $\ell\le a/(100r)$. For $r$ distinct integer points in such an interval, the evaluation determinant is a nonzero integer. Newton divided differences at their parameter values and the preceding derivative bounds give

```math
 |\det|\le r!\,(x^2)^r (4r\ell/a)^{r(r-1)/2}\lt1.
```

Indeed the determinant factors into the Vandermonde of the parameter values and the determinant of divided differences of orders $0,\ldots,r-1$, each bounded by the corresponding supremum of the derivative divided by its factorial. The final inequality follows from $r\ge10\log x$ for large $x$. Thus each short interval contributes fewer than $r$ points. Multiplication by the arc count proves (7).

## 6. Summation

For this group of multiplicities, the points on $P$ and on the low-span components account for $O(D(1+E/k))$ labels. The isolated and singular points and the remaining points of the curves account for

```math
 O\big(wEd\,u^7\big)=O(Dd\,u^7)
```

by (3), (5), (6), (7) and the upper multiplicity $2w$. These bounds also hold if the union of curves is empty. There are $O(u)$ dyadic groups, so the total number of kept rows is

```math
 O(D^{3/2}u^{10})=O(x/u^2)=o(T).
```

This contradicts the lower bound $3T/4$, completing the proof of (1).

[Application](cube-threshold.md) · [Source screen](prior-art.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1343)
