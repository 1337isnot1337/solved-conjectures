# How often a proposed constant fails

Let $b(v)$ be the optimal minimum block size and $e(v)=\max(0,\sqrt v-b(v))$. For a real number $x$ write $[x]_0^1=\min(1,\max(0,x))$. For every fixed real $C$ the lower natural density of integers $v$ at which $e(v)\ge C$ is at least

```math
\tfrac12[2-C]_0^1+\tfrac14[3-C]_0^1+\tfrac14[4-C]_0^1.
```

In particular, every positive $C<4$ in the Erdős–Larson strict inequality fails on a set of positive lower density. For $C=7/2$ the lower density is at least $1/8$. The lower limit of the average of $e(v)$ over $3\le v\le X$ is at least $9/4$.

## Bounds in terms of two plane orders

Write $V(n)=n^2+n+1$ and take the unique integer $n$ with $V(n-1)<v\le V(n)$. Write $d_0$ for the least $d\ge0$ such that a projective plane of order $n+d$ exists. Write $d_2$ for the least such $d$ admitting a plane with an arc of $n+d$ points, meaning no three collinear. Suppose $d_2\le n^{1/16}$, and set $M=n^{1/6}$. Uniformly over all sufficiently large such $n$ and point counts with $M\le |v-n^2|\le n-M$, one has

```math
d_0\ \le\ n-b(v)-\delta\ \le\ d_2,
\qquad
\delta=
\begin{cases}
2,&v\lt n^2,
\\ 1,&v>n^2.
\end{cases}
```

Consequently, if the nearest plane order supports an arc of its order in some plane, these bounds determine the exact optimum throughout both ranges. The assumptions cover a set of point counts of natural density one. Indeed, Jia proves that for all but $O_B(Y/(\log Y)^B)$ integers $n\in(Y,2Y)$ there is a prime between $n$ and $n+n^{1/20+\varepsilon}$, for any fixed $B,\varepsilon>0$. Choose $1/20+\varepsilon<1/16$. A prime plane contains an arc of its order, for example the affine graph of $x^2$. Each root $n$ accounts for $2n$ point counts, so an exceptional set of $o(N)$ roots up to $N$ accounts for $o(N^2)$ point counts. Discarding the strip within $M+2$ of the endpoints and the square also costs $o(N^2)$. [Jia, theorem on p. 21](https://doi.org/10.4064/aa-76-1-21-84)

For the upper bound on $b(v)$, suppose instead that $b(v)\ge n-d_0-\delta+1$. The embedding theorem with $c=d_0+1$ gives a plane of order $r=n+j$, with $d_0\le j\le d_0+2$. Its polynomial threshold of degree at most 30 is satisfied uniformly since $v\asymp n^2$ and $30/16<2$. Its order is at least $n$ by point count. Put $w=v-n^2$. The number of holes, or points outside the embedded design, is $H=(2j+1)r+1-j^2-w$. Every exceptional line has at most one design point and at least $r$ holes. Any $h$ such lines require at least $hr-\binom h2$ holes and cover at most $hr+1$ points. [Shrikhande–Singhi, Theorem 1.1](https://doi.org/10.1007/BF02579251)

If $w=-m<0$, there are at most $2j+1$ exceptional lines, since $m+j^2+3j+2<r$. Their union misses some hole since $m>j^2$. When $w=s>0$, there are at most $2j$ exceptional lines since $s>j^2+j+1$, and their union misses some hole since $r-j^2-s>0$. All these strict inequalities follow from the margin $M$ and the bound on $j$. Through an uncovered hole every line traces a block, and the $r+1$ traces partition the design points. Thus
```math
b(v)\le\left\lfloor\frac{v}{r+1}\right\rfloor
=n-j-1+\left\lfloor\frac{(j+1)^2+w}{r+1}\right\rfloor
=n-j-\delta\le n-d_0-\delta.
```
This contradicts the assumed improvement.

For the other bound, take the plane with arc $A$ at order $q=n+d_2$. At least $1+q(q-1)/2$ lines miss $A$, by counting incidences and pairs. Some pencil therefore contains at least $(1/2-o(1))q$ empty rays. Write $V(q)-v-1=hq+s$, $0\le s<q$. We have $h=O(d_2+1)=o(q)$. For $h\ge1$ remove the center, the other points on $h$ rays disjoint from $A$, and any $s$ points of $A$. Every surviving line has at least $q+1-h-2=\lceil v/q\rceil-2$ points. For $h=0$ delete $s+1$ arc points directly to obtain the same bound. Finally $v=(n-d_2)q+d_2^2+w$. Under the margin assumptions the ceiling of $(d_2^2+w)/q$ is zero below the square and one above it. The traces realize at least $n-d_2-\delta$ as claimed. [Pencil construction](constant-and-gaps.md#the-two-bounds)

## Arithmetic and the limiting proportions

Apart from a set of roots $n$ of density zero, the Bruck–Ryser condition supplies $d_0\ge a(n)$, where $a=0$ for $n\equiv0,3\pmod4$, $a=1$ for $n\equiv2\pmod4$, and $a=2$ for $n\equiv1\pmod4$. Indeed a plane order congruent to one or two modulo four must be a sum of two squares. These sums form a set of density zero, as does its translate. For an elementary sieve proof, for each prime $p\equiv3\pmod4$ exclude the $p-1$ residue classes modulo $p^2$ with exact valuation one. The CRT gives upper density at most the product of the factors $1-(p-1)/p^2$ over any finite set of these primes. Their reciprocal sum diverges, so the products tend to zero. Apply the condition to $n$ and, in residue one, to $n+1$. [Bruck and Ryser](https://doi.org/10.4153/CJM-1949-009-2)

Within a shell write $z=\sqrt v-n$. Uniformly for $|w|\le n+1$, we have $z=w/(2n)+O(1/n)$. The lower bound already proved gives $e(v)\ge a(n)+\delta+z$ on the retained sizes. For either sign of $w$, the point counts give a mesh of spacing $1/(2n)$ up to a uniform $O(1/n)$ error. Above the square $\delta+z$ ranges from one to $3/2$, below it from $3/2$ to two. Together these meshes converge to uniform measure on $[1,2]$. The four root residue classes each account for one quarter of point counts in the limit, by summing the shell lengths $2n$. The final incomplete shell contributes $O(\sqrt X)$ points. These proportions give the stated lower density formula. Averaging the bounded lower estimate itself gives $3/2+(0+0+1+2)/4=9/4$.

The bound describes the frequency of failure of small constants. Proving unbounded deficits, or proving that a larger fixed constant always works, still requires additional control on actual plane orders and their point sets.
