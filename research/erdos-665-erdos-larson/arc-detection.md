# Reading the largest arc from optimal block sizes above a square

Let $a(q)$ be the largest size of a point set with no three collinear among all projective planes of order $q$, with $a(q)=0$ if no such plane exists. Let $b(v)$ be the optimal minimum block size over all nontrivial pairwise balanced designs. For every sufficiently large integer $q$ and **every** integer $4\le s\le q-3$,
```math
 b(q^2+s)\le q-1,\qquad
 b(q^2+s)=q-1\quad\Longleftrightarrow\quad a(q)\ge q+1-s.
```

Thus the offsets attaining $q-1$ in this interval form a terminal interval, possibly empty. At $s=q-3$ the test detects existence of a plane of order $q$, since every plane contains a quadrangle. At $s=4$ it detects an arc of at least $q-3$ points. The endpoint restrictions are sharp: neighboring orders can supply the asserted minimum at both excluded neighbors even when order $q$ is impossible.

## Forcing the ambient order

Put $v=q^2+s$. Suppose a design of minimum at least $q-1$ exists. Shrikhande and Singhi's embedding theorem applies with $c=2$ and puts it in a plane of order $r=q+d$, $0\le d\le3$. The lower bound follows from $v>V(q-1)$ and the upper one from $\lfloor\sqrt v\rfloor=q$, where $V(z)=z^2+z+1$. Every ambient line meeting the design at least twice traces a block. [Embedding theorem](https://doi.org/10.1007/BF02579251)

The number of holes is $H=(2d+1)r+1-d^2-s$. An exceptional line contains at most one design point and hence at least $r$ holes. Eight exceptional lines would require at least $8r-28$ holes, exceeding $H$ for large $q$. There is therefore a retained point on no exceptional line: all exceptional lines together cover at most seven retained points. Its pencil partitions the other $v-1$ retained points into $r+1$ parts of size at least $q-2$. Consequently
```math
 v\ge 1+(q+d+1)(q-2).
```
For $d=3$ this contradicts $s\le q-3$. For $d=2$ it contradicts $s\le7$ for large $q$.

It remains to exclude $d=1$ for $s\ge4$ and $d=2$ for $s\ge8$. In both cases $s>d^2+d+1$. There cannot be $2d+1$ exceptional lines, since their required hole count $(2d+1)r-\binom{2d+1}{2}$ would exceed $H$. At most $2d$ lines together cover at most $2dr+1$ points, leaving at least $r-d^2-s>0$ holes outside them. The strict positivity follows even at $s=q-3$. Every line through such a hole traces a block. These blocks partition all design points, so
```math
 v\ge(r+1)(q-1)\ge(q+2)(q-1)=q^2+q-2,
```
contrary to the upper limit on $s$. Only $r=q$ remains.

In this plane there are exactly $q+1-s$ holes, between four and $q-3$. All ambient lines are ordinary, and the minimum is at least $q-1$ precisely when the holes have no collinear triple. Any two holes lie on a line whose trace has size at most $q-1$, proving the universal upper bound. Conversely, given an arc of the required size, deleting that many of its points gives the asserted minimum.

## Both neighboring offsets can fail

Take arbitrarily large primes $p\equiv31\pmod{36}$ and set $q=p-1$. There is no plane of order $q$: it is two modulo four and is divisible exactly once by three, violating Bruck–Ryser. But a plane of order $p=q+1$ exists. [Bruck and Ryser](https://doi.org/10.4153/CJM-1949-009-2)

At $s=3$, choose three lines in this plane forming a triangle. Retain one private point on each and delete the rest of their union. The union originally has $3p$ points, so exactly $3p-3$ are deleted and $q^2+3$ retained. Other lines lose at most three points, leaving at least $p-2=q-1$.

At $s=q-2$, delete a pencil center and the other points on two of its lines. This leaves $p(p-1)=q^2+q$ points. Delete two further points on a third ray. That ray retains $p-2=q-1$ points; other lines lose at most one additional point and still contain at least $q-1$ whenever their trace is nonempty. This supplies $q^2+q-2$ points without a plane of order $q$.

## A version for general bounded intersections

Fix $K\ge2$. If there is no projective plane at any of the orders $q+1,\ldots,q+K-2$, then for $B_K\le s\le q-B_K$, and all sufficiently large $q$, a design at $q^2+s$ with minimum at least $q+1-K$ exists if and only if a plane of order $q$ has $q+1-s$ points with at most $K$ on each line. Here one may take $B_K=(K+2)^2+2$.

Indeed the embedding theorem with $c=K$ first gives $0\le d\le K+1$. If $d\ge1$, the choice of $B_K$ guarantees $s>d^2+d+1$ and $r-d^2-s>0$. The same hole argument gives $q^2+s\ge(q+d+1)(q+1-K)$. For $d\ge K-1$ the right side is at least $(q+K)(q+1-K)=q^2+q-K(K-1)$, a contradiction. All remaining positive $d$ are excluded by the hypothesis. In order $q$ there are fewer than $q$ holes, all lines are ordinary, and the block-size condition is exactly the stated line-intersection bound. The reverse implication follows by deletion. For general $K$ the gap hypothesis is additional information, so this does not answer the full conjecture.
