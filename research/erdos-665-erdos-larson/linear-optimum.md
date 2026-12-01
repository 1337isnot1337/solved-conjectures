# The optimum over all fields at every size

Let $b_{\rm lin}(v)$ be the largest minimum block size among nontrivial pairwise balanced designs on $v$ points whose collinear triples have a representation in projective space over some division ring. The representing ring and dimension may depend on $v$. Let $q$ be the least prime power with $q^2+q+1\ge v$. For every sufficiently large $v$ we have
```math
\left\lfloor\frac v{q+1}\right\rfloor
 \le b_{\rm lin}(v)
 \le\left\lceil\frac v{q+1}\right\rceil.
```
Thus the unrestricted linear optimum is a rounding of the single ratio $v/(q+1)$ at **every size**, including sizes in the middle of an arbitrarily large gap between prime powers. Abstract designs for #665 need not have a linear representation.

## A direct inverse bound

Suppose a finite linear space on $v$ points, with every line proper, has minimum block size $k\ge0.999\sqrt v$ and is representable over a division ring. For all sufficiently large $v$ its points lie in a classical finite subplane of order $t\le1.11\sqrt v$. This step needs no prior embedding into a finite abstract plane and no absolute bound on $\sqrt v-k$.

Put $N=(v-1)/(k-1)$. At each point at most $N$ lines occur, since their other points partition the remaining $v-1$ points. Every line has at most $N$ points by projecting it onto the pencil of a point outside it. Choose any two lines $L,M$ through a point $O$ and remove $O$ from their traces, leaving coordinate sets $A,B$. Both sizes are at most $N$. A point $P$ outside them sees $|L|$ distinct rays to $L$ and $|M|$ distinct rays to $M$ out of at most $N$ rays. Except for $PO$, each common ray gives a pair of retained points projected to each other. There are at least $2k-N-1$ such pairs. For large $v$ the assumed lower bound on $k$ gives
```math
|A|,|B|\ge0.99N,\qquad 2k-N-1\ge0.98N,\qquad v-2N\ge0.99N^2 .
```
Therefore the two-axis group calculation in the [field-representation proof](field-representations.md#a-dense-restriction-forces-a-finite-subfield) applies with size parameter $N$. It uses just these cardinality and overlap inequalities until its comparison of the two plane orders. We only need the earlier conclusion: every point off the two axes lies in a finite classical subplane of order $t\le1.10N$. The points on the axes lie in it by taking two secants through each from off the axes. Such secants exist because each pencil has at most $N$ lines and each line has at most $N$ points, whereas there are $v-O(N)$ points off the axes. Finally $1.10N\le1.11\sqrt v$ for large $v$.

In this subplane fewer than $v$ lines meet the design at most once. Indeed the mean of a line intersection is $(t+1)v/(t^2+t+1)\gg\sqrt v$, and the variance sum is at most $tv=O(v^{3/2})$ by the plane incidence identity. Thus only $O(\sqrt v)$ such lines exist. Each contains at most one retained point. At some retained point all $t+1$ lines therefore trace blocks. Its pencil gives $v\ge1+(t+1)(k-1)$. Since $t$ is a prime power and its plane contains $v$ points we have $t\ge q$, proving the middle upper bound for any design with $k\ge0.999\sqrt v$.

## Construction in the next classical plane

The prime number theorem gives $q/\sqrt v\to1$ uniformly as $v\to\infty$. The whole plane works at $v=q^2+q+1$. Otherwise write $q^2+q-v=hq+s$ with $0\le s<q$, so $h=o(q)$. Take an arc of $q$ points in $\mathrm{PG}(2,q)$, for instance the affine graph of $x^2$. Some pencil has at least $(1/2-o(1))q$ rays disjoint from it, by averaging the number of disjoint lines. When $h\ge1$, remove the pencil center, the other $q$ points on each of $h$ disjoint-from-arc rays, and $s$ arc points. Every surviving line retains at least $q+1-h-2=\lceil v/q\rceil-2$ points. When $h=0$ delete $s+1$ arc points directly. The trace blocks remain proper and give the same lower bound. [Pencil and arc count](density.md#bounds-in-terms-of-two-plane-orders)

This construction has $k/\sqrt v\to1$. Consequently the direct inverse bound applies to an optimal representable design for every sufficiently large $v$. Its integer upper bound is precisely $\lceil v/(q+1)\rceil$.

We can also attain the lower rounding $\lfloor v/(q+1)\rfloor$ uniformly. First let $v\le q^2$ and write $v=q(q-h)-s$, with $0\le s<q$ and $h=o(q)$. If $s=0$, delete $h$ parallel affine lines from the affine plane. The minimum is at least $q-h$. If $1\le s\le h+1$, delete the same lines and then $s$ points on one surviving parallel line. That line retains $q-s\ge q-h-1$, while any other direction loses at most one further point. In these cases
```math
\left\lfloor\frac v{q+1}\right\rfloor
=q-h-1+\left\lfloor\frac{h+1-s}{q+1}\right\rfloor=q-h-1.
```
For $h+1<s<q$, the floor is $q-h-2$, which is already $\lceil v/q\rceil-2$. Above the square put $v=q^2+s$, $1\le s\le q+1$. Up to $s=q-1$ the floor is $q-1$, reached by the arc construction. For $s=q$ delete one point of the full plane, and for $s=q+1$ retain the full plane. Both attain at least the floor $q$.

In particular, when $q+1$ divides $v$, the formula gives the exact optimum with no geometric choice remaining. In all cases the optimal deficit from $\sqrt v$ differs from $\sqrt v-v/(q+1)$ by strictly less than one.

The [construction check](check_linear_rounding.py) computed every surviving line length in 1,120 explicit restrictions from eleven prime orders.
