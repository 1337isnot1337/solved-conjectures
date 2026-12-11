# A family with almost as many progressions as points

Here is a check that the separation hypothesis in the [three-round bound](switching.md) allows sets with progression count arbitrarily close to the extremal density. The width is fixed as the number of layers grows.

Fix $N=4001$ and any $L\ge3$. Index each layer by integers modulo $N$. Begin with the $N$ coordinate unit vectors $x_{0,i}$. For $j=1,\ldots,L$ set

```math
t_j=40^{L-j}\pmod N,\qquad
x_{j,i}=\frac{x_{j-1,i}+x_{j-1,i+t_j}}{2}.
```

Each step size is a unit modulo $N$, so the pairs at one step form a single cycle. Multiply all vectors by $2^L$ and read their coordinates as base $2^{L+2}$ digits to get integers. Every pair sum is digitwise without carries. Therefore equality of sums in the integer model is exactly equality of vector sums.

## No accidental triples or quadruples

Over the field of two elements the $N$ rows $2^j x_{j,i}$ for a fixed $j\ge1$ have just one nontrivial dependence, the sum of all rows. Indeed, each update on the scaled rows is multiplication by the identity plus a cyclic permutation matrix for a single $N$-cycle. Its left kernel consists of the constants, its image on row vectors is the even-sum subspace, and it is invertible on that subspace since $N$ is odd. This proves the assertion for the product too. In particular the points are distinct, by reducing any proposed equality modulo two after scaling by the largest level involved.

If four distinct points had equal pair sums, scale by $2^j$ for the largest level $j$ present. For $j\ge1$, reducing modulo two would give a dependence among between one and four distinct top rows. Level zero alone is independent. This proves weak Sidonicity.

In a nonconstant progression the same argument shows neither end can occur at the highest level, since the middle has coefficient two. Thus the middle is at a strictly higher level than both ends. Its defining parents are a pair summing to twice that middle, so weak Sidonicity makes them the unique pair. These are all the progressions. Two of them cannot share two points. Progressions from consecutive steps have at most the higher point of the earlier triple in common, and distinct pairs of one step meet in at most one point.

An equality of distances on four points either gives a four-distinct-point sum relation or comes from a progression. Two different progressions on these four points would share at least two points. Hence there is at most one repeated distance pair, as required.

## Windows

There are $n=(L+1)N$ points and $LN=n-N$ progressions. The endpoint graph consists of one $N$-cycle on each of layers zero through $L-1$ and $N$ isolated points at level $L$.

For a point at level $j\le L-3$, the next labels have offsets $0,-t_{j+1}$ in level $j+1$, separated by 40 steps of its cycle. The four labels two levels on have offsets $0,-40,-1600,-1640$ in units of $t_{j+3}$ in their cycle. All mutual cyclic distances there are at least 40. The windows of 32 edges are therefore disjoint, and the three groups lie in distinct layers. Exactly the last three layers fail the test.

In the [bound](README.md) one has $b=3N$, $z=N$ and no short odd cycles. The resulting Sidon subset has size at least $9n/16+18N/64$. The simpler sufficient condition $b\le4n/45$ also holds once $L\ge33$.
