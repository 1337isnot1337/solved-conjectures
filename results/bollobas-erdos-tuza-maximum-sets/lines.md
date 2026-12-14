# Almost all vertices may be needed to hit maximum independent sets

**Theorem.** There are absolute constants $C,A>0$ such that for every $2\le s\le n$ there is an $n$-vertex graph $G$ with

```math
 \alpha(G)=s,\qquad n-h(G)\le C n^{2/3}s^{1/3}(\log(2s))^A .
```

Here $h(G)$ is the fewest vertices meeting all independent sets of size $\alpha(G)$. In the complement this gives the **uniform** Erdős–Rogers bound

```math
 f_{s,s+1}(n)\le C n^{2/3}s^{1/3}(\log(2s))^A .
```

Indeed $f_{s,s+1}(n)$ minimizes, over $K_{s+1}$-free graphs of order $n$, the largest order of an induced $K_s$-free subgraph. For the complement of $G$ that largest order is exactly $n-h(G)$.

In particular, given any fixed $B>0$, there is $E>0$ such that for all sufficiently large $n$ and **every** $2\le s\le n/(\log n)^E$ one can have

```math
 \alpha(G)=s,\qquad h(G)\ge n-n/(\log n)^B .
```

Take $E>3(A+B)$. For [Hàn, Rödl and Szabó’s density Folkman conjecture](density-folkman.md), take the complement and choose the order to be the clique size times a sufficiently large power of its logarithm.

This puts the independence number within a power of the logarithm of the order even when the hitting number has to be almost the entire order. The conjecture for a fixed positive independence ratio [remains open](https://github.com/1337isnot1337/solved-conjectures/issues/1631). At fixed $s$ much stronger estimates are known. See [sources and comparisons](lines-review.md).

## 1. A graph to place at each point

By the [coloring lemma](coloring.md) there is an integer $r=(\log(2s))^{O(1)}$ and a graph $F$ satisfying

```math
 \alpha(F)=s,\qquad h(F)\ge s/r,\qquad
 V(F)=C_1\sqcup\cdots\sqcup C_r ,
```

where each $C_i$ is independent of size **exactly** $s$. To see this, split each original color class into pieces of size at most $s$. At most the original number of colors plus the order divided by $s$ pieces suffice. Pad each piece to size $s$ with new vertices joined to all vertices outside the piece, including new vertices of other pieces. An independent set containing a new vertex stays in its piece. Hence the optimum remains $s$ and all the original maximum sets remain maximum. Increase $r$ as needed by adding whole pieces. For the bounded exceptional values of $s$ take $s$ such pieces completely joined across pieces, so a single absolute polylogarithmic bound applies throughout.

Our construction adapts the generalized quadrangle method of [Dudek and Rödl](https://doi.org/10.1007/s00493-011-2626-3). Their graphs use blow-ups of cliques. We will place copies of color classes of $F$ in such a way that even a small surviving fraction contains a full optimum. It is essential that every set meeting all optima of $F$ has many vertices.

## 2. Geometry and graph

Let $q$ be a power of two, $d=q+1$ and $t=(q+1)(q^2+1)$. In the four-dimensional vector space over $\mathbf F_q$ fix a nondegenerate alternating form, for example

```math
 x_1y_2-x_2y_1+x_3y_4-x_4y_3 .
```

Take the one-dimensional subspaces as points and the two-dimensional totally isotropic subspaces as lines, with incidence by containment. There are $t$ points. Every point $P$ lies on $d$ lines by counting the one-dimensional subspaces of $P^\perp/P$. Each line contains $d$ points, so there are also $t$ lines. Any two points are together on at most one line, and they are together precisely when orthogonal, for distinct points.

A point outside a line is collinear with exactly one point on it. Indeed the line equals its own orthogonal complement, so its intersection with the orthogonal subspace of the outside point has dimension one. Consequently **pairwise intersecting lines are concurrent**. If two meet at $P$ and a third meets both away from $P$, the outside point $P$ would be collinear with two points of the third line.

Put $s$ vertices on each line, with no edges within that line. For every incidence $(P,\ell)$ choose a color $i\in[r]$ and biject the vertices on $\ell$ to $C_i$ at $P$. Denote the resulting map on all vertices on lines through $P$ by $\phi_P$. Give vertices on two different lines these adjacencies.

* If the lines are disjoint, join the vertices.
* If the lines meet at $P$, join the vertices when their images under $\phi_P$ coincide or are adjacent in $F$.

The choices at different points are unconstrained. Within a single line the map at any of its points is injective with independent image. Thus at each point an independent set maps injectively to an independent set of $F$, and any independent set of available images lifts by choosing one available preimage of each. By concurrence the global independence number is at most $s$. Our task is to keep $s$ even in every sufficiently large vertex subset.

## 3. A variance estimate

Write $M$ for the point-by-line incidence matrix. For a vector $z$ indexed by the lines with $\sum_\ell z_\ell=0$ we have

```math
 \|Mz\|_2^2\le 2q\|z\|_2^2 .
```

In fact let $D$ be the symmetric point matrix recording orthogonality, with ones on its diagonal. Then $MM^\top=q I+D$. Two distinct points have $q+1$ common orthogonal points by intersecting the two orthogonal hyperplanes. A point has $q^2+q+1$ orthogonal points. Hence $D^2=q^2 I+(q+1)\mathbf 1\mathbf 1^\top$. On the subspace perpendicular to the constants $D$ has norm $q$. Since both row and column sums of $M$ are $d$, the claimed bound follows by taking the squared singular values there.

Suppose a set $W$ of vertices has density $\rho$ among the $ts$ vertices. Put $a_\ell=|W\cap\ell|/s$, identifying a line with its vertices in this notation. For $z_\ell=a_\ell-\rho$ the sum of squares is at most $\rho t$. Thus at most $8q t/(\rho d^2)$ points have $\sum_{\ell\ni P}a_\ell<\rho d/2$, for $\rho>0$.

## 4. Assigning the colors uniformly over every profile

Put

```math
 T=10^4 r^2\log(2rs),\qquad \eta=T/d,
```

using natural logarithms, and assume $\eta\le1$. We will ensure every $W$ of density $\rho\ge\eta$ contains an independent $s$-set. First consider its **profile** $(a_\ell)_\ell$. There are at most $(s+1)^t$ profiles.

Choose the color at each incidence independently and uniformly. For a fixed profile at most $t/8$ points fail the lower bound $\rho d/2$ from Section 3. At every other point and for each color $i$ the expectation of

```math
 S_{P,i}=\sum_{\ell\ni P:\ \mathrm{color}(P,\ell)=i}a_\ell
```

is at least $\rho d/(2r)$. By the multiplicative Chernoff lower tail for independent variables in $[0,1]$, the probability that some color at this point has $S_{P,i}<\rho d/(4r)$ is at most $r\exp(-T/(16r))$. The point events are independent because the colors were chosen on incidences. The probability that some profile has at least $t/4$ such failures among its eligible points is at most

```math
 (s+1)^t 2^t \big(r\exp(-T/(16r))\big)^{t/4}<1 .
```

Fix colors so every such profile has at least $t/2$ good points, meaning the lower bounds hold there for all $r$ colors. No choices of bijections were used.

## 5. Assigning the bijections uniformly over every set

Now take the bijections independently and uniformly at all incidences. Fix an actual set $W$ of density $\rho\ge\eta$, and a good point $P$ of its profile. If the images of $W$ there contain no maximum independent set of $F$, the missing images hit all maximum sets. They contain some $U\subseteq V(F)$ of size $u=\lceil s/r\rceil$. For fixed $U$ put $u_i=|U\cap C_i|$.

At a line of color $i$ the probability of missing the specified $u_i$ images is at most $(1-a_\ell)^{u_i}\le\exp(-a_\ell u_i)$ by sampling without replacement, with the factor taken to be 1 when $u_i=0$. The probability of missing all of $U$ at $P$ is therefore at most

```math
 \exp\Big(-\sum_i u_i S_{P,i}\Big)
 \le\exp(-Tu/(4r)).
```

There are at most $(ers/u)^u\le(er^2)^u$ choices of $U$. The probability that $P$ fails for $W$ is thus at most $\exp(-Ts/(8r^2))$. For fixed $W$ these events again use independent randomness at different points, even where they involve the same physical vertices. The probability of any counterexample is at most

```math
 2^{ts}\exp(-Tst/(16r^2))<1 .
```

This second union bound counts **subsets**, where the first counted only profiles. In particular we never need to pay for $2^s$ subsets of one line in a probability estimate based on its single color. The resulting graph $G_0$ on $n_0=ts$ vertices has independence number $s$ and $n_0-h(G_0)\le\eta n_0$.

## 6. Arbitrary orders

When possible choose the largest power of two $q\ge2$ with $s(q+1)(q^2+1)\le n$. Then $q\asymp(n/s)^{1/3}$. If no such $q$ exists, or $q+1<T$, the theorem is trivial with sufficiently large absolute constants. Indeed $n=O(sT^3)$ and a disjoint union of $s$ nonempty cliques can realize $\alpha=s$.

Otherwise replace every vertex of $G_0$ by a clique of size $\lfloor n/n_0\rfloor$ or $\lceil n/n_0\rceil$, making the total exactly $n$. Join the cliques completely across each original edge. The optimum is unchanged, and any subset with no independent $s$-set projects to a subset with the same avoidance property in $G_0$. Its size is at most

```math
 \lceil n/n_0\rceil \eta n_0\le 2\eta n
 \ll n^{2/3}s^{1/3}T .
```

Since $T$ is at most a fixed power of $\log(2s)$ times an absolute constant, this proves the theorem. $\square$
