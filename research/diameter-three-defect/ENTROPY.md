# Six-cycle entropy and the diameter-three Moore defect

[Issue #1499](https://github.com/1337isnot1337/solved-conjectures/issues/1499) · [Sources and verification](README.md)

**Theorem.** Let $`G`$ be a finite simple graph of maximum degree at most $`d`$ and diameter at most three. As $`d\to\infty`$, its defect satisfies

```math
f=1+d+d(d-1)+d(d-1)^2-|V(G)|
\ \ge\ (1-o(1))(d/8)^{3/4}.
```

This is partial progress towards the linear lower bound asked for by [Garbe, p. 21](https://arxiv.org/pdf/2611.26037#page=21). The spectral part uses his shifted determinant. The extra ingredient is a bound on the second moment of the entries of the defect matrix that works for arbitrary multiplicities.

## 1. The defect matrix

It suffices to consider sequences with $`f=O(d^{3/4})`$, since any sequence violating the claimed lower bound has a subsequence in this range. Put $`n=|V(G)|`$, $`z=d-1`$. We have $`n\sim d^3`$.

The graph is $`d`$-regular for all sufficiently large $`d`$. A root with one fewer neighbor costs at least $`1+z+z^2`$ places in the nonbacktracking walk count, and walks of length at most three from the root must cover every vertex. The girth is at least five. Indeed, on a triangle or quadrangle take two vertices splitting the cycle into arcs of length at most two each. Extending each arc at the second vertex by the same edge outside the cycle gives a pair of walks to a common endpoint. These pairs cost at least $`d-2`$ places.

Write $`A`$ for the adjacency matrix and $`J`$ for the all-ones matrix. Put

```math
F(X)=X^3+X^2-2zX-z,\qquad E=F(A)-J,\qquad
s=\frac1n\sum_{x,y} E_{xy}^2.
```

The matrices for nonbacktracking walks of lengths zero through three are $`I,A,A^2-dI,A^3-(2d-1)A`$. Thus $`E`$ is a symmetric nonnegative integer matrix with row sums $`f`$. Each nonprincipal adjacency eigenvalue $`\lambda`$ has a corresponding eigenvalue $`\mu=F(\lambda)`$ of $`E`$ with $`|\mu|\le f`$.

## 2. Ordered six-cycles

We prove

```math
s\le (1+o(1)) f^{4/3}+o(d). \tag{1}
```

For an ordered pair $`x,y`$, let $`w_{xy}`$ count the three-edge nonbacktracking walks from $`x`$ to $`y`$. These are simple paths. There is at most one shorter walk by the girth, so $`w_{xy}`$ is $`E_{xy}`$ or $`E_{xy}+1`$. Two distinct three-paths between the same ordered endpoints have disjoint interiors. A shared first or last edge would produce a four-cycle, and a shared interior vertex in opposite positions would give a triangle.

Let $`T`$ count ordered simple six-cycles, with starting point and direction specified. Choosing the two three-paths in order is equivalent to choosing such a cycle. Therefore

```math
T=\sum_{x,y}w_{xy}(w_{xy}-1),\qquad |T-ns|\le nf. \tag{2}
```

Take $`b=\lceil d^{1/8}\rceil`$. Keep the cycles with $`E_{xy}\ge b`$ for **each** of the three pairs of opposite vertices. For any one prescribed pair of positions the number discarded by that pair is at most

```math
\sum_{E_{xy}\lt b} w_{xy}(w_{xy}-1)\le b\sum_{x,y} E_{xy}=bnf.
```

Thus the number $`T'`$ retained satisfies $`T-T'\le3bnf=o(nd)`$.

If $`T'\gt0`$, choose a retained ordered cycle $`X_0,\ldots,X_5`$ uniformly. The law is invariant under cyclic shift. With natural logarithms and Shannon entropy, put

```math
h_j=H(X_j\mid X_0,\ldots,X_{j-1}),\qquad 1\le j\le5.
```

These quantities are nonincreasing. Dropping the conditioning on $`X_0`$ can only increase entropy, and cyclic symmetry shifts the remaining expression down one index. Also $`h_5=0`$ since $`X_4`$ and $`X_0`$ have at most one common neighbor.

For every value $`x`$ of $`X_0`$, the number of possible triples $`X_1,X_2,X_3`$ is at most

```math
\sum_{y:E_{xy}\ge b} w_{xy}
\le (1+1/b)\sum_y E_{xy}=(1+1/b)f.
```

By the entropy bound by log support size, $`h_1+h_2+h_3\le\log((1+1/b)f)`$. The chain rule now gives

```math
\log T'=H(X_0)+\sum_{j=1}^4 h_j
\le\log n+\tfrac43\log((1+1/b)f).
```

The resulting upper bound $`T'\le n((1+1/b)f)^{4/3}`$ holds also at $`T'=0`$. This proves (1) by (2). Requiring the threshold on all three pairs is important for the shift invariance.

## 3. The shifted determinant

We give details of the spectral estimate to track the constant in the multigraph setting. The method is from [Garbe, Sections 3–4](https://arxiv.org/pdf/2611.26037#page=7). We will show

```math
s\ge(1/8-o(1))d. \tag{3}
```

We count eigenvalues with multiplicity. In the variable $`x=\lambda/\sqrt z`$, the equation is

```math
x^3-2x+z^{-1/2}(x^2-1)=\mu z^{-3/2}.
```

Since $`|\mu|\le f=O(d^{3/4})`$, the three simple roots of $`x^3-2x`$ give one middle cluster $`\lambda=O(1)`$ and two outer clusters $`\lambda=\pm\sqrt{2z}+O(1)`$. Indeed all solutions stay bounded in the $`x`$ variable, so the equation gives $`|x^3-2x|=O(z^{-1/2})`$ and the roots are separated. Write $`m`$ for the number of middle eigenvalues and $`p=n-1-m`$ for the number of outer ones. Since $`\mathop{\mathrm{tr}} A^2=nd`$, subtracting the principal term $`d^2`$ gives

```math
nd-d^2=2zp+O(n\sqrt d),\qquad
m/n=1/2+O(d^{-1/2}),\quad p/m=1+O(d^{-1/2}).
```

The integer matrix $`2A+I`$ has nonzero determinant since $`-1/2`$ cannot be an eigenvalue of an integer matrix. Its principal eigenvalue is $`2d+1`$, and its outer eigenvalues have absolute value at most $`\sqrt{8d}+O(1)`$. Thus

```math
\left(\prod_{\mathrm{middle}}|2\lambda+1|\right)^{1/m}
\ge(2d+1)^{-1/m}(\sqrt{8d}+O(1))^{-p/m}
=\frac{1-o(1)}{\sqrt{8d}}.
```

In the last step the exponent error times $`\log d`$ tends to zero. Now

```math
F(X)-1/8=(X+1/2)(X^2+X/2-2z-1/4).
```

In the middle cluster the absolute value of the second factor is $`2d+O(1)`$. Consequently the geometric mean of $`|\mu-1/8|`$ on this cluster is at least $`(1-o(1))\sqrt{d/8}`$. Its root mean square is at least as large. By the triangle inequality in the root mean square norm,

```math
\frac1m\sum_{\mathrm{middle}}\mu^2\ge (1/8-o(1))d. \tag{4}
```

To compare with the total energy use the nonnegative entries of $`A^2,E^2`$ and the diagonal $`d`$ of $`A^2`$. We obtain

```math
\begin{aligned}
dn s &\le \mathop{\mathrm{tr}}(A^2 E^2) \\{}
&= d^2 f^2 + \sum_{\mathrm{middle}}\lambda^2\mu^2
 + \sum_{\mathrm{outer}}\lambda^2\mu^2 \\{}
&\le d^2 f^2 + O(ns)+(2d+O(\sqrt d))\sum_{\mathrm{outer}}\mu^2.
\end{aligned}
```

By (4), $`s\ge(1/16-o(1))d`$ already, so $`d^2 f^2=o(dns)`$. It follows that at least a proportion $`1/2-o(1)`$ of $`ns`$ is on the outer clusters. The middle contribution is therefore at most $`(1/2+o(1))ns`$. Using (4) once more proves (3).

Combining (1) with (3) gives $`f^{4/3}\ge(1/8-o(1))d`$, as claimed.

## Limitation

The entropy argument controls the mean square of the multiplicities. It leaves open the possibility that a small set of large multiplicities dominates that mean. Proving a linear bound on the defect would require a further argument.
