# A 3-graph that forces many positive weights

[Interval proof](PROOF.md) · [Cut proof](CUTS.md) · [Source comparison and audit](REVIEW.md) · [Optional checks](check.py)

All weights are nonnegative and have finite support. For a 3-graph $`H`$ write $`P_H`$ for the sum of the edge products, and $`\lambda(H)`$ for its supremum at total weight one. In particular a single edge has value $`1/27`$. Supremums need not be attained.

**Selector lemma.** There is a countable simple 3-graph $`S`$, with distinct vertices $`v_1,v_2,\ldots`$, and a constant $`c>0`$ such that

```math
\frac{11}{6}\le27\sigma\le\frac{351}{190}\lt\frac{37}{20},
\qquad \sigma=\lambda(S).
```

For every positive integer $`N`$ and every weighting of total one,

```math
\sigma-P_S\le cN^{-12}
\quad\Longrightarrow\quad
x_{v_j}\ge c N^{-4}\quad(1\le j\le N).
```

This lemma supplies the vertices that control the cuts in the second construction. Sections 1 and 2 also give the bounds used in the interval proof, which allows a different terminal graph at selected vertices.

## 1. A binary tree

Use one vertex for each finite binary string, with the empty string as root. At each vertex include all triples consisting of that vertex and one of the following pairs.

* One vertex from each child subtree.
* In either child subtree, its root and any one of its proper descendants.

Each edge determines its shallowest vertex, and the three choices of pair are disjoint. Call this 3-graph $`T`$. At total mass one let $`t`$ be the mass of its root, $`a,b`$ the two child subtree masses and $`s=a+b=1-t`$. Let $`u,v`$ be the root fractions in the two child subtrees. Write $`P_L,P_R`$ for their values after normalizing each to mass one. Terms from an empty subtree are taken to be zero. The recursion is

```math
P_T=t\left(ab+a^2 u(1-u)+b^2 v(1-v)\right)+a^3 P_L+b^3P_R. \qquad (1)
```

### An upper bound with a penalty at the root

Set

```math
g=\frac1{15},\qquad A(t)=g-\frac1{10}(t-1/5)_+^2,
\qquad x_+=\max(x,0).
```

We claim $`P_T\le A(t)`$. This is an induction on the maximum occupied depth. The one-vertex case holds since $`A(1)>0`$. Given the bound for each child, complete the square to get

```math
t u(1-u)+a A(u)
\le\frac t4+ag-\frac{9at}{100(10t+a)} .
```

Indeed this subtracts a lower bound for $`t(u-1/2)^2+(a/10)(u-1/5)_+^2`$. Below $`1/5`$ that expression can only decrease by moving up to $`1/5`$. For $`t=a=0`$ use zero for the fraction. Replacing $`a`$ in the denominator by $`s`$ weakens the bound. Applying both child estimates in (1) gives

```math
P_T\le \frac{ts^2}4+\frac{tab}{2}+
\left(g-\frac{9t}{100(1+9t)}\right)(s^3-3abs).
```

This bound is affine in $`ab`$ on $`[0,s^2/4]`$. At the right endpoint discard the negative correction to $`g`$. It suffices to check

```math
\begin{aligned}
U(t)&=\frac{ts^2}{4}+\left(g-\frac{9t}{100(1+9t)}\right)s^3\le A(t),\\[2pt]
V(t)&=\frac{3ts^2}{8}+\frac{gs^3}{4}\le A(t).
\end{aligned}
```

Here is a short expansion check. For $`p=(1+9t)(A-U)`$ use degree $`d=4`$, and for $`p=A-V`$ use $`d=3`$. The entries in the last column are the coefficients in ascending order of

```math
M(1+w)^d p\left(\frac{l+rw}{1+w}\right).
```

| Polynomial | $`[l,r]`$ | $`M`$ | Coefficients |
| --- | --- | --- | --- |
| $`(1+9t)(A-U)`$ | $`[0,1/5]`$ | 93750 | 0, 750, 675, 1190, 1004 |
| $`(1+9t)(A-U)`$ | $`[1/5,1]`$ | 46875 | 502, 7660, 36600, 64100, 1250 |
| $`A-V`$ | $`[0,1/5]`$ | 15000 | 750, 1275, 720, 152 |
| $`A-V`$ | $`[1/5,1]`$ | 1875 | 19, −75, 255, 5 |

The only negative entry is harmless since $`19-75w+255w^2>0`$ by its discriminant. This proves both bounds for $`w\ge0`$, and at the endpoints by continuity. This finishes the induction.

## 2. A parent that forces a split

Consider the objective on the tree of total mass one

```math
P_T+\kappa t(1-t),\qquad \kappa\ge3/4 .
```

We show that a weighting within $`10^{-5}`$ of its supremum satisfies

```math
\frac{37}{100}\lt t\lt\frac{13}{20},
\qquad \frac1{12}\lt a,b\le\frac{4t}{3}.
\qquad (2)
```

For fixed $`t`$, choosing equal child masses and internal root fractions $`1/2`$ gives the lower bound

```math
L(t)=\frac{3ts^2}{8}+\frac{3s^3}{256}
```

for the unpenalized value. In fact each child with root fraction $`1/2`$ can itself attain at least $`3/64`$ by using two equal grandchild subtrees with half their mass at their roots. This is a finite test.

Put $`q=9/20`$. Then $`L(q)=108537/2048000`$. For $`t`$ outside $`(7/20,13/20)`$, the test beats the upper bound $`g+\kappa t(1-t)`$ by at least

```math
L(q)+\frac34\left(q(1-q)-\frac7{20}\frac{13}{20}\right)-g
=\frac{8171}{6144000}>10^{-5}.
```

In the remaining range, discarding the root penalty in each child in (1) gives

```math
P_T\le V(t)-\frac{(a-b)^2}{4}\left(\frac t2-3gs\right).
```

The parenthesis is positive and $`V`$ is decreasing here. If $`t\le37/100`$, the same test beats this upper bound including the external term by at least

```math
L(q)+\frac34\left(q(1-q)-\frac{37}{100}\frac{63}{100}\right)-V(7/20)
=\frac{115703}{30720000}>10^{-5}.
```

Finally, if $`\lvert a-b\rvert\ge s/2`$, the loss compared to the test $`L(t)`$ at the **same** root mass is at least

```math
\frac{s^2}{16}\left(\frac t2-3gs-4(g-3/64)s\right)>10^{-5}.
```

For the last inequality use $`s\ge7/20`$, $`s\le63/100`$ and $`t\ge37/100`$. Hence each child has between $`s/4`$ and $`3s/4`$ of the total mass. In particular each has more than $`1/12`$, and the parent root mass divided by either child mass exceeds $`3/4`$. This proves (2).

## 3. Attaching the tree

A large unanchored tree could place its weight inside a deep subtree, leaving the early vertices unused. We attach a new vertex $`z`$ and ten other vertices. Partition all vertices except $`z`$ into twelve parts, the ten singletons, the root of $`T`$, and its proper descendants. Use the edges of $`T`$ and all triples through $`z`$ whose other two vertices lie in different parts. This is $`S`$.

We also write $`z`$ for the new vertex's weight and put $`s=1-z`$. Let $`x`$ be the total tree weight, and $`t`$ its root fraction. The twelve-part cone alone gives $`27\sigma\ge 11/6`$ by taking $`z=1/3`$ and equal part weights. By the sum of squares bound on the ten singletons,

```math
P_S\le z\left(\frac{s^2}{2}-\frac{(s-x)^2}{20}
-\frac{x^2}{2}+x^2 t(1-t)\right)+x^3A(t). \qquad (3)
```

Suppose $`x\ge4z/3`$. Drop the term in $`(s-x)^2`$. For fixed $`z,t`$ the remaining expression has the form constant minus a nonnegative multiple of $`x^2`$ plus a positive multiple of $`x^3`$. Its maximum on $`[4z/3,s]`$ is at an endpoint.

* At $`x=s`$, the bound is $`zs^2t(1-t)+s^3A(t)\le U(z)\le g`$ by the same completion of the square as in Section 1.
* At $`x=4z/3`$, use $`A(t)\le g`$ and $`t(1-t)\le1/4`$. The bound is at most
  $`f(z)=z(1-z)^2/2-116z^3/405`$.
  This cubic is concave on $`[0,1]`$. Its tangent at $`11/40`$ has slope $`-667/432000`$ and intercept $`1729937/25920000\lt11/162`$.

Both endpoints are bounded strictly below $`11/162`$ by a fixed margin. Thus every sufficiently close approximation to $`\sigma`$ has $`x\lt4z/3`$. Also $`x`$ is bounded below by a positive constant in such approximations. Indeed at $`x=0`$ the right side of (3) is at most $`(9/10)(2/27)=1/15`$ and the bound is continuous on a compact set.

For $`x\le4z/3`$, (3) is at most

```math
z\left(\frac{s^2}{2}-\frac{(s-x)^2}{20}-\frac{29x^2}{180}\right)
\le\frac{zs^2}{2}\left(1-\frac{1}{10+90/29}\right).
```

Maximizing $`zs^2`$ gives $`27\sigma\le351/190`$ as claimed.

## 4. Propagation down the tree

Fix a near-maximizer with $`x\ge x_0>0`$ and $`z/x>3/4`$ as above. If we keep $`x`$ fixed and redistribute the weight inside the tree, the variable part of the actual polynomial is exactly

```math
x^3(P_T+(z/x)t(1-t)),
```

with the tree normalized to mass one. At a proper subtree of mass $`m>0`$, the same formula holds with $`x`$ replaced by $`m`$ and $`z`$ by the weight of the immediate parent's vertex. Indeed the parent uses the subtree total in the cross product of its two children, and uses its root times its remaining mass in the other term of (1). More distant ancestors see only totals unchanged by the redistribution.

If the global deficit is at most $`10^{-5}m^3`$, the normalized conditional objective is within $`10^{-5}`$ of its supremum. Otherwise a finite replacement would raise the value past $`\sigma`$. Thus (2) applies whenever the ratio from the parent is at least $`3/4`$. It propagates this same ratio to both children.

List the vertices of $`T`$ in breadth-first order, beginning with the root. The first $`N`$ have depth at most $`\lfloor\log_2 N\rfloor`$. Along every path to them, repeated application of (2) supplies subtree masses at least

```math
x_0\,12^{-\lfloor\log_2 N\rfloor}\ge x_0 N^{-4}.
```

This induction is justified from the root onward if the initial deficit is at most $`10^{-5}x_0^3 N^{-12}`$. Each indicated vertex itself has mass at least $`(37/100)x_0N^{-4}`$. Reducing the common positive constant to include the initial near-maximizer condition proves the selector lemma. $`\square`$
