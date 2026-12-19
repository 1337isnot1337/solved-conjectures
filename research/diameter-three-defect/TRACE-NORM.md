# Factoring repeated paths in graphs of diameter three

**Partial theorem.** Every finite simple graph of maximum degree at most $`d`$ and diameter at most three has order at most

```math
1+d+d(d-1)+d(d-1)^2-\Omega(d^{4/5}).
```

[Garbe's question, p. 21](https://arxiv.org/pdf/2611.26037v1#page=21) asks for a linear saving. His Theorem 1.3 gives exponent one half. The [previous six-cycle estimate](ENTROPY.md) gives three quarters. This proof keeps Garbe's shifted determinant and uses the **sum of singular values** of the defect matrix. A path with many alternatives forces several other paths to have repeated endpoints. Counting these repetitions twice gives a factorization with small trace norm.

## 1. The setting

Write $`n`$ for the order and $`f=1+d+d(d-1)+d(d-1)^2-n`$ for the defect. It suffices to consider $`f=o(d)`$ along a sequence with $`d\to\infty`$, since a failure of the theorem would give a sequence with $`f=o(d^{4/5})`$. For large $`d`$ the graph is regular of degree $`d`$ and has girth at least five. Indeed, a missing neighbor of a root costs at least $`1+(d-1)+(d-1)^2`$ places in its tree of nonbacktracking walks of length at most three. A triangle or quadrangle gives two arcs of length at most two between a pair of vertices. Appending the same edge outside the cycle at the far end gives a duplicate for each of at least $`d-2`$ distinct endpoints.

Let $`A`$ be the adjacency matrix, $`J`$ the all-ones matrix and $`z=d-1`$. Put

```math
F(X)=X^3+X^2-2zX-z,\qquad E=F(A)-J.
```

The entries of $`F(A)`$ count nonbacktracking walks of lengths zero through three, by [the walk identity](ENTROPY.md#1-the-defect-matrix). Hence $`E`$ is nonnegative with row sums $`f`$. Let $`w_{xy}`$ count ordered three-edge paths from $`x`$ to $`y`$. There is at most one shorter walk, so $`E_{xy}`$ is either $`w_{xy}`$ or $`w_{xy}-1`$.

Call a three-edge path **repeated** if $`w_{xy}\ge 2`$ for its endpoints. At any vertex $`a`$ there are at most $`2f`$ repeated paths starting there, since $`w\le 2(w-1)`$ for $`w\ge 2`$. Two distinct three-edge paths with the same ordered endpoints form a simple six-cycle. Sharing a first or last edge would give a four-cycle, and sharing an internal vertex in opposite positions would give a triangle.

## 2. Two lists at each vertex

Fix an integer $`t\ge1`$. At a vertex $`a`$ form two lists.

- Put a neighbor $`x`$ in $`L_a`$ when at least $`t^2`$ repeated paths start with $`a,x`$.
- Put $`y`$ in $`R_a`$ when some two-edge path $`a,b,y`$ can be extended by one edge to at least $`t`$ repeated paths. The intermediate vertex $`b=b_a(y)`$ is unique by the girth.

The prefixes partition the repeated paths out of $`a`$ at each length. In particular,

```math
|L_a|\le 2f/t^2,\qquad |R_a|\le 2f/t.
```

Let $`P_{xy}`$ count the three-edge paths $`x,a,b,y`$ with $`x\in L_a`$ and $`y\in R_a`$. For each $`a`$ the corresponding matrix is the rectangle $`L_a\times R_a`$ with entries $`x=b_a(y)`$ removed. This exclusion prevents immediate reversal, and a return from $`b`$ to $`x`$ would give a triangle. Thus

```math
\sum_{x,y}P_{xy}\le \sum_a |L_a||R_a|\le 4nf^2/t^3.
```

Write $`\|M\|_*`$ for the sum of the singular values. The indicator matrix of a rectangle has trace norm $`\sqrt{|L_a||R_a|}`$. In the removed matrix every column has at most one nonzero entry, so its rows are orthogonal. The sum of their Euclidean lengths is at most $`\sqrt{|L_a||R_a|}`$ by Cauchy–Schwarz. The triangle inequality gives

```math
\|P\|_*\le 2\sum_a\sqrt{|L_a||R_a|}\le 4nf/t^{3/2}. \tag{1}
```

## 3. The paths missed by the lists

Fix a path $`x,a,b,y`$ with $`w=w_{xy}>2t`$. Write the other paths as $`x,a_i,b_i,y`$. The $`a_i`$ are distinct and so are the $`b_i`$.

First, $`y\in R_a`$. For each $`i`$, the path $`a,b,y,b_i`$ is repeated because of $`a,x,a_i,b_i`$. There are $`w-1`$ such extensions.

Next, suppose that $`w_{b a_i}\ge t+1`$ for at least $`t`$ indices $`i`$. For each of them take $`t`$ alternatives $`b,u_j,v_j,a_i`$ to $`b,a,x,a_i`$. They have distinct $`v_j`$ for this $`i`$. Each gives a repeated path $`a,x,a_i,v_j`$ because $`a,b,u_j,v_j`$ has the same endpoints. Varying $`i`$ and $`j`$ gives at least $`t^2`$ different repeated paths beginning with $`a,x`$. Thus $`x\in L_a`$ and the given path contributes to $`P_{xy}`$.

Consequently every missed path at such a pair gives at least $`w-t\ge w/2`$ ordered six-cycles $`x,a,b,y,b_i,a_i`$ with $`w_{b a_i}\le t`$. A cycle with these ordered positions specifies the missed path and the alternative uniquely. Counting from the opposite pair $`b,a_i`$, the total number of these cycles is at most

```math
\sum_{u,v:\,w_{uv}\le t} w_{uv}(w_{uv}-1)
\le t\sum_{u,v} E_{uv}=tnf.
```

For $`w>2t`$ we have $`(w-P_{xy})^2\le w(w-P_{xy})`$, so these pairs contribute at most $`2tnf`$ to the sum of squared misses. For $`2\le w\le2t`$ we have $`w^2\le4t(w-1)`$. We obtain

```math
\sum_{x,y:\,w_{xy}\ge2}(w_{xy}-P_{xy})^2\le 6tnf.
```

For a repeated pair, replacing $`w`$ by $`E_{xy}`$ increases the squared error by at most one, and only when $`E_{xy}\ge1`$. At other pairs both $`E_{xy}`$ and $`P_{xy}`$ are zero or one. The total extra cost is at most $`\sum_{x,y}(E_{xy}+P_{xy})`$. It follows that

```math
\|E-P\|_F^2\le (6t+1)nf+4nf^2/t^3. \tag{2}
```

Use $`\|M\|_*\le\sqrt n\,\|M\|_F`$ in (2) and add (1). Choosing $`t=\lceil f^{1/4}\rceil`$ for $`f\ge1`$ yields

```math
\|E\|_*\le (4+\sqrt{17}) n f^{5/8}. \tag{3}
```

When $`f=0`$ the same conclusion follows from $`E=0`$.

## 4. The shifted determinant

We recall the part of [Garbe's argument](https://arxiv.org/abs/2611.26037v1) that supplies a lower bound. For every nonprincipal adjacency eigenvalue $`\lambda`$ the corresponding eigenvalue of $`E`$ is $`\mu=F(\lambda)`$ with $`|\mu|\le f`$. Setting $`x=\lambda/\sqrt z`$ gives

```math
x^3-2x+z^{-1/2}(x^2-1)=\mu z^{-3/2}.
```

Since $`f=o(d)`$, all roots are bounded in $`x`$, and lie within $`O(d^{-1/2})`$ of the three simple roots of $`x^3-2x`$. Write $`m`$ for the number of middle eigenvalues $`\lambda=O(1)`$ and $`p`$ for the number in the two outer groups $`\lambda=\pm\sqrt{2z}+O(1)`$, counting multiplicities. From $`nd-d^2=2zp+O(n\sqrt d)`$ and $`n\sim d^3`$ we get $`m/n=1/2+O(d^{-1/2})`$ and $`p/m=1+O(d^{-1/2})`$.

The integral matrix $`2A+I`$ is congruent to the identity modulo two. Its determinant has absolute value at least one. Bounding its principal and outer factors gives

```math
\left(\prod_{\mathrm{middle}}|2\lambda+1|\right)^{1/m}
\ge (2d+1)^{-1/m}(\sqrt{8d}+O(1))^{-p/m}
=\frac{1-o(1)}{\sqrt{8d}}.
```

Since $`F(X)-1/8=(X+1/2)(X^2+X/2-2z-1/4)`$, the geometric mean of $`|\mu-1/8|`$ in the middle group is at least $`(1-o(1))\sqrt{d/8}`$. Its arithmetic mean is at least as large. Subtracting $`1/8`$ and using symmetry of $`E`$ gives

```math
\|E\|_*\ge\sum_{\mathrm{middle}}|\mu|
\ge (1-o(1))\,\frac{n}{2}\sqrt{d/8}.
```

Together with (3) this proves the theorem.

[Source and scope](README.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1499)
