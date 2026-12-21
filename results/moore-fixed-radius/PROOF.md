# Power gaps from the Moore bound

[Issue #1415](https://github.com/1337isnot1337/solved-conjectures/issues/1415) · [Sources and scope](SOURCES.md) · [Finite checks](check.py)

**Written proof, 11 December 2026.** The [Lean proof](README.md#lean-verification) gives the same uniform bounds. The two approaches differ at the radii already covered by Garbe.

For integers $`d\ge3`$ and $`k\ge1`$ write

```math
M(d,k)=1+d\sum_{a=0}^{k-1}(d-1)^a.
```

**Theorem.** For every fixed $`k\ge3`$ there are $`\eta_k\gt0`$ and $`d_0(k)`$ such that for all integers $`d\ge d_0(k)`$ the following assertions hold for finite simple graphs.

1. A graph of minimum degree at least $`d`$ and girth at least $`2k+1`$ has at least $`M(d,k)+d^{\eta_k}`$ vertices.
2. A graph of maximum degree at most $`d`$ and diameter at most $`k`$ has at most $`M(d,k)-d^{\eta_k}`$ vertices.

The cases $`k=3,5`$ follow from stronger estimates of [Garbe, Theorems 1.1–1.4](https://arxiv.org/pdf/2611.26037#page=2). We prove both conclusions for every $`k\ge4`$ other than five. In particular they hold for girth nine and diameter four. We do not give an optimized exponent. The degree tends to infinity and the radius is fixed throughout.

## Idea

The spectral clusters of an almost extremal graph have limiting weights $`c_i`$ given by the spectral measure of a path at an endpoint. We use two properties of these weights. They are also the negatives of the constant terms in the expansions of the cluster centres, and they are not all rational.

An irreducible factor of the characteristic polynomial has an integer discriminant. If its degree grows, this forces its roots to be asymptotically uniform among the narrow clusters. For factors of bounded degree, individual traces have terms of order $`\sqrt d`$. Instead of controlling their fractional parts, we take rational combinations of factor counts that are symmetric under reflection of the path spectrum. The leading terms cancel. Integrality of the traces then forces the limiting weights themselves to be rational.

## 1. Reduction to narrow spectral clusters

Fix $`k\ge4`$, $`k\ne5`$. Suppose the assertion fails. By taking successively larger degrees with a gap smaller than $`d^{1/j}`$ for $`j\to\infty`$, and passing to one of the two alternatives, there is a sequence of graphs with $`d\to\infty`$ and

```math
0\le r=|n-M(d,k)|\le d^{o(1)},\qquad n=|V(G)|.
```

Here the gap is the excess $`n-M(d,k)`$ in the girth problem or the defect $`M(d,k)-n`$ in the diameter problem. The signs follow from counting nonbacktracking walks of length at most $`k`$ from any vertex, including the trivial walk. In the girth case their endpoints are distinct. In the diameter case they cover the graph.

Write $`z=d-1`$. For large $`d`$ the graphs are $`d`$-regular. Indeed, in the girth case a vertex of degree at least $`d+1`$ adds at least $`\sum_{a=0}^{k-1}z^a`$ vertices to its rooted tree. In the diameter case a vertex of degree at most $`d-1`$ loses at least that much from the walk bound. Both losses are too large. The graphs are connected since in the girth case each component already has at least $`M(d,k)`$ vertices.

Even in the diameter case the girth is at least $`2k-1`$. Otherwise, on a cycle of length at most $`2k-2`$ choose two vertices splitting it into arcs of lengths at most $`k-1`$. For each of the $`d-2`$ edges at the second vertex outside the cycle, extending both arcs by that edge gives two distinct nonbacktracking walks from the first vertex of length at most $`k`$ with the same endpoint. These pairs have distinct endpoints, so $`r\ge d-2`$, a contradiction.

Let $`A`$ be the adjacency matrix. Define polynomials

```math
P_0=1,\quad P_1=X,\quad P_j=XP_{j-1}-zP_{j-2}\quad(j\ge2),\qquad F=P_k+P_{k-1}.
```

The matrix $`F(A)`$ counts the nonbacktracking walks of lengths zero through $`k`$. Indeed the length-two matrix is $`A^2-dI=P_2(A)-P_0(A)`$. From length three on the counts satisfy the displayed recurrence, by removing the $`z`$ inadmissible two-step extensions per shorter walk when deleting a final reversal. Thus the length-$`j`$ matrix is $`P_j(A)-P_{j-2}(A)`$ for $`j\ge2`$, and the sum telescopes.

Write $`J`$ for the all-ones matrix. In the girth case $`J-F(A)`$ is nonnegative entrywise. In the diameter case $`F(A)-J`$ is nonnegative entrywise. In both cases the corresponding row sums are $`r`$. Hence every eigenvalue $`\lambda`$ of $`A`$ on the orthogonal complement of the constant vector satisfies

```math
|F(\lambda)|\le r. \tag{1}
```

Define $`p_j`$ by the recurrence for $`P_j`$ with $`z=1`$. Thus $`P_j(\sqrt z\,x)=z^{j/2}p_j(x)`$ and

```math
p_j(2\cos\theta)=\frac{\sin((j+1)\theta)}{\sin\theta}.
```

For $`1\le i\le k`$ put

```math
\theta_i=\frac{i\pi}{k+1},\qquad
\alpha_i=2\cos\theta_i,\qquad
c_i=\frac{2}{k+1}\sin^2\theta_i.
```

The $`\alpha_i`$ are the simple zeros of $`p_k`$. In the variable $`x=X/\sqrt z`$, the normalized polynomial $`z^{-k/2}F(X)`$ equals $`p_k(x)+z^{-1/2}p_{k-1}(x)`$. Expansion of the simple roots gives a zero $`b_i`$ of $`F`$ near each $`\sqrt z\,\alpha_i`$ with

```math
b_i=\sqrt z\,\alpha_i-\frac{p_{k-1}(\alpha_i)}{p'_k(\alpha_i)}+O_k(z^{-1/2})
=\sqrt z\,\alpha_i-c_i+O_k(z^{-1/2}). \tag{2}
```

The last identity follows by differentiating the sine formula. In particular the $`b_i`$ are real and separated by at least a fixed positive multiple of $`\sqrt z`$ for large $`d`$. By (1) and the factorisation of $`F`$, every nonprincipal eigenvalue belongs to one cluster, with

```math
|\lambda-b_i|\le C_k r z^{-(k-1)/2}\le d^{-(k-1)/2+o(1)}. \tag{3}
```

Indeed take a nearest root. Each of the other $`k-1`$ factors has magnitude at least half the minimum root separation.

## 2. The proportions are the constant-term weights

Let $`w_i`$ be the proportion of the $`n-1`$ nonprincipal eigenvalues, counted with multiplicity, in cluster $`i`$. We claim that $`w_i\to c_i`$.

Let $`T`$ be the adjacency matrix of a path on $`k`$ vertices and let $`e_1`$ be the basis vector at an endpoint. For $`0\le h\le k-1`$,

```math
\frac{1}{n}\mathop{\mathrm{tr}}\left(\frac{A}{\sqrt z}\right)^h
\longrightarrow \langle e_1,T^h e_1\rangle. \tag{4}
```

To see this, a closed walk of length $`h`$ lifts to a closed walk on the $`d`$-regular tree. Cancelling successive reversals cannot leave a nontrivial closed nonbacktracking walk of length less than the girth. Equivalently one can use the tree of nonbacktracking walks from each root. The levels in a closed tree walk form a nonnegative up-down path returning to zero. Each up-step has $`d`$ choices at the root and $`z`$ choices elsewhere. Each down-step is forced. Dividing by $`z^{h/2}`$, every allowed level sequence contributes $`1+o(1)`$. Those sequences are counted by the right side of (4) since they never exceed level $`k-1`$.

The principal term in (4) is $`O_k(d^{h/2}/n)=o(1)`$. The eigenvalues of $`T`$ are $`\alpha_i`$ with unit eigenvectors having coordinates $`\sqrt{2/(k+1)}\sin(j\theta_i)`$, $`1\le j\le k`$. Their squared endpoint coordinates are $`c_i`$. Thus by (2)–(4),

```math
\sum_i w_i\alpha_i^h=\sum_i c_i\alpha_i^h+o(1)
\qquad(0\le h\le k-1).
```

The Vandermonde matrix is nonsingular. This proves the claim.

## 3. Large factors distribute uniformly

Factor $`\det(XI-A)/(X-d)`$ over the rationals. Its monic irreducible factors have integer coefficients. For a single such factor $`Q`$ of degree $`D`$, let $`n_i(Q)`$ count its roots in cluster $`i`$, without counting the multiplicity of the factor. Write $`v(Q)=(n_1(Q),\ldots,n_k(Q))`$.

The discriminant of $`Q`$ is a nonzero integer since its roots are distinct. In the product over ordered pairs of distinct roots, every absolute difference is $`O_k(\sqrt d)`$. The

```math
B=\sum_i n_i(Q)(n_i(Q)-1)
```

ordered differences within clusters are at most $`d^{-(k-1)/2+o(1)}`$ by (3). Taking logarithms of the absolute discriminant and dividing by $`\tfrac12\log d`$ gives

```math
0\le (1+o(1))D(D-1)-(k-o(1))B. \tag{5}
```

The errors are uniform over all factors because the root bounds are uniform. If $`D\to\infty`$, (5) implies

```math
\sum_i\left(\frac{n_i(Q)}{D}\right)^2\le\frac1k+o(1).
```

Since the proportions sum to one, their squared distance to the uniform vector tends to zero.

## 4. Small factors force rationality

For each graph the vector $`w`$ is a convex combination of the vectors $`v(Q)/D`$, with weight proportional to degree times factor multiplicity. These vectors lie in an affine hyperplane of dimension $`k-1`$, so one can keep at most $`k`$ of them by Carathéodory's theorem. For an elementary reduction, any longer list is affinely dependent. Vary the weights along a dependence until one becomes zero, keeping them nonnegative and their sum fixed, and repeat.

Pass to a subsequence with a fixed number of retained factors, labelling the positions in the list. For each position we can arrange that either its degree tends to infinity, or its degree and integer count vector are fixed. Also take the combination weights to converge. Let $`v^1,\ldots,v^s`$ be the fixed count vectors. In view of (5) and $`w\to c`$, we have

```math
c\in V=\mathop{\mathrm{span}}_{\mathbb R}\{\mathbf 1,v^1,\ldots,v^s\}. \tag{6}
```

Here $`\mathbf 1`$ is the vector of $`k`$ ones. Let $`W`$ consist of the vectors $`v\in V`$ satisfying $`v_i=v_{k+1-i}`$. We have $`c\in W`$, and $`W`$ has a basis of rational vectors since its defining data are rational.

**Claim.** For every rational vector $`v\in W`$, the inner product $`v\cdot c`$ is rational.

Choose a positive integer $`b`$ and integers $`a_0,\ldots,a_s`$ with

```math
bv=a_0\mathbf 1+\sum_{j=1}^s a_j v^j.
```

Such coefficients exist by rational row reduction. At every graph along our subsequence, the sum of the roots of each retained factor of fixed degree is an integer. By (2) and (3) this integer is

```math
\sqrt z\,v^j\cdot\alpha-v^j\cdot c+o(1).
```

The errors tend to zero here because the degrees in these positions are fixed. The vector $`\mathbf 1`$ has the same formula with the exact integer $`-1`$, since $`\sum_i\alpha_i=0`$ and $`\sum_i c_i=1`$. Take the integer linear combination with coefficients $`a_j`$. Its term in $`\sqrt z`$ vanishes because $`v`$ is symmetric and $`\alpha_{k+1-i}=-\alpha_i`$. The resulting integers converge to $`-b v\cdot c`$. Hence the limit is an integer, proving the claim.

Apply the claim to a rational basis of $`W`$. The Gram matrix of this basis is rational and invertible. Since $`c\in W`$, solving the Gram system shows that $`c`$ has rational coordinates. But

```math
2-2(k+1)c_1=2\cos\left(\frac{2\pi}{k+1}\right)
```

is an algebraic integer, being the sum of a root of unity and its inverse. For $`k\ge4`$ it lies strictly between zero and two. Rationality would force it to be one, which occurs only for $`k=5`$. This contradiction completes both proofs.

## Scope

The argument excludes even a sequence of gaps at most $`d^{o(1)}`$ as the degree grows. If there were no positive power lower bound valid eventually, we could have chosen for each $`j`$ a strictly larger degree with gap less than $`d^{1/j}`$, exactly the sequence just excluded. Taking the smaller exponent for the two problems yields a common $`\eta_k`$.

This proves growth of the additive Moore gap. It is consistent with asymptotic attainment of the Moore bound in relative order in the [degree–diameter problem](https://arxiv.org/abs/2608.03965). The argument does not settle fixed degree and growing girth, diameter two, or the order of the optimal gap.
