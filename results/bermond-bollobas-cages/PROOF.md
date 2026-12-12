# A fixed-degree excess bound on an infinite progression of girths

[Issue #1510](https://github.com/1337isnot1337/solved-conjectures/issues/1510) · [Sources and checks](SOURCES.md)

**Theorem.** Fix an integer $`d\ge3`$. Write $`z=d-1`$ and $`T_h=1+z+\cdots+z^{h-1}`$. For all sufficiently large multiples $`h`$ of $`257`$ the following hold for finite simple graphs.

1. Every graph of minimum degree at least $`d`$ and girth at least $`2h`$ has at least $`2T_h+z^{h/2048}`$ vertices.
2. Every bipartite graph of maximum degree at most $`d`$ and diameter at most $`h`$ has at most $`2T_h-z^{h/2048}`$ vertices.

In particular the answer to [Eze and Jajcay, BB2, p. 142](https://ejgta.org/index.php/ejgta/article/download/2325/pdf_352#page=4) is **no**. Even for a single fixed degree, no additive constant suffices at every girth. BB3 allows a choice of infinitely many girths. See the [separate all-girth proof](all-girths/PROOF.md) for that question.

## Idea

A graph very close to the even Moore bound forces the adjacency spectrum to concentrate exponentially close to the zeros of a polynomial whose degree grows with the girth. We restrict the half-girth to multiples of a fixed prime $`p`$. This lets us use a second, fixed polynomial. Every root of the fixed polynomial is a center of concentration.

The fixed polynomial applied to the adjacency matrix is an integer matrix. The product of its nonzero eigenvalues cannot be small. To make this useful we must control how many eigenvalues hit its roots **exactly**. Squaring the adjacency eigenvalues gives a conjugacy constraint. The exact hits must have the same multiplicities in opposite pairs of clusters, although the clusters have very different sizes. This forces too many exponentially small nonzero factors in the product.

All limits below hold with degree $`d`$ fixed. Set $`p=257`$ and $`\epsilon=1/2048`$. The choice of prime and exponent is for convenience.

## 1. Walk polynomials and the exceptional eigenvalues

Suppose there is a sequence of counterexamples with $`p\mid h`$ and $`h\to\infty`$ in one of the two settings. Write $`A`$ for the adjacency matrix, $`n`$ for the order, $`m=h-1`$ and $`e=|n-2T_h|`$. First we show the Moore bounds, so that violating the stated inequalities implies $`e\le z^{\epsilon h}`$.

In the girth setting, growing two rooted trees from the ends of any edge away from that edge to depth $`m`$ gives at least $`2T_h`$ vertices. A collision would make a cycle of length at most $`2m+1`$. A vertex of degree above $`d`$ would give at least $`z^{m-1}`$ extra vertices from one more branch. Thus the graph is $`d`$-regular for large $`h`$. It is connected since each component alone has at least $`2T_h`$ vertices.

In the bipartite diameter setting, from each vertex the nonbacktracking walks of lengths $`m,m-2,\ldots`$ cover the part prescribed by this parity. Indeed the distance is at most $`h=m+1`$ and has the required parity. The number of such walks is at most $`T_h`$, by summing the bounds $`dz^{j-1}`$ at positive lengths and including the trivial walk for even $`m`$. Thus each part has size at most $`T_h`$. A vertex of degree less than $`d`$ would cost at least $`z^{m-1}`$ walks in one of these part bounds. This proves regularity also in this case.

Moreover the bipartite graph has girth greater than $`h`$ for all large $`h`$ in the sequence. Otherwise a cycle of length $`2r\le h`$ gives two paths between antipodes. Extend both from their common endpoint by the same $`m-r`$ steps, starting with an edge outside the cycle and forbidding immediate reversals. This gives $`(d-2)z^{m-r-1}`$ disjoint pairs of walks with equal endpoints, more than $`e`$. Even if several pairs end at the same vertex, each pair still forces at least one redundant walk.

In either case define monic integer polynomials

```math
P_0=1,\qquad P_1=X,\qquad P_j=XP_{j-1}-zP_{j-2}\quad(j\ge2).
```

The matrix $`P_j(A)`$ counts nonbacktracking walks of lengths $`j,j-2,\ldots`$. Indeed the length-two matrix is $`A^2-dI=P_2(A)-I`$. From length three on the exact-length matrices satisfy the same recurrence by subtracting the extensions that reverse their final edge. Thus the length-$`j`$ count for $`j\ge2`$ is $`P_j(A)-P_{j-2}(A)`$. Also $`P_m(d)=T_h`$. For angles $`0\lt\theta\lt\pi`$ we have

```math
P_j(2\sqrt z\cos\theta)=z^{j/2}\frac{\sin((j+1)\theta)}{\sin\theta}. \tag{1}
```

**Girth.** Here $`P_m(A)`$ has entries zero or one, since a repeated endpoint would give a cycle of length at most $`2m`$. For adjacent vertices $`x,y`$, the supports of rows $`x,y`$ are disjoint. Any common endpoint would give an odd closed walk of length at most $`2m+1`$, and hence an odd cycle too short. With $`J`$ the matrix of ones, this shows that

```math
dJ-(dI+A)P_m(A)
```

is symmetric and entrywise nonnegative. Its row sum is $`de`$. Consequently on the complement of the constants every eigenvalue satisfies

```math
|(d+\lambda)P_m(\lambda)|\le de. \tag{2}
```

No assumption of bipartiteness was used.

**Bipartite diameter.** Let $`J_m`$ be the matrix of ones on pairs in the same part for even $`m`$, or opposite parts for odd $`m`$, and zero elsewhere. Then $`P_m(A)-J_m`$ is symmetric nonnegative with row sum $`e/2`$, since the two parts have equal size. Away from the two part indicators, $`|P_m(\lambda)|\le e/2`$, so (2) also holds. The two eigenvalues $`d,-d`$ are exceptional.

**Outliers.** In both cases only $`O_d(1)`$ eigenvalues lie outside $`[-2\sqrt z,2\sqrt z]`$. For $`|\lambda|\ge2\sqrt z`$, formula (1) continued with hyperbolic sines, or the recurrence, gives $`|P_m(\lambda)|\ge h z^{m/2}`$. In the bipartite diameter setting the bound on $`|P_m(\lambda)|`$ thus excludes all such nonprincipal eigenvalues.

In the girth setting (2) shows that every such eigenvalue other than $`d`$ is at distance $`O_d(z^{-(1/2-\epsilon)h})`$ from $`-d`$. For these eigenvalues $`|P_m(\lambda)|=(1+o(1))T_h`$. Indeed for $`x`$ near $`d`$, with $`u,v`$ the roots of $`t^2-xt+z=0`$, we have $`P_m(x)=(u^h-v^h)/(u-v)`$. At $`d`$ the roots are $`z,1`$ and are distinct, so an exponentially small variation in $`x`$ gives relative error $`o(1)`$ even in their $`h`$-th powers. Use parity for negative arguments. The trace identity $`\mathop{\mathrm{tr}}P_m(A)^2=nT_h`$ follows from the zero-one entries and row sums. It bounds the number of these eigenvalues by $`O_d(1)`$ since $`n\sim2T_h`$.

## 2. Mass in each cluster

Put $`\theta_i=i\pi/h`$ for $`1\le i\le h-1`$. Apart from the bounded number of outliers, write $`\lambda=2\sqrt z\cos\theta`$. Since $`d-2\sqrt z\gt0`$, (1) and (2) give

```math
\frac{|\sin(h\theta)|}{\sin\theta}\le C_d z^{-(1/2-\epsilon)h}.
```

Hence $`\theta`$ lies within $`O_d(z^{-(1/2-\epsilon)h}/h)`$ of some $`\theta_i`$. The endpoints zero and $`\pi`$ cannot be the nearest grid points, since there the ratio would be at least $`2h/\pi`$ by the elementary sine bound on $`[0,\pi/2]`$. Let $`w_i`$ be the number in each such cluster divided by $`n`$, counting multiplicities.

Define

```math
g(\theta)=\frac{2dz\sin^2\theta}{(z-1)^2+4z\sin^2\theta}.
```

We claim that uniformly in $`i`$,

```math
w_i=\frac{g(\theta_i)+o(1)}{h}. \tag{3}
```

For this use the polynomial

```math
L_i(X)=\frac{2\sin\theta_i}{h}\sum_{j=0}^{h-2}
\sin((j+1)\theta_i)z^{-j/2}P_j(X).
```

By (1) and orthogonality of the discrete sine vectors, $`L_i(2\sqrt z\cos\theta_k)`$ is one at $`i=k`$ and zero otherwise. The angular derivative on $`[0,\pi]`$ is $`O(h^2)`$, since $`\sin((j+1)\theta)/\sin\theta`$ is a sum of $`j+1`$ exponentials of frequencies at most $`j`$ in absolute value. Thus the error within every cluster is $`o(1/h)`$. Each outlier contributes at most $`O_d(z^{h/2})`$ before division by $`n`$, using $`|P_j(\lambda)|\le P_j(d)`$ by the row sums. Hence $`w_i=n^{-1}\mathop{\mathrm{tr}}L_i(A)+o(1/h)`$.

By the girth bound there are no positive-length closed nonbacktracking walks through length $`h-2`$. Thus $`n^{-1}\mathop{\mathrm{tr}}P_j(A)`$ in this range is one for even $`j`$ and zero for odd $`j`$. Extending the resulting geometric sum with exponentially small error gives

```math
h w_i=2\sin\theta_i\sum_{r\ge0}z^{-r}\sin((2r+1)\theta_i)+o(1)
=g(\theta_i)+o(1),
```

proving (3). In particular the empirical measures of the eigenvalues converge weakly to the image of $`g(\theta)d\theta/\pi`$ on $`[0,\pi]`$ under $`\theta\mapsto 2\sqrt z\cos\theta`$, by Riemann sums.

## 3. Exact hits have small total multiplicity

Let $`Q=P_{p-1}`$, fixed independently of $`h`$. Its roots $`2\sqrt z\cos(j\pi/p)`$ are cluster centers since $`p\mid h`$. Their distinct squares are

```math
z(2+\zeta^j+\zeta^{-j}),\qquad 1\le j\le (p-1)/2,\qquad \zeta=\exp(2\pi i/p).
```

They are all conjugate over the rationals by primality of $`p`$. Since $`A^2`$ has integer characteristic polynomial, each has the same multiplicity there, possibly zero. This multiplicity counts both signs in the spectrum of $`A`$. By (3), using $`j=1`$ and $`p-1`$, it is at most $`(2g(\pi/p)+o(1))n/h`$.

The absolutely convergent expansion

```math
g(\theta)=1-(z-1)\sum_{r\ge1}z^{-r}\cos(2r\theta)
```

follows by summing the geometric series. Summing over the $`p`$ equally spaced angles including zero, where $`g`$ vanishes, gives

```math
\sum_{j=1}^{p-1} g(j\pi/p)=p\left(1-\frac{z-1}{z^p-1}\right).
```

Also $`g(\pi/p)\le12\pi^2/p^2`$ since $`2z(z+1)/(z-1)^2\le12`$ for $`z\ge2`$. Therefore the number $`B`$ of eigenvalues in these selected clusters **excluding** exact roots satisfies

```math
\frac{hB}{n}\ge p\left(1-\frac{z-1}{z^p-1}\right)
-(p-1)g(\pi/p)-o(1)\ge256.5-o(1). \tag{4}
```

Indeed $`(z-1)/(z^p-1)\le 2^{1-p}`$ and $`\pi^2\lt10`$. All these $`B`$ eigenvalues have $`0\lt |Q(\lambda)|\le C_d z^{-(1/2-\epsilon)h}`$ by the cluster widths and the bounded derivative of the fixed polynomial on $`[-d,d]`$.

## 4. The integer product

The absolute product of the nonzero eigenvalues of $`Q(A)`$ is at least one, being the absolute value of a nonzero coefficient of an integer characteristic polynomial. Take natural logarithms and divide by $`n`$. The $`B`$ factors from (4) contribute at most

```math
-256.5(1/2-\epsilon)\log z+o(1).
```

For the remaining nonzero factors an upper bound on the limit superior of their normalized log sum is

```math
I=\int_0^\pi \log|Q(2\sqrt z\cos\theta)|g(\theta)\,\frac{d\theta}{\pi}.
```

Indeed first truncate the logarithm from below at a fixed $`-K`$. The resulting function is bounded continuous on $`[-d,d]`$ when assigned the value $`-K`$ at roots. The omitted clusters have total mass $`O(1/h)`$, so the truncated average over the remainder converges to the full truncated integral. Now let $`K\to\infty`$. The logarithmic singularities are integrable.

By (1) and the cosine expansion of $`g`$,

```math
I=\frac{p-1}{2}\log z+
\frac{z-1}{2}\log\left(\frac{1-z^{-1}}{1-z^{-p}}\right)
\lt128\log z.
```

For detail, $`\log|2\sin(t\theta)|`$ has Fourier series $`-\sum_{r\ge1}\cos(2rt\theta)/r`$ in the mean-square sense for each positive integer $`t`$. This follows by expanding $`\log|1-\rho\exp(2it\theta)|`$ with $`0\lt\rho\lt1`$ and letting $`\rho`$ increase to one. The coefficients converge in square sum, and the functions converge pointwise away from finitely many zeros. Integrating against $`g`$ gives $`-(z-1)\log(1-z^{-t})/2`$. Subtract the value at $`t=1`$ from that at $`t=p`$.

The normalized log product therefore has limit superior at most

```math
I-256.5(1/2-1/2048)\log z\lt0,
```

contrary to integrality. This proves both assertions.
