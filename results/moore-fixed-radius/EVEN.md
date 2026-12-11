# The even-girth question of Biggs and Ito

[Issue #1415](https://github.com/1337isnot1337/solved-conjectures/issues/1415) · [Odd girth and diameter](PROOF.md) · [Sources](SOURCES.md)

**Theorem.** Fix an integer $`h=5`$ or $`h\ge7`$. For graphs of minimum degree at least $`d`$ and girth at least $`2h`$, the minimum excess

```math
|V(G)|-2\sum_{a=0}^{h-1}(d-1)^a
```

tends to infinity as $`d\to\infty`$. For each fixed $`h\ge7`$ the excess is at least $`d^{\eta_h}`$ for some $`\eta_h\gt0`$ and every sufficiently large $`d`$.

This gives an affirmative answer to the first asymptotic question on [p. 1 of Biggs and Ito (1980)](https://doi.org/10.1017/S0305004100057303) for **every** even girth they specify there. It leaves aside their separate positive-excess question on p. 2 at girths six, eight and twelve.

## 1. Common reduction

Set $`z=d-1`$ and $`m=h-1`$. Towards a contradiction take a sequence with $`d\to\infty`$ and excess $`e\le d^{o(1)}`$ if $`h\ge7`$, or bounded excess if $`h=5`$. We first reduce to the regular bipartite setting.

A breadth-first tree from the ends of any edge, branching away from the edge to depth $`h-1`$ on both sides, has no collisions by the girth condition. It gives the displayed Moore bound. At a vertex of degree above $`d`$, starting from an incident edge gives at least one extra branch, with at least $`z^{h-2}`$ extra vertices. Thus for large $`d`$ the graph is $`d`$-regular. Each component alone meets the Moore bound, so it is connected. Girth exceeding $`2h`$ would give the larger odd bound $`M(d,h)`$ of order $`d^h`$. Thus the girth is exactly $`2h`$.

By [Biggs and Ito, Theorem A](https://doi.org/10.1017/S0305004100057303), a regular graph of this even girth with small positive excess $`e\le d-2`$ is bipartite. At zero excess the two edge-rooted trees cover every vertex. The only extra edges can join leaves at opposite sides, since any other extra edge makes a cycle of length less than $`2h`$. This also gives bipartiteness. Write

```math
N=1+z+\cdots+z^m+a,\qquad a=e/2
```

for the common size of the two parts.

Use $`A`$ for the adjacency matrix and $`P_j`$ for the [walk polynomials](PROOF.md). Let $`J_m`$ be the matrix of ones on pairs in the same part when $`m`$ is even, or pairs in opposite parts when $`m`$ is odd, and zero elsewhere. Since $`P_m(A)`$ counts nonbacktracking walks of lengths $`m,m-2,\ldots`$ and those walks have distinct endpoints from each start, the matrix

```math
E=J_m-P_m(A)
```

is symmetric with entries zero or one. Its row sums are $`a`$ since $`P_m(d)=1+z+\cdots+z^m`$ by the recurrence. On the orthogonal complement of the two part indicators, $`J_m`$ vanishes and every eigenvalue of $`A`$ therefore satisfies

```math
|P_m(\lambda)|\le a. \tag{8}
```

The two excluded eigenvalues are $`d,-d`$. For even $`m`$, $`E`$ is block diagonal and each block has diagonal zero because the trivial walk was counted.

## 2. Girth at least fourteen

Assume $`h\ge7`$, so $`m\ge6`$. Use $`\theta_i=i\pi/(m+1)`$, $`\alpha_i=2\cos\theta_i`$ and $`c_i=2\sin^2\theta_i/(m+1)`$ for $`1\le i\le m`$. The roots of $`P_m`$ are exactly $`\sqrt z\,\alpha_i`$. By (8) and their separation, the nontrivial eigenvalues lie in clusters

```math
\lambda=\sqrt z\,\alpha_i+O_h\!\left(a z^{-(m-1)/2}\right).
```

The argument in [Sections 2 and 3 of the odd-girth proof](PROOF.md) now applies with $`k=m`$. For clarity, the moments of orders zero through $`m-1`$ again count closed tree walks, and the two excluded eigenvalues contribute $`O_h(d^{(m-1)/2}/N)=o(1)`$ after normalisation. The limiting proportions are $`c_i`$. Within-cluster widths are at most $`d^{-(m-1)/2+o(1)}`$, so the discriminant calculation (5) forces asymptotically uniform distribution for each irreducible factor of growing degree. Factorisation here is of $`\det(XI-A)/(X^2-d^2)`$.

Keeping at most $`m`$ factor vectors in each convex combination and passing to a subsequence as in [Section 4](PROOF.md), we find that $`c`$ lies in the real span of the all-ones vector and a finite list of fixed count vectors $`v`$ of bounded-degree factors. For each such $`v`$, the sum $`T`$ of the squares of the roots of that factor is an integer by the elementary symmetric functions. Hence

```math
\left|\sum_i v_i\alpha_i^2-\frac{T}{z}\right|
=O_h\!\left(\|v\|_1 a z^{-m/2}\right).
```

The left-hand constant $`\sum_i v_i\alpha_i^2`$ is algebraic. If irrational, this would contradict [Roth's theorem on rational approximation](https://doi.org/10.1112/S0025579300000644) since $`m/2\ge3`$ and $`a\le z^{o(1)}`$. In detail, the error is eventually less than $`z^{-5/2}`$, and reducing the denominator can only increase this threshold. Infinitely many distinct approximants are required since the error tends to zero. Thus the constant is rational.

Since $`2(m+1)c_i=4-\alpha_i^2`$, we have $`v\cdot c\in\mathbb Q`$ for each of the spanning vectors, including the all-ones vector since $`\sum_i c_i=1`$. Taking a basis from them and inverting its rational Gram matrix makes $`c`$ rational. This contradicts the algebraic-integer argument at the end of the [odd-girth proof](PROOF.md), since $`m\ge6`$.

## 3. Girth ten

Here $`m=4`$. The exponent in the rational approximation above drops to two. Instead we show that the unequal cluster weights force an excess eigenvalue of almost full multiplicity, impossible for a nonzero eigenvalue of a bounded-degree graph with zero diagonal.

Pass to a subsequence with $`a`$ fixed. On just one part let $`S`$ be the restriction of $`A^2`$ and $`B`$ the corresponding block of $`E`$. With $`J`$ the $`N`$ by $`N`$ all-ones matrix, the formula $`P_4(X)=X^4-3zX^2+z^2`$ gives

```math
B=J-S^2+3zS-z^2I,\qquad
Y=2S-3zI,\qquad Y^2=5z^2 I+4J-4B. \tag{9}
```

The integer symmetric matrices $`B,Y`$ commute because $`S`$ has constant row sum $`d^2`$. The diagonal of $`Y`$ equals $`2-z`$ and all off-diagonal entries are zero or two, since there are no four-cycles. On the constants $`Y`$ has eigenvalue $`2d^2-3z`$. On the orthogonal complement the simultaneous eigenvalues $`y,b`$ of $`Y,B`$ satisfy

```math
y^2=5z^2-4b,\qquad |b|\le a,\qquad
y=\pm\sqrt5\,z+O_a(1/z). \tag{10}
```

Consequently the sum of the nonprincipal $`y`$, divided by $`Nz`$, tends to $`-1`$. The principal contribution after this division is $`O(z/N)=o(1)`$.

### 3.1. The irrational roots have negligible total trace

Factor the characteristic polynomial of $`Y`$ with its one constant eigenvalue removed. In any monic irreducible factor $`Q`$ over the rationals let $`D_+,D_-`$ count the roots in the two clusters and let $`D=D_++D_-`$. By (10), within-cluster differences are $`O_a(1/z)`$ and all other differences are $`O_a(z)`$. The integer discriminant gives

```math
0\le D(D-1)-2\big(D_+(D_+-1)+D_-(D_--1)\big)
+O_a(D^2/\log z).
```

Equivalently, $`(D_+-D_-)^2\le D+O_a(D^2/\log z)`$. The sign imbalance divided by $`D`$ tends to zero for growing degrees.

For bounded $`D`$ suppose $`q=D_+-D_-\ne0`$. The integer sum of the roots $`s`$ satisfies $`s=q\sqrt5\,z+O_a(D/z)`$. The number

```math
\prod_{Q(y)=0}(qy-s)
```

is an integer. The positive-cluster factors in this product are $`O_{a,D}(1/z)`$ and the negative-cluster factors are $`O_{a,D}(z)`$. If $`q\gt0`$, the product tends to zero, forcing a rational root. If $`q\lt0`$, use $`qy+s`$ instead, interchanging the small and large factors. Thus bounded-degree nonlinear irreducible factors must eventually be balanced.

Together the two arguments imply that the maximum absolute relative sign imbalance among nonlinear factors tends to zero. Otherwise some sequence violating this would have a bounded-degree subsequence or a subsequence of degrees tending to infinity. By (10), even after including factor multiplicities, all nonlinear factors together contribute $`o(Nz)`$ to the trace.

### 3.2. Integral roots produce one exceptional eigenvalue

Since the normalized trace tends to $`-1`$, linear factors must occur. Their roots are integers. By (10), for large $`z`$ there is at most one possible **absolute value** $`t`$ of such a root, since the interval about $`\sqrt5\,z`$ has length tending to zero. Each of these roots has the same corresponding eigenvalue of $`B`$,

```math
b_0=\frac{5z^2-t^2}{4}.
```

This is rational and an algebraic integer, hence an integer. It is nonzero since $`\sqrt5`$ is irrational and $`z\gt0`$. In particular $`a\ge1`$. Pass to a subsequence with $`b_0`$ fixed, using $`|b_0|\le a`$.

Conversely, on the nonprincipal subspace every eigenvector of $`B`$ of eigenvalue $`b_0`$ lies in the sum of the two $`Y`$-eigenspaces for $`t,-t`$, by simultaneous diagonalization and (9). Let $`\Pi`$ be the orthogonal projection onto the whole $`b_0`$-eigenspace of $`B`$. It may include the constant vector, which makes a negligible contribution. Section 3.1 implies

```math
\frac{\mathop{\mathrm{tr}}(Y\Pi)}{Nz}\longrightarrow-1. \tag{11}
```

### 3.3. Passing from polynomials to the projection

For every fixed real polynomial $`f`$,

```math
\frac1N\mathop{\mathrm{tr}}\big((Y/z+I)f(B)\big)\longrightarrow0. \tag{12}
```

Indeed all entries of $`Y/z+I`$ have absolute value at most $`2/z`$, and the absolute row sums of $`f(B)`$ are bounded by $`\sum_j|f_j|a^j`$ for $`f(X)=\sum_j f_j X^j`$. This uses the nonnegative matrix $`B`$ of row sum $`a`$.

To extend (12) to $`\Pi`$ one must rule out a positive proportion of different eigenvalues converging to $`b_0`$. The product of the nonzero eigenvalues of $`B-b_0 I`$ is a nonzero integer, up to sign a coefficient of its characteristic polynomial. Each has magnitude at most $`2a`$. If $`H`$ of them, counted with multiplicity, have magnitude less than $`\delta`$ for $`0\lt\delta\lt1`$, then

```math
1\le\delta^H(2a)^{N-H},\qquad
\frac{H}{N}\le\frac{\log(2a)}{\log(2a/\delta)}. \tag{13}
```

Use the fixed polynomials $`f_L(X)=(1-(X-b_0)^2/(4a^2))^L`$ for positive integers $`L`$. On $`[-a,a]`$ these lie in $`[0,1]`$, equal one at $`b_0`$, and are at most $`(1-\delta^2/(4a^2))^L`$ at distance at least $`\delta`$ from $`b_0`$. In the common eigenbasis of $`Y,B`$ the nonprincipal eigenvalues of $`Y/z+I`$ are bounded in absolute value by four for large $`z`$. The single principal term divided by $`N`$ is $`O(z/N)`$. Therefore

```math
\frac{|\mathop{\mathrm{tr}}((Y/z+I)(f_L(B)-\Pi))|}{N}
\le 4\frac{\log(2a)}{\log(2a/\delta)}
+4\left(1-\frac{\delta^2}{4a^2}\right)^L+O(z/N).
```

Take an upper limit along the graphs using (12) at fixed $`L,\delta`$, then let $`L\to\infty`$ and finally $`\delta\downarrow0`$. It follows that

```math
\frac1N\mathop{\mathrm{tr}}\big((Y/z+I)\Pi\big)\longrightarrow0.
```

Together with (11) this says $`\mathop{\mathrm{rank}}(\Pi)/N\to1`$. Every other eigenvalue of $`B`$ is bounded by $`a`$ in absolute value, so $`\mathop{\mathrm{tr}}(B)/N\to b_0\ne0`$. But $`B`$ has zero diagonal. This contradiction proves the assertion for girth ten and completes the theorem.
