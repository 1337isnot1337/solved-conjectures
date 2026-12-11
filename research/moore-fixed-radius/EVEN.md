# The even-girth questions of Biggs and Ito

[Issue #1415](https://github.com/1337isnot1337/solved-conjectures/issues/1415) · [Odd girth and diameter](PROOF.md) · [Sources](SOURCES.md)

**Theorem.** Fix an integer $`h\ge4`$ and let

```math
M_b(d,h)=2\sum_{j=0}^{h-1}(d-1)^j.
```

We use either of the following two settings for a finite simple graph.

1. Minimum degree at least $`d`$ and girth at least $`2h`$. The gap $`e`$ is the excess $`|V(G)|-M_b(d,h)`$.
2. Bipartite, maximum degree at most $`d`$ and diameter at most $`h`$. The gap $`e`$ is the defect $`M_b(d,h)-|V(G)|`$.

For all sufficiently large $`d`$, in both settings,

- at $`h=4,5,6`$, any **positive** gap is at least $`\tfrac14(\log(d-1))^{1/8}`$,
- at each fixed $`h\ge7`$, the gap is at least $`d^{\eta_h}`$ for some $`\eta_h\gt0`$.

For every sufficiently large $`d`$ the gap at $`h=5`$ is nonzero. At $`h=4,6`$ we need the positive-gap restriction.

The girth statement answers the first asymptotic question on [p. 1 of Biggs and Ito (1980)](https://doi.org/10.1017/S0305004100057303) for **every** even girth they specify. It also gives an affirmative answer at girths eight and twelve to the separate question on p. 2 concerning the smallest positive excess. The case of girth six remains outside the argument. For the bipartite degree–diameter problem we fix the diameter bound and let degree grow. We give no all-degrees classification.

## 1. Common reduction

Set $`z=d-1`$ and $`m=h-1`$. Towards a contradiction take a sequence with $`d\to\infty`$ and gap $`e\le d^{o(1)}`$ if $`h\ge7`$, or $`0\le e\le\tfrac14(\log z)^{1/8}`$ if $`4\le h\le6`$, excluding zero when $`h=4,6`$. Logarithms are natural. For the power conclusion the sequence reduction is as in the [odd-girth proof](PROOF.md).

**Girth.** A breadth-first tree from the ends of any edge, branching away from the edge to depth $`h-1`$ on both sides, has no collisions by the girth condition. It gives the displayed Moore bound. At a vertex of degree above $`d`$, starting from an incident edge gives at least one extra branch, with at least $`z^{h-2}`$ extra vertices. Thus for large $`d`$ the graph is $`d`$-regular. Each component alone meets the Moore bound, so it is connected. Girth exceeding $`2h`$ would give the larger odd bound $`M(d,h)`$ of order $`d^h`$. Thus the girth is exactly $`2h`$.

By [Biggs and Ito, Theorem A](https://doi.org/10.1017/S0305004100057303), a regular graph of this even girth with small positive excess $`e\le d-2`$ is bipartite. At zero excess the two edge-rooted trees cover every vertex. The only extra edges can join leaves on opposite sides, since any other extra edge makes a cycle of length less than $`2h`$. This also gives bipartiteness.

**Bipartite diameter.** From each vertex the nonbacktracking walks of lengths $`m,m-2,\ldots`$ cover its own part for even $`m`$ and the opposite part for odd $`m`$. Indeed distances have the specified parity and are at most $`h=m+1`$. There are at most $`1+z+\cdots+z^m`$ such walks, by summing the bounds $`dz^{j-1}`$ for each positive eligible length $`j`$ and including the trivial walk for even $`m`$. Each part therefore satisfies this bound, and a vertex of degree less than $`d`$ would lower one part's bound by at least $`z^{m-1}`$. Hence the graph is $`d`$-regular.

Its girth is at least $`2m`$. Otherwise take a cycle of length $`2\ell`$ with $`\ell\le m-1`$. From a fixed vertex of the cycle, follow either arc to its antipode and continue for $`m-\ell`$ steps, starting with an edge outside the cycle and avoiding immediate reversals. The two choices of arc give a pair of walks with equal endpoint for each continuation. They are disjoint pairs of walks even if endpoints coincide across pairs. Thus at least $`(d-2)z^{m-\ell-1}`$ walks are redundant, too many.

**Matrix reduction.** Write $`\sigma=1`$ for excess and $`\sigma=-1`$ for defect. The two parts have a common size

```math
N=1+z+\cdots+z^m+\sigma a,\qquad a=e/2.
```

Use $`A`$ for the adjacency matrix and $`P_j`$ for the [walk polynomials](PROOF.md). Let $`J_m`$ be the matrix of ones on pairs in the same part when $`m`$ is even, or pairs in opposite parts when $`m`$ is odd, and zero elsewhere. Since $`P_m(A)`$ counts nonbacktracking walks of lengths $`m,m-2,\ldots`$, the integer matrix

```math
E=\sigma(J_m-P_m(A))
```

is symmetric and nonnegative. In the girth case the walks have distinct endpoints from each start. In the diameter case they cover the required part. In both cases $`E`$ has row sum $`a`$ and commutes with $`A`$, since $`P_m(d)=1+z+\cdots+z^m`$ and the graph is regular bipartite. On the orthogonal complement of the two part indicators, $`J_m`$ vanishes and every eigenvalue of $`A`$ therefore satisfies

```math
|P_m(\lambda)|\le a. \tag{8}
```

The two excluded eigenvalues are $`d,-d`$. For even $`m`$, $`E`$ is block diagonal and each block has diagonal zero since the trivial walk is the only closed walk counted by $`P_m(A)`$. In either setting $`P_j(A)`$ has entries zero or one for $`0\le j\le m-1`$ by girth at least $`2m`$.

## 2. The power bound for $`h\ge7`$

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

## 3. Detecting the complement of a kernel

For the three remaining cases write $`\ell=\log z`$. Our assumption is $`a\le\ell^{1/8}/8`$. We give an elementary polynomial estimate for use twice below.

Let $`C`$ be a symmetric integer matrix of order $`n`$ and rank $`r\gt0`$, with absolute row sums bounded by an integer $`M`$ satisfying $`1\le M\le\ell^{1/8}/4`$. Set

```math
L=(2M)^8,\quad \delta=(2M)^{-3},\qquad
H=I-(I-C^2/M^2)^L.
```

The eigenvalues of $`C`$ belong to $`[-M,M]`$. Thus $`H`$ is zero on the kernel of $`C`$ and its eigenvalues lie in $`[0,1]`$. If $`b`$ of the nonzero eigenvalues of $`C`$ have absolute value less than $`\delta`$, the product of all $`r`$ nonzero eigenvalues, in absolute value, satisfies

```math
1\le \delta^b M^{r-b}.
```

Indeed it is the absolute value of a nonzero coefficient of the characteristic polynomial. It follows that $`b/r\le\log M/\log(M/\delta)\le1/4`$. On every remaining nonzero eigenvalue, the corresponding eigenvalue of $`H`$ is at least $`1-\exp(-L\delta^2/M^2)=1-\exp(-4)`$. In particular,

```math
\mathop{\mathrm{tr}} H\ge\tfrac34(1-\exp(-4))r
\gt \tfrac{73}{100}r. \tag{9}
```

For the last inequality one may use $`\exp(4)\gt40`$ from the exponential series. The absolute row sums of $`H`$ are at most $`1+2^L`$ by submultiplicativity. Also $`L\le\ell/256`$. Consequently for any matrix $`T`$ with entries $`O(1/z)`$, whenever $`n/r=O(1+\ell^{1/8})`$,

```math
|\mathop{\mathrm{tr}}(TH)|=O(n(1+2^L)/z)=o(r). \tag{10}
```

The rank in (9) counts only nonzero eigenvalues. This is useful even when a large part of the spectrum vanishes.

## 4. Girth eight or twelve, and bipartite diameter four or six

Here $`m=2s+1`$ with $`s=1,2`$ and $`a\ge1`$. Apply Section 3 to $`C=E`$, $`M=a`$, $`n=2N`$. We have

```math
r=\mathop{\mathrm{rank}} E\ge n/a
```

since the sum of the squares of the entries of $`E`$ is at least $`na`$ by nonnegative integrality, and the eigenvalues have absolute value at most $`a`$.

Consider the polynomial

```math
R(X)=\frac{P_m(X)}{X(-z)^s}
=\frac{\sum_{j=0}^s(-z)^j P_{2s-2j}(X)}{(-z)^s}.
```

The identity follows from the recurrence. Its last summand after division is one. All other matrices $`P_{2s-2j}(A)`$ have entries at most one. Hence $`R(A)-I`$ has entries $`O(1/z)`$. By (9) and (10),

```math
\mathop{\mathrm{tr}}(R(A)H)\ge \tfrac{73}{100}r-o(r). \tag{11}
```

Compute the same trace in a common orthonormal eigenbasis of $`E`$ and $`A`$. The two part-indicator directions together contribute $`O_h(d^s)=o(r)`$ because $`R(\pm d)=O_h(d^s)`$ and $`N`$ has order $`d^m`$. For the rest the cluster estimate from (8) applies also at these values of $`m`$,

```math
\lambda=\sqrt z\,\alpha_i+O_h(a z^{-s}).
```

One cluster has $`\alpha_i=0`$. For this cluster $`R(\lambda)=s+1+o(1)`$, and for every other cluster $`R(\lambda)=o(1)`$. Indeed $`R(\sqrt z\,x)`$ is the fixed polynomial $`(-1)^s p_m(x)/x`$, with value $`s+1`$ at zero by the recurrence. Errors are uniform. Since $`0\le H\le I`$ and it vanishes on the kernel of $`E`$, writing $`u`$ for the number of zero-cluster eigenvalues on the image of $`E`$ gives

```math
(s+1)u\ge\tfrac{73}{100}r-o(r). \tag{12}
```

Here zero-cluster means near zero. None of these eigenvalues is actually zero. In fact on the nonprincipal subspace, $`E=-\sigma P_m(A)`$ and $`P_m(0)=0`$. On the two principal directions $`A`$ has eigenvalues $`\pm d`$. Thus $`A`$ is invertible on the image of $`E`$. This is an invariant rational subspace, and the determinant of the restriction is a nonzero integer. To see the integrality, the determinant is rational in a rational basis, and is an algebraic integer as a product of eigenvalues of $`A`$.

Every zero-cluster eigenvalue is $`O_h(a z^{-s})`$, and the other nonprincipal ones are $`O_h(\sqrt z)`$. Including the two principal directions separately gives, for a fixed constant $`K_h`$,

```math
1\le d^2(K_h a z^{-s})^u(K_h\sqrt z)^{r-u-2}.
```

Taking logarithms and using $`\log a=o(\log z)`$ gives $`u/r\le1/(2s+1)+o(1)`$. This contradicts (12), since $`(s+1)/(2s+1)\le2/3\lt73/100`$. When $`a=0`$ the rank argument is unavailable, precisely the case excluded here.

## 5. Girth ten and bipartite diameter five

Here $`m=4`$. The rational approximation exponent in Section 2 drops to two, and $`P_m(0)\ne0`$. We use two clusters after squaring the eigenvalues and a trace test on the complement of a single eigenspace.

On just one part let $`S`$ be the restriction of $`A^2`$ and $`B`$ the corresponding block of $`E`$. With $`J`$ the $`N`$ by $`N`$ all-ones matrix, the formula $`P_4(X)=X^4-3zX^2+z^2`$ gives

```math
B=\sigma(J-S^2+3zS-z^2I),\qquad
Y=2S-3zI,\qquad Y^2=5z^2 I+4J-4\sigma B. \tag{13}
```

The integer symmetric matrices $`B,Y`$ commute because $`S`$ has constant row sum $`d^2`$. The diagonal of $`Y`$ equals $`2-z`$ and all off-diagonal entries are zero or two, since there are no four-cycles. On the constants $`Y`$ has eigenvalue $`2d^2-3z`$. On the orthogonal complement the simultaneous eigenvalues $`y,b`$ of $`Y,B`$ satisfy

```math
y^2=5z^2-4\sigma b,\qquad |b|\le a,\qquad
y=\pm\sqrt5\,z+O(a/z). \tag{14}
```

Consequently the sum of the nonprincipal $`y`$, divided by $`Nz`$, tends to $`-1`$. The principal contribution after this division is $`O(z/N)=o(1)`$.

### 5.1. Irrational roots have small total trace

Factor the characteristic polynomial of $`Y`$ with its one constant eigenvalue removed. In a nonlinear monic irreducible factor $`Q`$ over the rationals let $`D_+,D_-`$ count the roots in the two clusters and set $`D=D_++D_-`$, $`q=D_+-D_-`$. We prove uniformly that

```math
|q|/D=O\!\left(\sqrt{\log\ell/\ell}\right),
\qquad \ell=\log z.
```

If $`D\gt\ell`$, within-cluster differences are $`O((1+a)/z)`$ and all other differences are $`O(z)`$ by (14). Taking logarithms of the nonzero integer discriminant and dividing by $`\ell`$ gives

```math
0\le D(D-1)-2\big(D_+(D_+-1)+D_-(D_--1)\big)
+O(D^2\log\ell/\ell).
```

The main expression is $`D-q^2`$, giving the claim.

For $`D\le\ell`$ suppose $`q\ne0`$. The integer sum of the roots $`t_Q`$ satisfies $`t_Q=q\sqrt5\,z+O(Da/z)`$. Put $`\epsilon=1`$ if $`q\gt0`$ and $`\epsilon=-1`$ if $`q\lt0`$. The number

```math
\prod_{Q(y)=0}(qy-\epsilon t_Q)
```

is an integer. It cannot vanish since $`Q`$ has no rational root. The $`(D+|q|)/2`$ terms in the more numerous cluster have magnitude $`O(D(1+a)/z)`$. The rest have magnitude $`O(Dz)`$. Hence

```math
1\le (K D(1+a))^D z^{-|q|}
```

for an absolute constant $`K`$. This gives $`|q|/D=O(\log\ell/\ell)`$ and proves the claim.

By (14), summing with factor multiplicities, all nonlinear factors together contribute at most $`O(N\sqrt{\log\ell/\ell})=o(N/(1+a))`$ in absolute value to the trace of $`Y/z`$.

### 5.2. The exceptional eigenspace

Linear factors must occur by the trace limit. Their roots are integers. By (14), for large $`z`$ there is at most one possible **absolute value** $`t`$ of such a root, since the interval about $`\sqrt5\,z`$ has length tending to zero. Each gives the same corresponding eigenvalue of $`B`$,

```math
b_0=\sigma(5z^2-t^2)/4.
```

This is rational and an algebraic integer, hence an integer. It is nonzero since $`\sqrt5`$ is irrational and $`z\gt0`$. In particular $`a\ge1`$, excluding gap zero as well.

Apply Section 3 to $`C=B-b_0 I`$ with $`M=2a`$, $`n=N`$ and $`r=\mathop{\mathrm{rank}} C`$. The absolute row sums are at most $`2a`$. The trace of $`B`$ is zero, $`N-r`$ eigenvalues equal $`b_0`$ and the others have magnitude at most $`a`$. Therefore $`N-r\le ar`$ and $`r\ge N/(1+a)`$.

Let $`\Pi`$ be the orthogonal projection onto the image of $`C`$. On the nonprincipal subspace the kernel of $`C`$ is exactly the sum of the $`Y`$-eigenspaces for $`t,-t`$, by (13). Thus the trace estimate of Section 5.1 gives

```math
\mathop{\mathrm{tr}}\big((Y/z+I)\Pi\big)=r+o(r).
```

The possible single principal term of $`Y/z`$ is $`O(z)=o(r)`$. On the other hand all entries of $`Y/z+I`$ have magnitude at most $`2/z`$, so by (10),

```math
\mathop{\mathrm{tr}}\big((Y/z+I)H\big)=o(r).
```

Now $`\Pi-H`$ is positive semidefinite of trace at most $`27r/100`$ by (9). The nonprincipal eigenvalues of $`Y/z+I`$ have absolute value at most $`1+\sqrt5+o(1)`$. In a common eigenbasis we get

```math
r+o(r)=\mathop{\mathrm{tr}}\big((Y/z+I)(\Pi-H)\big)
\le(1+\sqrt5+o(1))\frac{27r}{100}+O(z).
```

Since $`27(1+\sqrt5)\lt100`$, this is a contradiction. This completes the proof in both settings.
