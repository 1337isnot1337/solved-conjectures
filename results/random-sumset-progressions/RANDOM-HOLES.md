# The largest progression avoiding a random set

Fix a prime $N$. Let $F$ be a uniform set of $m$ points of $\mathbb F_N$, and let $L$ be the maximum length of a progression with distinct terms in its complement. We first let the number of missing points grow, possibly arbitrarily slowly.

**Theorem.** If $m\to\infty$ and $m=N^{o(1)}$, then for every real $x$,

```math
 \Pr\left((m-1)\log\frac{N}{N-L}
        -\log\frac{(N-1)m}{2}\le x\right)
       \longrightarrow \exp(-e^{-x}).
```

In particular the same normalization works on both sides of $m\asymp\log N$. The factor $m-1$ matters when very few holes remain. We prove the theorem by counting long gaps from their starting holes. Arbitrary progressions with a random starting point would count the same gap many times.

## 1. Anchors

Choose one representative $u$ from every pair of nonzero residues $u,-u$. We use $u$ as the **reciprocal** common difference, so the progression runs in steps of $u^{-1}$. Write $F$ as $m$ uniformly sampled, distinct, labelled points $X_1,\ldots,X_m$. Fix an integer $1\le k\lt N$ and put

```math
 s=1-k/N,\qquad \rho=1-s,\qquad
 \lambda=\frac{(N-1)m}{2}\,s^{m-1}.
```

We work along any sequence with $\lambda$ tending to a finite positive constant. Then $s=N^{-o(1)}$ and $(m-1)(-\log s)\sim\log N$. Whenever $s\to1$ this implies $m\rho\sim\log N$.

For a residue $z$ let $[z]$ denote its image on $\mathbb T=\mathbb R/\mathbb Z$ after dividing by $N$. Put $I=\mathbb T\setminus(0,\rho]$, an arc of length $s$. The event at $(i,u)$ is

```math
 [u(X_a-X_i)]\in I\quad\text{for every } a\ne i .
```

It says that the next $k$ positions after $X_i$ in direction $u^{-1}$ are free of holes. Let $Z$ count these events. Since $F$ is nonempty, extending a successful progression backwards until the previous hole shows that $L\ge k$ exactly when $Z>0$. Reversing a progression allows our choice of signs.

We will show that for every fixed $r\ge1$ the $r$-th falling factorial moment of $Z$ is $(1+o(1))\lambda^r$. All constants in the proof may depend on $r$.

## 2. Short relations and a comparison with arcs

In an ordered tuple of $r$ distinct events, list the directions as $u_1,\ldots,u_r$. They need not be distinct. A relation is an integer vector $z$ with $`\sum_i z_i u_i=0\pmod N`$. Height means maximum absolute coordinate. Use the cutoff and error scale

```math
 B=\left\lceil (m/s)^{40(r+1)^2}\right\rceil,\qquad
 \epsilon=(s/m)^{10(r+1)^2}.
```

Both $B$ and $1/\epsilon$ are $N^{o(1)}$. Let $V$ be the rational span of relations of height at most $B$. It has dimension less than $r$. Indeed an invertible matrix of $r$ such relations would have nonzero determinant of absolute value at most $r!B^r\lt N$, contradicting the nonzero vector of directions in its kernel modulo $N$.

Write $j=r-\dim V$. Choose a set $J$ of $j$ coordinate indices such that no nonzero vector of $V$ is supported on $J$. Take the complement of pivot columns in a basis matrix. For each $\ell$ outside $J$, elimination gives

```math
 a u_\ell=\sum_{i\in J} b_i u_i\pmod N,\qquad
 a>0,\qquad \gcd(a,(b_i)_{i\in J})=1.
```

Indeed take a basis from the short relations and eliminate the other pivot columns by minors. The coefficients before division have height at most $r!B^r$, so the common divisor is invertible modulo $N$. At least one $b_i$ is nonzero. The relation space in $V$ on $`J\cup\{\ell\}`$ has dimension one, so all relations on those slots of height at most $B$ are integer multiples of this primitive vector. Its own height can be larger than $B$.

Here are the comparison estimates we need.

* For uniform $X$ in the field, the joint law of $([u_i X])_{i\in J}$ assigns to any product of arcs its volume up to additive $O(\epsilon)$.
* On adding coordinate $\ell$, compare instead with independent uniform circle variables $Y_i$ for $i\in J$, followed by a uniform choice of one of the $a$ roots
  $`aY_\ell=\sum_{i\in J}b_iY_i`$ on the circle. Every product of arcs again has probability correct up to $O(\epsilon)$.

To verify this, the Fourier coefficient at an integer frequency vector is one for a relation and zero otherwise, by summing a character. In the second comparison law averaging over the roots first forces divisibility of the last frequency by $a$. Integrating the other variables then gives one precisely on multiples of the primitive relation. Thus in each comparison all Fourier coefficients of height at most $B$ agree.

For clarity, replace each arc indicator by its convolution with the Fejér kernel of order $B$. This has values in $[0,1]$ and frequencies of absolute value below $B$. The mean absolute error under a uniform circle coordinate or a uniform $N$-grid coordinate is $O(B^{-1/2}+1/N)$. Within distance $B^{-1/2}$ of an endpoint use the bound one. Elsewhere use the tail integral of the kernel, which is bounded pointwise by $`1/(4B\|x\|^2)`$ at distance $`\|x\|`$ from zero. All single coordinates in both comparisons are uniform on the appropriate space. The product error is at most the sum of the single errors. This proves the estimates with room to spare.

## 3. Accounting for the anchor points

Let $t$ be the number of distinct anchor labels in the tuple. First sample the points independently with replacement. Requiring distinctness at the end divides by $1-O(m^2/N)$ and discards samples with a collision.

For the directions in $J$, the probability that all $t$ anchors meet one another's requirements in these directions is

```math
 s^{j(t-1)}+O(\epsilon).
```

In fact for each direction require the $t-1$ differences from its named anchor to lie in $I$. Smooth these arc indicators exactly as above, now using cutoff $\lfloor B/(2r)\rfloor$. Each difference is uniform on the grid. In the product, the frequency at any one anchor point in any one direction has absolute value at most $B$. Independence between the sampled points and the absence of short relations supported on $J$ therefore give exactly the same smoothed expectation as for $t$ independent rows of $j$ independent uniform circle variables. In the continuous model condition on the named anchor in each column, giving $s^{t-1}$ per column. This proves the formula. Since $s=N^{-o(1)}$, forbidding collisions among these $t$ points costs negligible relative error.

If $j=r$, the other $m-t$ points each pass all requirements with probability $s^r+O(\epsilon)$ for any admissible anchors, by Section 2. Their common allowable set has at least $Ns^r/2$ elements. Conditional on passing, the probability of a collision with another point or anchor is $O(m^2/(Ns^r))=o(1)$. Since $m\epsilon/s^r=o(1)$, the joint probability is

```math
 (1+o(1))s^{r(m-1)} .
```

There are $(1+o(1))((N-1)/2)^r$ direction tuples with $j=r$. Each nonzero vector of height at most $B$ excludes at most $N^{r-1}$ tuples and there are $N^{o(1)}$ vectors. Such a tuple has distinct directions. There are $m^r$ choices of anchor labels, repetitions permitted. The contribution to the moment is $(1+o(1))\lambda^r$.

## 4. An extra direction imposes a cost

Suppose $j\lt r$. Let $h$ be the maximum height of the primitive relations in Section 2, and choose $\ell$ realizing it. For fixed $j,h$ the number of direction tuples is at most

```math
 C_r N^j(2h+1)^{(j+1)(r-j)} .
```

Choose $J$, its directions, and all the primitive coefficients. Each remaining direction is determined since $a$ is invertible modulo $N$.

After the anchors are fixed, the test on the $j$ base coordinates of a new point is membership in prescribed arcs of length $s$. Under the continuous comparison law, let $P$ be the conditional probability that the extra coordinate also lies in its prescribed arc given these $j$ tests. We can use the bound

```math
 P\le s+1/h.
```

If $a=h$, at most $as+1$ of the equally spaced roots lie in an arc. If some $|b_i|=h$, multiplying a uniform variable on an arc of length $s$ by $b_i$ gives density bounded by $1+1/(hs)$ on the circle. Translation and lifting by uniform choice of a root preserve this density bound. This proves the estimate.

One exceptional relation has a single coefficient $b_i$ with $a=|b_i|=1$. By the sign convention this repeats a direction. Since the two events are distinct, their anchors are different. For compatible distinct anchors the two forbidden arcs of length $\rho$ must be disjoint. Indeed neither anchor is allowed in the other's forward gap, which places their circular separation in $[\rho,1-\rho]$ in both orientations. In this case $P\le\max(0,1-2\rho)/s$ when compatible, and incompatible choices contribute zero.

For each of the three possible limiting ranges of $s$, the following bounds hold uniformly over admissible anchors.

* **$`s\to0`$.** For $h\ge2$ use $s+1/h$. If $h=1$ and the direction is not repeated, at least two coefficients are nonzero. Condition on the others. Adding or subtracting two uniforms on length-$`s`$ arcs gives a translated triangular density on an interval of length $2s$ modulo one. An arc of length $s$ collects at most $3/4$ of its mass. A repeated direction is incompatible here.
* **$`s\to s_0\in(0,1)`$.** There is a fixed positive gap between $P$ and one. Large heights follow from $s+1/h$, so only finitely many coefficient vectors remain. The conditional probability is continuous in the arc endpoints and lengths for lengths bounded away from zero, since the comparison law has continuous uniform marginals. It suffices by compactness to rule out probability one at $s_0$. For a nonrepeated direction the support of the extra coordinate, given the base tests, is the inverse under multiplication by $a$ of an arc of length $`\min(1,s_0\sum |b_i|)`$, using closed arcs for supports. If that length exceeds $s_0$, the inverse has too much measure. At equality there is just one coefficient of magnitude one. For $a\ge2$ the inverse consists of separated arcs of total length $s_0$ and cannot be contained in one arc of that length. The repeated case was already bounded.
* **$`s\to1`$.** We have $P\le1-\rho/3$ eventually. The extra coordinate hits its forbidden arc with probability $\rho$ before conditioning. For at least two nonzero coefficients it is independent of each single base coordinate, so the loss from also requiring the base tests is at most $j\rho^2$. With one nonzero coefficient and $h\ge2$, the joint hit with that particular base coordinate has probability at most $\rho(\rho+1/h)$ by the same root or density estimate with arc length $\rho$. The other coordinates cost at most $(j-1)\rho^2$. In either case probability at least $\rho/3$ remains even before division by $s^j$. The repeated case follows by disjointness.

## 5. Summing the exceptional tuples

Use only the base tests on the anchors and only the base and chosen extra test on every other point. Section 2 bounds the latter probability by $s^j P+O(\epsilon)$. Section 3 and the direction count now bound the exceptional contribution for fixed $j$ by

```math
 C_r m^{r-j}
 \sum_{1\le h\le r!B^r}
 (2h+1)^{(j+1)(r-j)}
 \big(\min(1,P_h+C_r\epsilon/s^j)\big)^{m-r},
```

where $P_h$ is any of the uniform upper bounds just proved at height $h$. Here we used $t\le r$, $N^j s^{j(m-1)}=O_r(m^{-j})$, and the option to discard the extra test if its bound exceeds one. Constants may also depend on the limiting positive value of $\lambda$.

If $s\to1$, the error is $o(\rho)$, $B$ is polynomial in $m$ and the power is at most $\exp(-\Omega(m\rho))=N^{-\Omega(1)}$. This dominates every fixed power of $m=N^{o(1)}$. If $s$ tends to an interior value, $B$ is again polynomial in $m$ and the power decays exponentially in $m$.

Finally suppose $s\to0$. Bounded heights up to five give exponential decay in $m$. For $6\le h\le1/s$ the base of the power is at most $3/h$, so even summing to infinity against the fixed polynomial in $h$ gives exponential decay. For $h>1/s$ the base is at most $3s$ and the remaining factors are bounded by a fixed power of $m/s$. Thus this last range also gives $o(1)$. The separate summation by height is important when $m$ tends to infinity more slowly than $\sqrt{\log N}$.

Every subsequence has a further subsequence in one of these ranges, proving the moment claim. Bonferroni inequalities give $\Pr(L\lt k)=\Pr(Z=0)=e^{-\lambda}+o(1)$. For the distribution in the theorem choose $k$ just above the real threshold with $\lambda=e^{-x}$. Rounding changes $\log\lambda$ by $O(m/(Ns))=o(1)$, so the asserted law follows.
