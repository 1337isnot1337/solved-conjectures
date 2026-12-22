# How many nonquadratic coordinates does a finite construction need?

[Problem 1192](https://www.erdosproblems.com/1192) · [issue 802](https://github.com/1337isnot1337/solved-conjectures/issues/802) · [transfer to the integers](https://github.com/1337isnot1337/solved-conjectures/blob/934fb38cef0a3cab0c2a052336ddeb40d317d3ed/research/erdos-1192-square-mean-bases/VECTOR-TRANSFERS.md)

**Partial result, 11 December 2026.** We find the sharp threshold for energy alone. This rules out bounded unions of quadratic images in the vector group approach in every fixed input dimension. The basis question is open.

Fix $r\ge 3$, $d\ge 1$ and a prime $p>r$. In $`G=\mathbb F_p^{rd}`$ write $`E_r(B)`$ for the number of ordered equal-sum pairs of $r$-tuples from $B$, with repetitions. The goals $`rB=G`$ and $`E_r(B)\ll p^{rd}`$ force $`|B|\asymp p^d`$ by counting tuples and applying Cauchy–Schwarz. A power-saving exceptional set for coverage would also suffice by the transfer lemma.

Put

```math
 n=r-1,\qquad k=\min(d,n),\qquad
 \delta=kn-\frac{k(k+1)}2.
```

For example, $`\delta=1`$ in order three in **every** input dimension. In order four it is 2 for one input and 3 for two or more. For $`d\ge r-2`$ it is $`\binom{r-1}2`$.

**Theorem.** Let $`0\le h\le (r-1)d`$ be an integer.

1. Suppose $B$ contains at least $`c p^d`$ distinct points of the form $`Q(x)+e`$, where $`x\in\mathbb F_p^d`$, the coordinates of $Q$ have total degree at most two and the errors belong to a set $T$ with $`|rT|\le p^h`$. Then $`E_r(B)\gg_{r,d,c} p^{rd}(1+p^{\delta-h})`$.
2. There exist graphs $`B=\{(x,Q_0(x),f(x)):x\in\mathbb F_p^d\}`$ with $`(r-1)d-h`$ quadratic coordinates in $Q_0$ and $h$ further coordinates in $f$ for which $`E_r(B)\ll_{r,d} p^{rd}(1+p^{\delta-h})`$. The latter coordinates can have degree at most $r$. In dimensions $`d\ge 2r-4`$, degree three suffices, irrespective of the order.

An $h$-dimensional error subspace permits $h$ completely arbitrary coordinate functions. At least $`\delta`$ are necessary, and exactly that many suffice **for energy**. For a bounded number of colors with these parameters and union of size $`\gg p^d`$, apply the lower bound to a largest color. The quadratic maps need not be injective or the same in different colors.

## 1. The first two moments

For a tuple of $r$ column vectors define

```math
 s=\sum_i x_i,\qquad M=\sum_i x_i x_i^{\mathsf T}.
```

These determine the sum under every quadratic map. The centered matrix $`M-ss^{\mathsf T}/r`$ has rank at most $k$ since the $r$ centered vectors sum to zero. A symmetric matrix of rank $j$ has a radical of codimension $j$ and induces a symmetric form on the quotient. There are $`O_d(p^{j(d-j)})`$ such subspaces by counting ordered bases, and at most $`p^{j(j+1)/2}`$ forms on each quotient. Hence the number of pairs $`(s,M)`$ is at most

```math
 O_d\left(p^{d+k(2d-k+1)/2}\right)
 = O_d\left(p^{rd-\delta}\right),
```

using either $k=d$ or $k=n$. The sum of the errors adds at most $`p^h`$ possibilities. Cauchy–Schwarz on tuples from the given points gives the lower bound with $`p^{\delta-h}`$. Identical tuples supply the other term.

## 2. Cost of keeping all the moments

Let $V$ count pairs of tuples giving the same $`(s,M)`$. We show

```math
 V\asymp_{r,d} p^{rd+\delta}.                                  \tag{1}
```

The preceding count proves the lower bound. For the upper bound choose $s$ in $`p^d`$ ways and subtract $`s/r`$ from every column on both sides. The rows of the two resulting matrices lie in

```math
 H=\{u\in\mathbb F_p^r:\sum_i u_i=0\}.
```

The dot product on $H$ is nondegenerate since $`p\nmid r`$. Pair corresponding rows, obtaining $d$ vectors in $`H\oplus H`$ with form $`(u,v)\cdot(u',v')=u\cdot u'-v\cdot v'`$. Equality of the second moments says these vectors span a totally isotropic subspace, meaning that every inner product on it vanishes. Its dimension $j$ is at most $k$ since it lies inside its orthogonal complement.

Suppose the first $a$ independent basis vectors have been chosen. Their orthogonal complement has dimension $`2n-a`$ and its radical is their span. Since $`a\lt j\le n`$, the quadratic form on the complement is nonzero. It has at most $`2p^{2n-a-1}`$ zeros, by choosing a direction of nonzero norm and restricting to parallel lines. Multiply these bounds for $`0\le a\lt j`$ and divide by the $`\asymp_j p^{j^2}`$ ordered bases per subspace. The $d$ row pairs can then be chosen in at most $`p^{dj}`$ ways. Thus

```math
 V\ll_{r,d} p^d\sum_{j=0}^k p^{L(j)},\qquad
 L(j)=dj+2nj-\frac{3j^2+j}2.
```

Successive differences are $`d+2n-3j+1\ge 1`$ through $k$, and $`d+L(k)=rd+\delta`$. This proves (1).

## 3. How many tuples survive further moments?

For $`3\le s\le r`$ write $V_s$ for the count of pairs agreeing on all monomials of degree at most $s$. We will use

```math
 V_s\ll_{r,d} p^{rd}
 \quad\text{if }s=r\text{, or if }s=3\text{ and }d\ge 2r-4.    \tag{2}
```

For $s=r$, apply the moment equalities to the powers of the linear form $`z\cdot x`$, with formal indeterminates $z$. Newton's identities, valid here since $p>r$, show that the two products of the $r$ factors $`T-z\cdot x_i`$ agree. Unique factorization gives the same multiset of input vectors. There are at most $`r!p^{rd}`$ such pairs.

Here is a different count that only uses cubics. For each input $x$ form the augmented column $`u=(1,x)`$. Give the first $r$ columns sign $+1$ and the others sign $-1$. The signed sums of the second and third tensor powers vanish, entry by entry. Suppose the $2r$ columns together have rank $j$. Choose $j$ independent columns. Their signed second moment has rank $j$, since it is $`U D U^{\mathsf T}`$ with $U$ of full column rank and $D$ invertible diagonal. The other columns therefore include another $j$ independent ones, and $j\le r$.

Fix the two index sets. Choose the first frame in at most $`p^{dj}`$ ways. Choose all the columns outside both frames in at most $`p^{(2r-2j)(j-1)}`$ ways, since they lie in the span of the first frame with first coordinate 1. The second frame has only $`O_r(1)`$ possibilities.

To see this, use coordinates in the common span. In these coordinates let $U$ now denote the unknown square matrix of second-frame columns $u_i$. Its signed second moment $M$ and every contraction $`T_\ell`$ of its signed third moment against a linear functional $`\ell`$ are known from the other columns. The passage to coordinates can be made by applying a fixed left inverse of the first frame in every tensor factor. We have

```math
 M=UDU^{\mathsf T},\qquad
 T_\ell M^{-1}=U\,\mathrm{diag}(\ell(u_i))\,U^{-1}.
```

The common eigenlines of this family are exactly the column lines of $U$. Indeed, two different columns can be separated by some linear functional. Each line has one normalization with original first coordinate 1. Only a permutation can remain.

The exponent in this count is

```math
 dj+(2r-2j)(j-1)=rd+(r-j)(2j-2-d).
```

For $j=r$ the last term vanishes, and for $j\le r-1$ it is nonpositive under $`d\ge 2r-4`$. This proves (2).

## 4. Matching graphs

Take $`b=(r-1)d-h`$. Choose $b$ independent uniform linear forms on the upper triangle of $`xx^{\mathsf T}`$ to make $Q_0$. Independently sample $h$ polynomials $f$ with uniform coefficients on all monomials of degree at most $s$, choosing $s$ as in (2).

There are $`p^{(2r-1)d}`$ pairs with equal first moments. Among these, if the second moments differ, each linear measurement of the difference is uniform. For any pair counted outside $V_s$, at least one monomial has a nonzero sum difference. Its random coefficient makes the sum difference of each sampled polynomial uniform. By independence,

```math
 \mathbb E E_r(B)
 = V_s+p^{-h}\left[V-V_s+p^{-b}\left(p^{(2r-1)d}-V\right)\right]
 \ll_{r,d} p^{rd}+p^{rd+\delta-h}.
```

Some choice meets the bound. The graph contains $`p^d`$ distinct points. At $`h=\delta`$ Cauchy–Schwarz guarantees positive-proportion coverage. The estimate gives no power saving on the **uncovered** proportion.

## 5. The loss survives digit encoding

Encode vectors as integers in base $p$ with digits in $`[0,p-1]`$. For any fixed vector sum in the field, its ordinary coordinate totals have at most $`r^{rd}`$ possible tuples, since each total is between 0 and $`r(p-1)`$ with prescribed residue. Each such tuple gives a single integer sum. Cauchy–Schwarz inside each vector fiber shows the integer energy is at least $`r^{-rd}`$ times the vector energy. Extra collisions between different fibers can only increase this. The bound persists on reducing modulo $`p^{rd}`$, adding translates to correct carries or enlarging the encoded set. Thus even a separate coverage argument for bounded unions with $`h\lt\delta`$ cannot make this encoding work at linear energy.

## Checks and limits

[check_algebra.py](check_algebra.py) counts the two-moment fibers on small fields, checks the row-space count independently, checks frame recovery, and exhausts a small family to test the averaging formula. The numerical checks do not establish an asymptotic estimate. This is a self-checked partial result with no independent review. The theorem has a [Lean proof](FORMALIZATION.md).
