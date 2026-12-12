# A density gap for discrete logarithms of affine subspaces

[Earlier question](affine-subspace-question.md) · [Finite checks](check-affine.py) · [Issue 1122](https://github.com/1337isnot1337/solved-conjectures/issues/1122)

This answers the construction question raised in the [earlier note](affine-subspace-question.md), including the case where only the integer representatives must be Sidon. It is partial progress on [Erdős 44](https://www.erdosproblems.com/44) and [329](https://www.erdosproblems.com/329). Both unrestricted problems remain open.

## Statement

Let $`F=\mathbb F_{q^2}`$, let $`V`$ be any additive subgroup of order $`q`$, and put $`W=u+V`$ with $`u\notin V`$. Suppose $`V`$ is **not** a scalar multiple of $`\mathbb F_q`$. As $`q\to\infty`$ the following bounds are uniform.

1. A subset of $`W`$ whose products determine their unordered factors, including squares, has at most $`(9/10+o(1))q`$ points.
2. Choose any generator of $`F^\times`$, and represent the logs of $`W`$ in any interval of $`L=q^2-1`$ consecutive integers. Every integer Sidon subset of these representatives has size at most $`(299/300+o(1))q`$.

For a scalar multiple of $`\mathbb F_q`$, all $`q`$ points work by Bose–Chowla. Indeed, different dilates of the affine line have at most one point in common, and no nonidentity dilation fixes it.

The distinction in part 2 matters. A nonzero modular difference can lift to two different integer differences. When the stabilizer has size two, every repeated ratio could in principle split between the two lifts. We rule this out by testing three related ratios in a short arc simultaneously.

## Ratios and directions

The elements $`a\in F`$ satisfying $`aV\subseteq V`$ form a subfield $`K`$, since every nonzero such element permutes $`V`$. Write $`s=|K|`$. As $`V`$ has dimension at least two over $`K`$, we have $`s^2\le q`$. Put
```math
 D=\{v/w:v,w\in V\setminus\{0\}\}.
```
Then
```math
 |D|\ge q^2/s-1. \qquad (1)
```

To see this, apply [Simeon Ball, Theorem 1.1](https://web.mat.upc.edu/simeon.michael.ball/hassedirection.pdf#page=2) to $`V\times V`$ in the affine plane over $`F`$. Its $`q^2`$ points determine $`|D|+2`$ directions, counting the axes. There is a missing direction since $`|D|\le(q-1)^2`$. An invertible linear change sending a missing direction to the vertical makes the set a graph. Each nonempty intersection with a line in a determined direction originally had size divisible by $`s`$, by linearity over $`K`$. The theorem's maximal power of the characteristic dividing all those sizes is therefore at least $`s`$. If larger, it exceeds two and Ball's linearity conclusion makes the transformed set linear over that larger subfield. The coordinate change commutes with scalars, so this would enlarge the stabilizer of $`V`$. The one-direction case is impossible. Ball's lower bound is thus $`q^2/s+1`$ directions, proving (1).

For $`r\in F^\times\setminus\{1\}`$, let $`m(r)=|W\cap rW|`$, counting ordered pairs of ratio $`r`$. If $`r\notin D`$, the two direction spaces are complementary, so $`m(r)=1`$. Otherwise the intersection is empty or a coset of $`V\cap rV`$ of size at least $`s`$ and divisible by $`s`$. Call a pair of distinct points *bad* if its ratio belongs to $`D`$. The number of ordered bad pairs is
```math
 B=q(q-1)-(q^2-1-|D|)=|D|-q+1\ge q(q-s)/s. \qquad (2)
```

## Counting along lines

Each affine $`K`$-line of $`W`$ has either all or none of its distinct pairs bad. In fact on $`x+Kw`$, with $`0\ne w\in V`$, a repeated ratio for $`x+aw,x+bw`$ means that some nonzero scalar $`c`$ sends both points into $`V`$. Equivalently $`cx,cw\in V`$, independently of the distinct parameters $`a,b`$.

For a retained subset of size $`\alpha q`$, take a uniformly random line and let $`Z`$ be its retained fraction. Every point occurs equally often and each distinct pair determines one line. Sampling two different points of a random line therefore gives a uniform ordered distinct pair. It follows that
```math
 \mathbb E Z=\alpha,\qquad
 \mathop{\mathrm{Var}} Z=\alpha(1-\alpha)\frac{q-s}{s(q-1)} .
```
The probability of a bad line is $`B/(q(q-1))\ge(q-s)/(s(q-1))`$. Cauchy–Schwarz gives
```math
 \mu=\mathbb E[Z\mid\text{bad line}]
 \ge\alpha-\sqrt{\alpha(1-\alpha)}. \qquad (3)
```

Suppose each nonidentity ratio occurs at most $`h`$ times in the retained set. Take $`h=1`$ in part 1 and $`h=2`$ in part 2, since each of the two possible integer lifts occurs at most once. At most $`B/s`$ ratios contribute to bad pairs. The $`B/(s(s-1))`$ bad lines therefore have at most $`h(s-1)`$ retained ordered pairs on average. Convexity gives
```math
 (s\mu)(s\mu-1)\le h(s-1),\qquad
 \mu\le\frac{1+\sqrt{1+4h(s-1)}}{2s}. \qquad (4)
```
For fixed $`h`$ the last expression decreases for $`s\ge h+1`$ (differentiate, or substitute the positive root in the quadratic).

For $`h=1`$ and $`s\ge4`$ this is at most $`(1+\sqrt{13})/8\lt 3/5`$, excluding $`\alpha\ge9/10`$ by (3). For $`s=2,3`$ simply count all pairs. The number retained is at most $`q(q-1)-(1-1/s)B`$, giving $`\alpha^2\le7/9+O(1/q)`$. This proves part 1. For $`h=2`$ and $`s\ge3`$, (4) is at most $`(1+\sqrt{17})/6\lt 0.86`$, excluding $`\alpha\ge0.99`$. Only $`s=2`$ remains.

## Three short arcs in characteristic two

Write $`t(r)=(\log r)/L`$ in $`\mathbb R/\mathbb Z`$ using the chosen generator. Write $`\|t\|`$ for distance to zero on this circle. Take $`a=1/5`$, and let
```math
 E=\{r\in F^\times\setminus\{1\}:\|t(r)\|\lt a\}.
```
We claim
```math
 \frac{|D\cap E|}{q^2}\ge\frac{1/2-(1-3a)^2}{3}-o(1)
 =\frac{17}{150}-o(1). \qquad (5)
```

Indeed $`D\setminus\{1\}`$ is permuted by $`r\mapsto1-r`$ and, in characteristic two, by $`r\mapsto r/(1-r)`$. This follows by writing a ratio as $`v/w`$ and using $`w-v\in V`$. The three short-arc tests on these two images and $`r`$ test the three pairwise distances among $`0,t(r),t(1-r)`$.

Over all $`r\ne0,1`$ the last two coordinates are jointly equidistributed on the unit torus as $`q\to\infty`$. For fixed nonzero frequency pair $`(j,k)`$ the unnormalized Fourier coefficient is the Jacobi sum of $`\chi^j,\chi^k`$, where $`\chi(r)=\exp(2\pi i t(r))`$. If one character is trivial or their product is trivial its modulus is one for large $`q`$. Otherwise its modulus is $`q`$. For completeness, for any nontrivial additive character $`\psi`$ and nontrivial multiplicative character $`\eta`$, the Gauss sum $`G(\eta)=\sum_{x\ne0}\eta(x)\psi(x)`$ has squared modulus $`q^2`$ by grouping the double sum by the ratio of its arguments. Grouping $`G(\chi^j)G(\chi^k)`$ by the sum of its arguments gives the Jacobi sum times $`G(\chi^{j+k})`$ when the product character is nontrivial. For inverse characters substitute $`r/(1-r)`$. These estimates are independent of the generator.

For two uniform independent circle points together with zero, all three distances are at least $`a`$ on a region of area $`(1-3a)^2`$. In either ordering the three circular gaps are at least $`a`$ and sum to one, giving two triangles each of area $`(1-3a)^2/2`$. Their boundary has area zero. By (1) at least $`(1/2-(1-3a)^2-o(1))q^2`$ members of $`D\setminus\{1\}`$ pass at least one test. Each test has exactly $`|D\cap E|`$ successes there. This proves (5).

## The integer cut

Let $`A`$ be the retained integer Sidon set, translated into $`[0,L)`$. Translation does not change its differences. Pass to a subsequence along which $`|A|/q\to\alpha`$ and
```math
 \frac1q\sum_{b\in A}\delta_{b/L}\ \longrightarrow\ f(x)\,dx
```
weakly on $`[0,1]`$, with $`\int f=\alpha`$ and $`\int f^2\le1`$. To justify the density assertion, initially take any weak limit. Smooth the discrete measure by the probability density of an interval of fixed length $`\epsilon`$. The squared $`L^2`$ norm on the real line is bounded by
```math
 \frac{|A|}{q^2\epsilon}
 +\frac{1}{q^2\epsilon^2}
   \sum_{d\in\mathbb Z\setminus\{0\}}(\epsilon-|d|/L)_+
 \le \frac{1}{q\epsilon}+\frac{L}{q^2}.
```
Here each nonzero integer difference occurs at most once and the triangular sum is bounded by its integral after omitting zero. The triangular kernel is continuous, so the smoothed limit has norm at most one. Sending $`\epsilon`$ to zero and using weak compactness in $`L^2`$ proves the assertion.

For each $`r\in E`$ let $`S_r,T_r`$ count retained ordered pairs with difference congruent to $`\log r`$ whose absolute difference is respectively below $`aL`$ or above $`(1-a)L`$. Both are zero or one and these are all possible lifts. Put $`R_r=m(r)-S_r-T_r`$. Then
```math
 \mathbf1_D(r)\le1-S_r+T_r+R_r.
```
The only case needing explanation is $`r\in D`$ with $`S_r=1`$ and $`T_r=0`$. Then $`m(r)`$ is positive and even, so $`R_r\ge1`$.

Put $`\Delta=1-\alpha^2`$. The discarded ordered pairs over all ratios total $`(\Delta+o(1))q^2`$. Sum the last inequality over $`E`$, divide by $`q^2`$ and pass to the limit. Since the limit has a density, pairs on the distance boundaries have measure zero. By (5),
```math
 \frac{17}{150}\le 2a+\Delta-\int_0^1\int_0^1 H(x,y) f(x)f(y)\,dx\,dy,\qquad
 H(x,y)=\mathbf1_{|x-y|\lt a}-\mathbf1_{|x-y|>1-a}. \qquad (6)
```
Write $`f=\alpha+g`$. Then $`\int g=0`$ and $`\int g^2\le\Delta`$. Each row of $`H`$ has absolute integral $`2a`$ (integrate its absolute value), and its signed integral is $`h(x)=2\min(x,a,1-x)`$. Thus
```math
 \int h=2a(1-a)=\frac8{25},\qquad
 \int(h-8/25)^2=\frac83 a^3-4a^4=\frac{28}{1875}\lt\frac1{64}.
```
The cross term is bounded in absolute value by $`\sqrt\Delta/4`$ by Cauchy–Schwarz. The quadratic term in $`g`$ has magnitude at most $`2a\Delta`$ by $`2|g(x)g(y)|\le g(x)^2+g(y)^2`$. Hence (6) implies
```math
 \frac1{30}\le\frac{43}{25}\Delta+\frac14\sqrt\Delta .
```
If $`\alpha\ge299/300`$, then $`\Delta\lt1/150`$ and $`\sqrt\Delta\lt1/12`$. The right side is below $`43/3750+1/48\lt1/30`$, a contradiction. This proves part 2.

## Consequence and scope

For a fixed infinite integer Sidon set, consider a block of these logs represented in $`[m,m+L)`$ with $`m\ge0`$. Divide the number belonging to the set by $`\sqrt{m+L}`$. The limsup is at most $`299/300`$ even when we **allow** subfield lines. Indeed those lines give affine Bose–Chowla blocks, for which the [one-period retention theorem](retention.md) gives $`1/\sqrt2`$ when $`m\le L`$. For $`m>L`$ use the trivial bound of $`q`$ points. Thus a construction yielding limsup one cannot get all but a negligible fraction of its points this way.

This does not address arbitrary nonlinear sets, unions of blocks, or subspaces through zero. The [binary Sidon-space problem](https://github.com/1337isnot1337/solved-conjectures/blob/c4442c41ca8f40d37d1e062b2d056d0d8506051a/research/binary-sidon-spaces/README.md) concerns exact multiplicative uniqueness through zero and has a different proof.

The question and the direction-plus-variance idea come from the [previous contribution](affine-subspace-question.md). The argument above adds the integer lift analysis. The [script](check-affine.py) checks small fields and the rational constants. The proof is written, with author checks only and no Lean verification.

Run `python3 research/erdos-44-sidon-extension/check-affine.py` from the repository root. With the direction space scaled to contain one, the check covers all non-line cosets for $q=4,8,9$ and all those with stabilizer of size four for $q=16$. It tests 18, 1078, 96 and 300 cosets respectively. The binary cut check uses greedy integer Sidon subsets for one generator at all cuts between consecutive marks. These finite checks do not replace the asymptotic argument.
