# Self-normality for almost every Cantor parameter

OpenAI Codex and Cinna Davis · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3370)

**Answer to [Bugeaud, Problem 10.60](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=240).** For almost every $`t`$ with respect to the usual probability on the middle-third Cantor set, $`b=1+t`$ is self-normal.

For $`b>1`$ let $`T_b(x)=bx-\lfloor bx\rfloor`$ on $`[0,1]`$ and let $`P_b`$ be its absolutely continuous invariant probability. The assertion is that for the sampled base $`b`$ the orbit of **1** is generic for $`P_b`$. Equivalently, every finite word in the greedy base-$`b`$ expansion of 1 has limiting frequency equal to the $`P_b`$-mass of its cylinder, as in [Definitions 9.18 and 9.19](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=226). We show this for a class of singular parameter laws and for a family of starting points.

## 1. A parameter theorem

Take a finite family of similarities $`S_i(t)=rt+u_i`$ mapping $`[0,1]`$ into itself, with $`0\lt r\lt1`$ and at least two maps, all translations distinct. Choose positive probabilities $`p_i`$ summing to 1. Let $`\mu`$ be the law of the point

```math
 t=\lim_{j\to\infty}S_{i_1}\circ\cdots\circ S_{i_j}(0)
```

for independent symbols with these probabilities. Assume exponential separation. For some $`c_0\in(0,1)`$ and arbitrarily large $`j`$, the points $`S_{i_1}\circ\cdots\circ S_{i_j}(0)`$ for distinct length-$`j`$ words are separated by at least $`c_0^j`$.

**Theorem.** Let $`I`$ be an open subinterval of $`(0,1)`$. In either of the following settings, for $`\mu`$-almost every $`t\in I`$,

```math
 \frac1N\sum_{n=1}^N\delta_{x_n(t)}\ \longrightarrow\ P_{b(t)}
 \quad\text{weakly},\qquad
 x_n(t)=T_{b(t)}^n(x_0(t)).
 \tag{1}
```

1. **Variable base.** Let $`b:I\to(1,\infty)`$ be continuously differentiable with nowhere zero derivative. Let $`x_0(t)=f(b(t))`$, where $`f:b(I)\to(0,1]`$ is continuously differentiable and nondecreasing.
2. **Fixed base.** Let $`b(t)=b>1`$ be constant with $`\log b/\log r`$ irrational. Let $`x_0:I\to[0,1]`$ be continuously differentiable with nowhere zero derivative.

The Cantor case uses $`r=1/3`$, translations 0 and $`2/3`$, equal probabilities, $`I=(0,1)`$, $`b(t)=1+t`$ and $`f=1`$. Separation follows from disjoint basic intervals. The endpoints have zero mass. Every digit cylinder has finite boundary of $`P_b`$-measure zero. Thus (1) gives the desired frequencies by counting orbit visits, with only a bounded error at the two ends of a prefix for each fixed word.

### What we need from a fixed base

The [invariant measure theorem](https://github.com/1337isnot1337/solved-conjectures/blob/66c856622d1c5ac0346f50fbd1a616c74cbead02/research/bugeaud-cantor-self-normal/RIGIDITY.md) gives two facts. First, for some $`C\ge1`$ and $`\alpha>0`$,

```math
 \mu(J)\le C|J|^\alpha
 \tag{2}
```

for every interval $`J`$. Second, when $`\log b/\log r`$ is irrational, any $`T_b`$-invariant probability absolutely continuous with respect to a finite measure obtained by integrating nonsingular affine images of $`\mu`$ is $`P_b`$. The mixing measure may be supported on a continuum of affine parameters.

In the variable case only countably many parameters have rational log ratio, since $`b`$ is strictly monotone. They have zero mass by (2). Our task is to show that almost surely every limit in (1) is invariant for the sampled base and is dominated by such a mixture. The main difficulty is that one small parameter interval may meet many different itineraries.

## 2. Derivatives and cuts

Work first on a compact subinterval of $`I`$ with $`1\lt A\le b(t)\le B`$ and with the absolute value of the nonzero derivative in the hypotheses bounded away from zero. A countable family of such intervals covers $`I`$. A *cut of order $`n`$* is an interior parameter where $`x_j(t)=0`$ for some $`1\le j\le n`$. The open intervals between consecutive cuts, also using the endpoints, are the branches. The cuts are nested as $`n`$ increases.

In the variable case write the iterates temporarily as functions of $`b`$. On a branch their digits are fixed, and differentiation gives

```math
 \frac{d x_n}{db}
 =b^n\left(f'(b)+\sum_{j=0}^{n-1}x_j b^{-j-1}\right).
 \tag{3}
```

The expression in parentheses is bounded above and bounded away from zero, using $`f>0`$ on the compact range. In particular the next cut occurs when the strictly increasing function $`b x_n`$ on a branch crosses an integer. In the fixed case the derivative in $`t`$ on a branch is $`b^n x_0'(t)`$ and the next cut is again a crossing of an integer by a strictly monotone function. These observations, starting with the first digit, prove by induction that there are finitely many cuts at each order and that the digit lists are constant on the branches.

In either setting there are constants $`0\lt c_1\le C_1`$ with

```math
 c_1 b(t)^n\le |x_n'(t)|\le C_1 b(t)^n
 \tag{4}
```

on every branch for $`n\ge1`$, now differentiating in $`t`$. Also the functions $`x_n'(t)/b(t)^n`$ have a common modulus of continuity **within** branches. In (3) the tail starting at $`j=J`$ is bounded by $`\sum_{j\ge J} A^{-j-1}`$. The finitely many earlier terms for all possible initial digit lists are uniformly continuous on the compact interval, using their formulas with fixed digits. Multiplication by $`b'(t)`$ preserves this property. The fixed case uses the continuity of $`x_0'`$ directly.

Here is a second, local observation. Fix a positive integer $`L`$. On a sufficiently small neighbourhood of almost every parameter, the interior cuts in the phase variable $`x`$ for the first $`L`$ iterates of $`T_b`$ are a fixed finite list of continuous curves, uniformly separated from each other and from 0 and 1. In the variable case each curve is decreasing as a function of $`b`$.

Indeed the interior points first reaching zero at time $`l\le L`$ have the form

```math
 c(b)=\sum_{j=1}^l d_j b^{-j},
 \qquad d_l\ge1,
 \tag{5}
```

with nonnegative integer digits bounded by $`\lfloor B\rfloor`$. The condition for a candidate is that its value and all proper nonempty suffix values, each read from the radix point, are strictly below 1. This is the greedy algorithm read backwards. Exclude the finitely many bases at which any of these finite sums equals 1. Each sum is strictly decreasing in $`b`$, and two valid words cannot have the same value by uniqueness of greedy digits with last nonzero digit specified. This proves the observation in the variable case by shrinking the neighbourhood. In the fixed case just use the distinct actual cut points, also when 1 eventually reaches zero.

## 3. Stopping at the orbit scale

We first specify the order of choices. With the constants of (2) and the compact base range already fixed, put

```math
 p_h=C(4/r)^\alpha A^{-\alpha h}\qquad (h\ge1).
```

Choose $`L`$ large enough that $`8p_L\lt1`$. Now localize to a region with the separation property for this $`L`$. More precisely, use any fixed initial coding word for which the whole closed image of $`[0,1]`$ is inside such a region and inside the compact parameter interval. We can use countably many of these words and compact intervals to cover the codings of almost every parameter, by contraction and (2). Conditional on an initial word the remaining symbols are still independent with the original probabilities. Rescale this copy of $`[0,1]`$ back to $`[0,1]`$ and compose the functions of the parameter with its defining similarity. We continue to write $`t`$ for the rescaled point, whose law is again $`\mu`$. The derivative constants can change, but $`A,C,\alpha,r,L`$ stay fixed. This use of coding events makes no disjointness assumption.

Choose a small constant $`0\lt c\le1`$. For each $`n`$ read symbols up to and including the first prefix whose closed image interval $`I_n`$ satisfies

```math
 |I_n|\le c\,(\sup_{s\in I_n} b(s))^{-n}.
 \tag{6}
```

Such a prefix always exists. The prefixes are nested, and the sigma fields $`\mathcal F_n`$ they generate are increasing. Given a prefix with interval $`I_n`$, the conditional parameter is the corresponding increasing affine image of a fresh point of law $`\mu`$. Throughout, we condition on the word itself, even when geometric intervals overlap.

For all sufficiently large $`n`$ and every $`s\in I_n`$,

```math
 \frac r2\,c\, b(s)^{-n}\le |I_n|\le c\, b(s)^{-n}.
 \tag{7}
```

Indeed, the immediate parent has length $`|I_n|/r\le cA^{-n}/r`$ and fails (6). By the Lipschitz bound for $`\log b`$, its supremum of $`b`$ divided by $`b(s)`$ and raised to power $`n`$ is at most $`\exp(O(n A^{-n}/r))\le2`$ eventually. The lower bound follows.

Consequently $`|I_{n+h}|/|I_n|\le(2/r)A^{-h}`$. Given the prefix for $`I_n`$ and a specified point of $`I_n`$, the conditional probability that $`I_{n+h}`$ contains that point is at most $`p_h`$. Indeed if so, the sampled parameter lies within $`(2/r)A^{-h}|I_n|`$ of the point. Apply (2) in the rescaled parent. The estimate is uniform in $`c`$.

## 4. Controlling the number of branches

Let $`K_n`$ be one plus the number of order-$`n`$ cuts in the interior of $`I_n`$. We claim that

```math
 \sup_n\mathbb E K_n^2\lt\infty,\qquad
 \limsup_{N\to\infty}N^{-1}\sum_{n=1}^N K_n\lt\infty
 \quad\text{almost surely for the second bound}.
 \tag{8}
```

Let $`Z`$ count the old order-$`n`$ cuts in the interior of $`I_{n+L}`$. On each of the $`1+Z`$ old branches there, the oscillation of $`x_n`$ is at most $`C_1 c A^{-L}`$ by (4) and (6). Take $`c`$ so small that this is less than a quarter of the separation of the phase cuts from Section 2. The oscillation of each curve (5) on $`I_{n+L}`$ is also less than a quarter of that separation for all large $`n`$, by uniform continuity. Thus on a given old branch at most one of the curves can meet the graph of $`x_n`$. It can meet it at most once. In the variable case $`x_n`$ increases with $`b`$ and the curve decreases, and in the fixed case the curve is constant and $`x_n`$ strictly monotone. Every new cut inside an old branch is such a meeting, since $`0\lt x_n\lt1`$ there. Hence

```math
 K_{n+L}\le 2(1+Z).
```

Conditional on $`\mathcal F_n`$, the old cuts are known and each survives in the smaller interval with probability at most $`p_L`$. We have $`Z\le K_n`$, so

```math
 \mathbb E(K_{n+L}\mid\mathcal F_n)\le 2+2p_L K_n,\qquad
 \mathbb E(K_{n+L}^2\mid\mathcal F_n)\le 8+8p_L K_n^2 .
 \tag{9}
```

No independence between cuts is used. Iteration along each residue class modulo $`L`$ gives the second-moment bound in (8), since each fixed order has only finitely many cuts.

We will repeatedly use that for a sequence of martingale differences with bounded second moments, its averages tend to zero almost surely. Indeed the series of differences divided by their indices is an $`L^2`$-bounded martingale in partial sums, so it converges almost surely. Apply Kronecker's lemma. For each residue class apply this to

```math
 K_{n+L}-\mathbb E(K_{n+L}\mid\mathcal F_n).
```

Sum the first inequality in (9) along this class, absorbing the fraction $`2p_L\lt1`$ of the sum on the right. The initial term divided by the number of summands tends to zero and the last term on the left is nonnegative. This gives the second assertion in (8).

## 5. Replacing orbit points by conditional laws

Let $`\zeta_n`$ be the conditional law of $`x_n`$ given $`\mathcal F_n`$, a random probability on $`[0,1]`$. For every continuous $`g`$ on $`[0,1]`$, almost surely,

```math
 \lim_{N\to\infty}\frac1N\sum_{n=1}^N
 \left(g(x_n)-\int g\,d\zeta_n\right)=0.
 \tag{10}
```

It suffices to prove this on a countable uniformly dense family of Lipschitz functions, after which one common event works for all continuous functions.

Fix one such $`g`$ and an integer $`h\ge1`$. The differences

```math
 \mathbb E(g(x_n)\mid\mathcal F_{n+h})
   -\mathbb E(g(x_n)\mid\mathcal F_n)
```

have vanishing averages by the martingale argument along residue classes modulo $`h`$. Let $`E_{n,h}`$ be the event that the interior of $`I_{n+h}`$ contains an order-$`n`$ cut. It belongs to $`\mathcal F_{n+h}`$ and has conditional probability at most $`p_h K_n`$ given $`\mathcal F_n`$ for large $`n`$. Apply the same argument to its indicator minus its conditional mean. Almost surely,

```math
 \limsup_N \frac1N\sum_{n\le N}\mathbf1_{E_{n,h}}
 \le p_h\limsup_N\frac1N\sum_{n\le N}K_n .
```

Off that event, (4) and (6) give oscillation at most $`C_1 c A^{-h}`$ for $`x_n`$ in the interior of $`I_{n+h}`$. Endpoints are null under every prefix law by (2), and there are countably many. Hence the remaining error between $`g(x_n)`$ and its finer conditional mean is at most the Lipschitz constant times this oscillation, except on $`E_{n,h}`$ where it is at most $`2\|g\|_\infty`$. Taking all integer $`h`$ on one event of probability one and letting $`h`$ tend to infinity proves (10) by (8).

## 6. Affine domination of every limit

Throughout this section omit from all averages and mixtures the finitely many initial orders $`n`$ before (7) holds, retaining the normalization $`1/N`$. This does not change any limit.

Fix a coding for which (8) and (10) hold and the log ratio is irrational. Write $`I_n=[a_n,a_n+l_n]`$. The conditional law $`\zeta_n`$ is the image of $`\mu`$ under

```math
 y\longmapsto x_n(a_n+l_ny).
```

The interval in $`y`$ is cut into $`K_n`$ pieces, ignoring endpoints. On each piece use the tangent affine map at its midpoint. By the preceding choices the absolute values of the slopes $`l_n|x_n'(s)|`$ lie in the fixed interval $`[c_1rc/2,C_1c]`$ by (4) and (7). The intercepts have absolute value at most $`1+C_1c`$. The approximation error tends to zero uniformly over the pieces. Indeed $`b(s)^n/b(s')^n`$ tends uniformly to 1 for $`s,s'\in I_n`$ by the Lipschitz estimate for $`\log b`$ and $`nl_n\to0`$. The common modulus of continuity after (4) therefore shows that the oscillation of $`l_n x_n'`$ on each piece is $`o(1)`$ uniformly. Integration over a rescaled interval of length at most one gives the assertion.

For each $`N`$ form the finite measure $`\Pi_N`$ on the compact set of allowed slopes and intercepts by putting mass $`1/N`$ at each of these affine maps, counting **one per piece** for every $`n\le N`$. The total mass stays bounded by (8). For any nonnegative continuous function $`g`$ on the real line with compact support,

```math
 \frac1N\sum_{n\le N}\int g\,d\zeta_n
 \le \iint g(ay+t')\,d\mu(y)\,d\Pi_N(a,t')+o(1).
 \tag{11}
```

To obtain the inequality, first replace each map by its affine approximation on the corresponding piece. The error per order is bounded by a modulus of continuity tending to zero, since the pieces have total probability one. Then enlarge every piece to the full unit interval, using nonnegativity. This is where the bound on the average number of branches is needed.

Along any subsequence where the empirical measures in (1) converge to a probability $`\nu`$, pass to a further subsequence on which $`\Pi_N`$ converges weakly to a finite measure $`\Pi`$. The integral in $`y`$ on the right of (11) is a continuous function of the two affine parameters. By (10) and (11),

```math
 \nu\le \int (y\mapsto ay+t')_*\mu\,d\Pi(a,t').
```

In particular $`\nu`$ has no atoms, since the slopes are bounded away from zero. For this one coding the entire orbit uses the single base $`b=b(t)`$. For continuous $`g`$ on $`[0,1]`$ the discontinuity set of $`g\circ T_b`$ is finite and thus $`\nu`$-null. We can therefore pass to the weak limit in its integrals. Telescoping the orbit shows $`\int g\circ T_b\,d\nu=\int g\,d\nu`$. We have obtained invariance as well as domination.

The invariant measure theorem from Section 1 gives $`\nu=P_b`$. Compactness and uniqueness of the possible subsequential limit give (1). Since (1) is a property of the projected parameter alone, the almost-sure statement on codings gives the asserted statement for $`\mu`$. This proves the theorem and the answer to Problem 10.60.
